import tkinter as tk
from tkinter import ttk, filedialog, messagebox
from tkinter.scrolledtext import ScrolledText
import serial
import serial.tools.list_ports
import threading
import time
import math
import csv
import os
import struct

try:
    import pandas as pd
    HAS_PANDAS = True
except ImportError:
    HAS_PANDAS = False


class RiSPAController:
    def __init__(self, root):
        self.root = root
        self.root.title("RiSPA ICC Signal Generator")
        self.root.resizable(True, True)

        self.serial_conn = None
        self.connected = False
        self.sending = False

        # Mapping
        self.icc_min_var  = tk.DoubleVar(value=-70.0)
        self.icc_max_var  = tk.DoubleVar(value=-23.5)
        self.p_min_var    = tk.DoubleVar(value=-50.0)
        self.p_max_var    = tk.DoubleVar(value=72.0)

        # File playback state
        self.file_data    = []
        self.file_index   = 0
        self.file_loop_var = tk.BooleanVar(value=True)
        self.file_col_var  = tk.IntVar(value=0)

        # Preset signal state
        self.preset_type_var  = tk.StringVar(value="Sine Wave")
        self.sine_amp_var     = tk.DoubleVar(value=35.0)
        self.sine_freq_var    = tk.DoubleVar(value=0.05)
        self.sine_offset_var  = tk.DoubleVar(value=15.0)
        self._preset_t        = 0.0
        self.icc_wave_data_mv = []
        self.icc_wave_index = 0

        self._last_signal_mv = -46.75
        self.mv_scope_history = []
        self.mv_scope_window_sec = tk.IntVar(value=40)
        self.endian_var = tk.StringVar(value="Little")
        self.manual_step_var = tk.DoubleVar(value=0.1)

        self._build_ui()
        self.root.update_idletasks()
        req_w = self.root.winfo_reqwidth()
        req_h = self.root.winfo_reqheight()
        self.root.minsize(req_w, req_h)
        self.root.geometry(f"{req_w}x{req_h}")
        self.refresh_ports()
        self.on_mapping_change()
        self._load_default_icc_wave()

    def _append_monitor(self, text):
        self.monitor_text.insert("end", text + "\n")
        self.monitor_text.see("end")

    def pressure_to_icc(self, p):
        imin, imax = self.icc_min_var.get(), self.icc_max_var.get()
        pmin, pmax = self.p_min_var.get(), self.p_max_var.get()
        if pmax == pmin:
            return imin
        return imin + ((p - pmin) / (pmax - pmin)) * (imax - imin)

    def _load_default_icc_wave(self):
        csv_path = os.path.join(os.path.dirname(__file__), "icc-slow-wave.csv")
        self.icc_wave_data_mv = []
        self.icc_wave_index = 0

        if not os.path.exists(csv_path):
            if hasattr(self, "preset_info_lbl"):
                self.preset_info_lbl.config(text="ICC CSV not found. Using synthetic slow wave fallback.")
            return

        try:
            with open(csv_path, newline="") as f:
                rows = list(csv.reader(f))

            for row in rows:
                if not row:
                    continue
                try:
                    self.icc_wave_data_mv.append(float(row[0]))
                except ValueError:
                    continue

            if hasattr(self, "preset_info_lbl"):
                if self.icc_wave_data_mv:
                    self.preset_info_lbl.config(
                        text=f"ICC CSV loaded: {len(self.icc_wave_data_mv)} samples from icc-slow-wave.csv")
                else:
                    self.preset_info_lbl.config(text="ICC CSV empty/invalid. Using synthetic slow wave fallback.")
        except Exception:
            if hasattr(self, "preset_info_lbl"):
                self.preset_info_lbl.config(text="Failed to read ICC CSV. Using synthetic slow wave fallback.")

    def _draw_mv_scope_grid(self):
        self.mv_scope_canvas.delete("grid")
        w = int(self.mv_scope_canvas["width"])
        h = int(self.mv_scope_canvas["height"])
        for i in range(1, 10):
            x = i * w / 10
            self.mv_scope_canvas.create_line(x, 0, x, h, fill="#1c2b1c", tags="grid")
        for i in range(1, 6):
            y = i * h / 6
            self.mv_scope_canvas.create_line(0, y, w, y, fill="#1c2b1c", tags="grid")

    def _plot_mv_scope(self):
        self.mv_scope_canvas.delete("trace")
        if len(self.mv_scope_history) < 2:
            return

        w = int(self.mv_scope_canvas["width"])
        h = int(self.mv_scope_canvas["height"])
        margin = 6
        inner_w = max(1, w - 2 * margin)
        inner_h = max(1, h - 2 * margin)

        vmin = self.icc_min_var.get()
        vmax = self.icc_max_var.get()
        span = (vmax - vmin) if (vmax - vmin) != 0 else 1.0

        samples = max(20, int((self.mv_scope_window_sec.get() * 1000) / max(1, self.rate_var.get())))
        points = self.mv_scope_history[-samples:]
        coords = []
        n = len(points)
        denom = max(1, samples - 1)
        start_slot = max(0, samples - n)
        for i, v in enumerate(points):
            slot = start_slot + i
            x = margin + (slot / denom) * inner_w
            y = margin + (inner_h - ((v - vmin) / span) * inner_h)
            y = max(margin, min(h - margin, y))
            coords.extend([x, y])

        self.mv_scope_canvas.create_line(*coords, fill="#39ff14", width=2, smooth=False, tags="trace")

    def _append_mv_scope_point(self, mv):
        samples = max(20, int((self.mv_scope_window_sec.get() * 1000) / max(1, self.rate_var.get())))
        self.mv_scope_history.append(mv)
        if len(self.mv_scope_history) > samples:
            self.mv_scope_history = self.mv_scope_history[-samples:]
        self._plot_mv_scope()

    def _clear_monitor(self):
        self.monitor_text.delete("1.0", "end")
        self.mv_scope_history = []
        if hasattr(self, "mv_scope_canvas"):
            self._draw_mv_scope_grid()
            self._plot_mv_scope()

    # ── mapping ──────────────────────────────────────────────
    def icc_to_pressure(self, v):
        imin, imax = self.icc_min_var.get(), self.icc_max_var.get()
        pmin, pmax = self.p_min_var.get(),   self.p_max_var.get()
        if imax == imin:
            return pmin
        p = pmin + ((v - imin) / (imax - imin)) * (pmax - pmin)
        p = max(pmin, min(pmax, p))
        return round(p)

    def on_mapping_change(self, _=None):
        imin = self.icc_min_var.get()
        imax = self.icc_max_var.get()
        # clamp current slider value into new range
        current = max(imin, min(imax, self.signal_var.get()))
        self.signal_var.set(current)
        self.slider.config(from_=imin, to=imax)
        self.slider_min_lbl.config(text=f"{imin:.1f}")
        self.slider_max_lbl.config(text=f"{imax:.1f}")
        self.slider_frame.config(text=f"ICC Slow Wave Signal  ({imin:.1f} to {imax:.1f} mV)")
        self.on_slider()
        if hasattr(self, "mv_scope_range_lbl"):
            self.mv_scope_range_lbl.config(text=f"{imin:.1f} to {imax:.1f} mV")
        if hasattr(self, "mv_scope_canvas"):
            self._draw_mv_scope_grid()
            self._plot_mv_scope()

    # ── UI ───────────────────────────────────────────────────
    def _build_ui(self):
        # Connection bar
        conn = ttk.LabelFrame(self.root, text="Serial Connection", padding=8)
        conn.pack(fill="x", padx=12, pady=(10, 4))

        ttk.Label(conn, text="Port:").grid(row=0, column=0)
        self.port_var = tk.StringVar()
        self.port_cb = ttk.Combobox(conn, textvariable=self.port_var, width=10)
        self.port_cb.grid(row=0, column=1, padx=4)
        ttk.Button(conn, text="⟳", width=3, command=self.refresh_ports).grid(row=0, column=2)
        self.conn_btn = ttk.Button(conn, text="Connect", command=self.toggle_connection, width=11)
        self.conn_btn.grid(row=0, column=3, padx=8)
        self.status_lbl = ttk.Label(conn, text="● Disconnected", foreground="red")
        self.status_lbl.grid(row=0, column=4, padx=4)

        self.play_btn = ttk.Button(conn, text="▶", command=self.start_sending, width=4, state="disabled")
        self.play_btn.grid(row=0, column=5, padx=(10, 2))
        self.pause_btn = ttk.Button(conn, text="⏸", command=self.pause_sending, width=4, state="disabled")
        self.pause_btn.grid(row=0, column=6, padx=(2, 10))

        ttk.Label(conn, text="Interval (ms):").grid(row=0, column=8, padx=(4, 4))
        self.rate_var = tk.IntVar(value=10)
        ttk.Spinbox(conn, from_=10, to=2000, increment=10,
                textvariable=self.rate_var, width=6).grid(row=0, column=9)
        ttk.Label(conn, text="Endian:").grid(row=0, column=10, padx=(10, 4))
        self.endian_cb = ttk.Combobox(
            conn,
            textvariable=self.endian_var,
            values=("Big", "Little"),
            state="readonly",
            width=8,
        )
        self.endian_cb.grid(row=0, column=11)

        # Mapping
        map_frame = ttk.LabelFrame(self.root, text="Signal → Pressure Mapping", padding=8)
        map_frame.pack(fill="x", padx=12, pady=4)

        ttk.Label(map_frame, text="ICC min:").grid(row=0, column=0, sticky="e")
        ttk.Entry(map_frame, textvariable=self.icc_min_var, width=8).grid(row=0, column=1, padx=4)
        ttk.Label(map_frame, text="mV → P min:").grid(row=0, column=2, padx=(8, 4))
        ttk.Entry(map_frame, textvariable=self.p_min_var, width=8).grid(row=0, column=3)
        ttk.Label(map_frame, text="kPa").grid(row=0, column=4, sticky="w", padx=4)

        ttk.Label(map_frame, text="ICC max:").grid(row=1, column=0, sticky="e", pady=(4, 0))
        ttk.Entry(map_frame, textvariable=self.icc_max_var, width=8).grid(row=1, column=1, padx=4, pady=(4, 0))
        ttk.Label(map_frame, text="mV → P max:").grid(row=1, column=2, padx=(8, 4), pady=(4, 0))
        ttk.Entry(map_frame, textvariable=self.p_max_var, width=8).grid(row=1, column=3, pady=(4, 0))
        ttk.Label(map_frame, text="kPa").grid(row=1, column=4, sticky="w", padx=4, pady=(4, 0))
        ttk.Button(map_frame, text="Apply", command=self.on_mapping_change).grid(
            row=0, column=5, rowspan=2, padx=(16, 0))

        # Tabs
        self.notebook = ttk.Notebook(self.root)
        self.notebook.pack(fill="both", expand=True, padx=12, pady=8)

        self._build_manual_tab()
        self._build_file_tab()
        self._build_preset_tab()
        self.root.bind("<Up>", self._on_manual_arrow_key)
        self.root.bind("<Down>", self._on_manual_arrow_key)

        # Send monitor
        mon = ttk.LabelFrame(self.root, text="Send Monitor", padding=8)
        mon.pack(fill="both", expand=False, padx=12, pady=(0, 10))

        top = ttk.Frame(mon)
        top.pack(fill="x", pady=(0, 6))
        ttk.Label(top, text="Last sent:").pack(side="left")
        self.last_sent_lbl = ttk.Label(top, text="-- kPa", foreground="#1a73e8")
        self.last_sent_lbl.pack(side="left", padx=(6, 0))
        ttk.Button(top, text="Clear", command=self._clear_monitor, width=8).pack(side="right")

        self.monitor_text = ScrolledText(mon, height=8, wrap="none")
        self.monitor_text.pack(fill="both", expand=True)
        self.monitor_text.configure(state="normal")

        # mV oscilloscope monitor
        mv_mon = ttk.LabelFrame(self.root, text="mV Oscilloscope", padding=8)
        mv_mon.pack(fill="both", expand=False, padx=12, pady=(0, 10))

        mv_top = ttk.Frame(mv_mon)
        mv_top.pack(fill="x", pady=(0, 6))
        ttk.Label(mv_top, text="Range:").pack(side="left")
        self.mv_scope_range_lbl = ttk.Label(mv_top, text="", foreground="#666")
        self.mv_scope_range_lbl.pack(side="left", padx=(6, 0))
        ttk.Label(mv_top, text="Current:").pack(side="left", padx=(12, 0))
        self.mv_scope_current_lbl = ttk.Label(mv_top, text="-- mV", foreground="#1a73e8")
        self.mv_scope_current_lbl.pack(side="left", padx=(6, 0))
        ttk.Label(mv_top, text="Window (s):").pack(side="left", padx=(12, 0))
        ttk.Spinbox(
            mv_top,
            from_=6,
            to=120,
            increment=2,
            textvariable=self.mv_scope_window_sec,
            width=5,
            command=self._plot_mv_scope,
        ).pack(side="left", padx=(4, 0))

        self.mv_scope_canvas = tk.Canvas(
            mv_mon,
            width=540,
            height=150,
            bg="#0b0f0b",
            highlightthickness=1,
            highlightbackground="#2f4f2f",
        )
        self.mv_scope_canvas.pack(fill="x", expand=True)
        self._draw_mv_scope_grid()
        self.mv_scope_range_lbl.config(text=f"{self.icc_min_var.get():.1f} to {self.icc_max_var.get():.1f} mV")

    def _build_manual_tab(self):
        tab = ttk.Frame(self.notebook, padding=10)
        self.notebook.add(tab, text="  Manual  ")

        disp = ttk.Frame(tab)
        disp.pack(pady=(14, 0))
        self.sig_lbl = tk.Label(disp, text="-46.75 mV", font=("Courier New", 30, "bold"), fg="#1a73e8")
        self.sig_lbl.pack(side="left", padx=10)
        self.pres_lbl = tk.Label(disp, text="→  15.0 kPa", font=("Arial", 16), fg="#555")
        self.pres_lbl.pack(side="left", padx=12)

        self.slider_frame = ttk.LabelFrame(tab, text="ICC Slow Wave Signal", padding=10)
        self.slider_frame.pack(fill="x", pady=12)

        self.slider_min_lbl = ttk.Label(self.slider_frame, text="-70.0")
        self.slider_min_lbl.pack(side="left")
        self.signal_var = tk.DoubleVar(value=-46.75)
        self.slider = tk.Scale(
            self.slider_frame, from_=-70.0, to=-23.5, resolution=0.1,
            orient="horizontal", variable=self.signal_var, showvalue=False,
            length=390, width=28, command=self.on_slider,
            troughcolor="#d0e4f7", activebackground="#1a73e8",
        )
        self.slider.pack(side="left", padx=6)
        self.slider_max_lbl = ttk.Label(self.slider_frame, text="-23.5")
        self.slider_max_lbl.pack(side="left")

        step_row = ttk.Frame(tab)
        step_row.pack(pady=(4, 0))
        ttk.Button(step_row, text="▼ Down", width=9, command=lambda: self._step_manual_signal(-1)).pack(side="left", padx=(0, 6))
        ttk.Button(step_row, text="▲ Up", width=9, command=lambda: self._step_manual_signal(1)).pack(side="left", padx=(0, 10))
        ttk.Label(step_row, text="Step (mV):").pack(side="left")
        ttk.Spinbox(step_row, from_=0.1, to=10.0, increment=0.1, textvariable=self.manual_step_var, width=6).pack(side="left", padx=(6, 0))

    def _build_file_tab(self):
        tab = ttk.Frame(self.notebook, padding=12)
        self.notebook.add(tab, text="  File Playback  ")

        file_row = ttk.Frame(tab)
        file_row.pack(fill="x", pady=(6, 4))
        ttk.Button(file_row, text="Browse...", command=self.browse_file).pack(side="left")
        self.file_lbl = ttk.Label(file_row, text="No file selected", foreground="grey")
        self.file_lbl.pack(side="left", padx=10)

        opt_row = ttk.Frame(tab)
        opt_row.pack(fill="x", pady=4)
        ttk.Label(opt_row, text="Data column (0-based):").pack(side="left")
        ttk.Spinbox(opt_row, from_=0, to=50, textvariable=self.file_col_var, width=5).pack(side="left", padx=6)
        ttk.Checkbutton(opt_row, text="Loop", variable=self.file_loop_var).pack(side="left", padx=16)

        self.file_progress_lbl = ttk.Label(tab, text="Row: 0 / 0")
        self.file_progress_lbl.pack(pady=(10, 2))
        self.file_progress = ttk.Progressbar(tab, length=500, mode="determinate")
        self.file_progress.pack()

        self.file_val_lbl = tk.Label(tab, text="— kPa", font=("Courier New", 22, "bold"), fg="#1a73e8")
        self.file_val_lbl.pack(pady=12)

    def _build_preset_tab(self):
        tab = ttk.Frame(self.notebook, padding=12)
        self.notebook.add(tab, text="  Preset Signal  ")

        type_row = ttk.Frame(tab)
        type_row.pack(fill="x", pady=(6, 10))
        ttk.Label(type_row, text="Signal type:").pack(side="left")
        ttk.Combobox(type_row, textvariable=self.preset_type_var,
                     values=["Sine Wave", "ICC Slow Wave"],
                     state="readonly", width=18).pack(side="left", padx=8)

        self.sine_frame = ttk.LabelFrame(tab, text="Sine Wave Parameters", padding=8)
        self.sine_frame.pack(fill="x", pady=4)
        ttk.Label(self.sine_frame, text="Amplitude (kPa):").grid(row=0, column=0, sticky="e", padx=4)
        ttk.Entry(self.sine_frame, textvariable=self.sine_amp_var, width=8).grid(row=0, column=1, padx=4)
        ttk.Label(self.sine_frame, text="Offset (kPa):").grid(row=0, column=2, sticky="e", padx=(16, 4))
        ttk.Entry(self.sine_frame, textvariable=self.sine_offset_var, width=8).grid(row=0, column=3, padx=4)
        ttk.Label(self.sine_frame, text="Frequency (Hz):").grid(row=1, column=0, sticky="e", padx=4, pady=(6, 0))
        ttk.Entry(self.sine_frame, textvariable=self.sine_freq_var, width=8).grid(row=1, column=1, padx=4, pady=(6, 0))

        self.preset_type_var.trace("w", self._on_preset_type_change)

        preset_disp = ttk.Frame(tab)
        preset_disp.pack(pady=(14, 0))
        self.preset_sig_lbl = tk.Label(preset_disp, text="-46.75 mV", font=("Courier New", 30, "bold"), fg="#1a73e8")
        self.preset_sig_lbl.pack(side="left", padx=10)
        self.preset_pres_lbl = tk.Label(preset_disp, text="→  15.0 kPa", font=("Arial", 16), fg="#555")
        self.preset_pres_lbl.pack(side="left", padx=12)

        self.preset_info_lbl = ttk.Label(
            tab,
            text="ICC Slow Wave source: loading...",
            foreground="grey",
            justify="left",
        )
        self.preset_info_lbl.pack(anchor="w", pady=8)

    # ── callbacks ────────────────────────────────────────────
    def _on_preset_type_change(self, *args):
        if self.preset_type_var.get() == "Sine Wave":
            self.sine_frame.pack(fill="x", pady=4)
        else:
            self.sine_frame.pack_forget()

    def on_slider(self, _=None):
        v = self.signal_var.get()
        p = self.icc_to_pressure(v)
        self.sig_lbl.config(text=f"{v:.2f} mV")
        self.pres_lbl.config(text=f"→  {p:.1f} kPa")

    def _step_manual_signal(self, direction):
        step = abs(float(self.manual_step_var.get()))
        if step == 0:
            return
        vmin = self.icc_min_var.get()
        vmax = self.icc_max_var.get()
        current = self.signal_var.get()
        updated = current + (step * direction)
        updated = max(vmin, min(vmax, updated))
        self.signal_var.set(updated)
        self.on_slider()

    def _on_manual_arrow_key(self, event):
        tab_text = self.notebook.tab(self.notebook.select(), "text").strip()
        if tab_text != "Manual":
            return
        if event.keysym == "Up":
            self._step_manual_signal(1)
            return "break"
        if event.keysym == "Down":
            self._step_manual_signal(-1)
            return "break"

    def browse_file(self):
        path = filedialog.askopenfilename(
            filetypes=[("CSV files", "*.csv"), ("Excel files", "*.xlsx *.xls"), ("All files", "*.*")])
        if not path:
            return
        try:
            self._load_file(path)
            self.file_lbl.config(text=os.path.basename(path), foreground="black")
            self.file_progress["maximum"] = len(self.file_data)
            self.file_progress_lbl.config(text=f"Row: 0 / {len(self.file_data)}")
        except Exception as e:
            messagebox.showerror("File error", str(e))

    def _load_file(self, path):
        col = self.file_col_var.get()
        if path.endswith((".xlsx", ".xls")):
            if not HAS_PANDAS:
                raise ImportError("Install pandas + openpyxl for Excel:\n  pip install pandas openpyxl")
            df = pd.read_excel(path, header=None)
            self.file_data = df.iloc[:, col].dropna().tolist()
        else:
            with open(path, newline="") as f:
                rows = list(csv.reader(f))
            # skip header row if non-numeric
            start = 0
            try:
                float(rows[0][col])
            except (ValueError, IndexError):
                start = 1
            self.file_data = [float(r[col]) for r in rows[start:] if len(r) > col]
        self.file_index = 0

    def refresh_ports(self):
        ports = [p.device for p in serial.tools.list_ports.comports()]
        self.port_cb["values"] = ports
        if ports:
            self.port_cb.set(ports[0])

    def toggle_connection(self):
        if self.serial_conn and self.serial_conn.is_open:
            self._disconnect()
        else:
            self._connect()

    def _connect(self):
        try:
            ser = serial.Serial()
            ser.port = self.port_var.get()
            ser.baudrate = 115200
            ser.timeout = 1
            ser.dtr = False  # prevent DTR toggle from resetting the Arduino on connect
            ser.open()
            self.serial_conn = ser
            self.connected = True
            self.sending = False
            self.status_lbl.config(text="● Connected (Idle)", foreground="green")
            self.conn_btn.config(text="Disconnect")
            self.port_cb.config(state="disabled")
            self.play_btn.config(state="normal")
            self.pause_btn.config(state="disabled")
        except Exception as e:
            self.status_lbl.config(text=f"Error: {e}", foreground="red")

    def _disconnect(self):
        self.sending = False
        self.connected = False
        if self.serial_conn:
            self.serial_conn.close()
            self.serial_conn = None
        self.status_lbl.config(text="● Disconnected", foreground="red")
        self.last_sent_lbl.config(text="-- kPa")
        self.mv_scope_current_lbl.config(text="-- mV")
        self.conn_btn.config(text="Connect")
        self.port_cb.config(state="readonly")
        self.play_btn.config(state="disabled")
        self.pause_btn.config(state="disabled")

    def start_sending(self):
        if not self.connected or self.sending:
            return
        self.sending = True
        self.status_lbl.config(text="● Connected (Sending)", foreground="green")
        self.play_btn.config(state="disabled")
        self.pause_btn.config(state="normal")
        threading.Thread(target=self._send_loop, daemon=True).start()

    def pause_sending(self):
        if not self.connected:
            return
        self.sending = False
        self.status_lbl.config(text="● Connected (Paused)", foreground="orange")
        self.play_btn.config(state="normal")
        self.pause_btn.config(state="disabled")

    def _get_next_pressure(self):
        tab_text = self.notebook.tab(self.notebook.select(), "text").strip()

        if tab_text == "Manual":
            self._last_signal_mv = self.signal_var.get()
            return round(self.icc_to_pressure(self._last_signal_mv), 2)

        elif tab_text == "File Playback":
            if not self.file_data:
                self._last_signal_mv = self.icc_min_var.get()
                return 0.0
            p = float(self.file_data[self.file_index])
            self.file_index += 1
            if self.file_index >= len(self.file_data):
                self.file_index = 0 if self.file_loop_var.get() else len(self.file_data) - 1
            idx = self.file_index
            self.root.after(0, lambda: self._update_file_ui(idx, p))
            self._last_signal_mv = self.pressure_to_icc(p)
            return round(p, 2)

        elif tab_text == "Preset Signal":
            dt = self.rate_var.get() / 1000.0
            if self.preset_type_var.get() == "Sine Wave":
                p = (self.sine_offset_var.get()
                     + self.sine_amp_var.get()
                     * math.sin(2 * math.pi * self.sine_freq_var.get() * self._preset_t))
                self._last_signal_mv = self.pressure_to_icc(p)
            else:  # ICC Slow Wave — asymmetric rise/fall approximation
                if self.icc_wave_data_mv:
                    mv = self.icc_wave_data_mv[self.icc_wave_index]
                    self.icc_wave_index = (self.icc_wave_index + 1) % len(self.icc_wave_data_mv)
                    self._last_signal_mv = mv
                    p = self.icc_to_pressure(mv)
                else:
                    pmin, pmax = self.p_min_var.get(), self.p_max_var.get()
                    mid, half = (pmin + pmax) / 2, (pmax - pmin) / 2
                    phase = (self._preset_t * 0.05) % 1.0
                    raw = math.sin(2 * math.pi * phase) - 0.3 * math.sin(4 * math.pi * phase)
                    p = mid + half * raw / 1.3
                    self._last_signal_mv = self.pressure_to_icc(p)
            self._preset_t += dt
            p = round(p, 2)
            self.root.after(0, lambda mv=self._last_signal_mv, val=p: (
                self.preset_sig_lbl.config(text=f"{mv:.2f} mV"),
                self.preset_pres_lbl.config(text=f"→  {val:.1f} kPa")
            ))
            return p

        return 0.0

    def _update_file_ui(self, idx, p):
        total = len(self.file_data)
        self.file_progress["value"] = idx
        self.file_progress_lbl.config(text=f"Row: {idx} / {total}")
        self.file_val_lbl.config(text=f"{p:.2f} kPa")

    def _send_loop(self):
        while self.sending:
            try:
                if not self.serial_conn or not self.serial_conn.is_open:
                    break
                p = self._get_next_pressure()
                p_cmd = int(round(p))
                p_cmd = max(-32768, min(32767, p_cmd))
                pack_format = ">h" if self.endian_var.get() == "Big" else "<h"
                self.serial_conn.write(struct.pack(pack_format, p_cmd))
                ts = time.strftime("%H:%M:%S")
                self.root.after(0, lambda val=p_cmd, t=ts, endian=self.endian_var.get(): self._append_monitor(f"[{t}] {val:d} kPa ({endian.lower()}-endian)"))
                self.root.after(0, lambda val=p_cmd: self.last_sent_lbl.config(text=f"{val:d} kPa"))
                self.root.after(0, lambda mv=self._last_signal_mv: self.mv_scope_current_lbl.config(text=f"{mv:.2f} mV"))
                self.root.after(0, lambda mv=self._last_signal_mv: self._append_mv_scope_point(mv))
            except Exception:
                self.root.after(0, self._disconnect)
                break
            time.sleep(self.rate_var.get() / 1000.0)


if __name__ == "__main__":
    root = tk.Tk()
    RiSPAController(root)
    root.mainloop()

