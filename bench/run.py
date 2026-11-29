#!/usr/bin/env python3
"""
Runs a solver on every file in bench/TIER/unsat and bench/TIER/sat.

For each file it prints:
  seconds        wall-clock time
  speedup        the baseline's cycles divided by this run's cycles
  x minisat      how many times slower than minisat the solver is
  MB             peak resident memory
  x base         peak resident memory divided by the baseline's
  conflicts      conflicts in the search
  x base         conflicts divided by the baseline's
  props/confl    literals assigned per conflict, decisions included. This
                 is the propagation work the solver did to reach each
                 conflict. Time per conflict follows it.
and with --perf:
  ins (G)        billions of instructions
  ins/cycle      instructions per cycle
  L2 miss/kins   L2 cache misses per 1000 instructions
Cycles, instructions and misses are perf's user-space counts. Conflicts and
propagations come from the solver's "c Conflicts N" and "c Propagations N"
lines, and are "-" for a solver that prints none.

With --save, this run becomes the baseline in bench/baseline-TIER-HOST.txt.
Each machine has its own baseline.

minisat's times are measured once per machine and kept in
bench/minisat-TIER-HOST.txt. Delete the file to measure them again.

The speedup compares cycles because they vary less between runs than time
does: 0.2% against up to 4%. Two runs of the same search differ by under
0.1% in instructions.

Compare the geometric means, not single files. A change in decision order
moves individual files by tens of percent in either direction. The means
leave out the satisfiable files, which move far more than that.

A timeout is a result, not a failure, unless the baseline solved that file.
A wrong answer is always a failure.

Sources:
  assoc-N, wang-N        generated from Circuit (associativity of addition,
                         injectivity of the Wang hash, N-bit words)
  adder-ks-N             generators/adder_ks.py: ripple-carry adder equals
                         Kogge-Stone adder
  mul-tree-N             generators/mul_tree.py: shift-and-add multiplier
                         equals adder-tree multiplier
  mul-tree-shared-N      the same, with the partial products shared
  mul-succ-N             generators/mul_succ.py: (x + 1) * y = x * y + y
  barrel, queueinvar,    Biere et al., bounded model checking examples
  longmult               https://www.cs.cmu.edu/~modelcheck/bmc/bmc-benchmarks.html
  pipeN                  Velev, pipe_unsat_1.0 (Npipe_k)
                         https://cs.ubc.ca/~hoos/SATLIB/I-Velev03/index.htm
  uf150, uuf150          SATLIB uniform random 3-SAT
  rand200, rand225       random 3-SAT at 4.26 clauses per variable
"""

import argparse
import math
import os
import re
import shutil
import signal
import socket
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field
from pathlib import Path

UNSATISFIABLE = 20
SATISFIABLE = 10

BASELINE_COLUMNS = ["name", "ms", "cycles", "kilobytes", "conflicts"]
MINISAT_COLUMNS = ["name", "ms", "limit"]


@dataclass
class Measurement:
    ms: int
    cycles: int | None
    kilobytes: int
    instructions: int | None
    l2_misses: int | None
    counters: dict[str, int] = field(default_factory=dict)


def l2_miss_event():
    # perf has no generic name for L2 misses.
    vendor = re.search(r"^vendor_id\s*:\s*(\S+)", Path("/proc/cpuinfo").read_text(), re.M).group(1)
    events = {
        "AuthenticAMD": "l2_cache_req_stat.ic_dc_miss_in_l2:u",
        "GenuineIntel": "l2_rqsts.miss:u",
    }
    if vendor not in events:
        sys.exit(f"no L2 miss event known for CPU vendor {vendor}")
    return events[vendor]


def measure(command, file, expected, limit, work, l2_misses):
    """
    Returns the Measurement of a command on a file.
    Returns "timeout" if it ran past the limit.
    Returns "wrong" if it exited with a status other than the expected one.
    """
    perf_path, rss_path, out_path = work / "perf", work / "rss", work / "out"
    with open(out_path, "w") as out:
        # The command gets its own process group so that a timeout or Ctrl-C
        # can kill perf, time and the solver together.
        process = subprocess.Popen(
            [
                "perf", "stat", "-o", perf_path, "-e", f"instructions:u,cycles:u,{l2_misses}",
                "/usr/bin/time", "-q", "-f", "%M", "-o", rss_path,
                *command, file,
            ],
            stdout=out,
            stderr=subprocess.DEVNULL,
            start_new_session=True,
        )
        try:
            status = process.wait(timeout=limit)
        except subprocess.TimeoutExpired:
            return "timeout"
        finally:
            if process.poll() is None:
                os.killpg(process.pid, signal.SIGKILL)
                process.wait()
    if status != expected:
        return "wrong"

    perf = perf_path.read_text()
    counts = {
        event: int(count.replace(",", ""))
        for count, event in re.findall(r"^\s*([\d,]+)\s+(\S+:u)", perf, re.M)
    }
    seconds = float(re.search(r"([\d.]+)\s+seconds time elapsed", perf).group(1))
    counters = {
        name: int(value)
        for name, value in re.findall(r"^c (\w+) (\d+)$", out_path.read_text(), re.M)
    }
    return Measurement(
        ms=int(seconds * 1000),
        cycles=counts.get("cycles:u"),
        kilobytes=int(rss_path.read_text()),
        instructions=counts.get("instructions:u"),
        l2_misses=counts.get(l2_misses),
        counters=counters,
    )


def read_table(path, columns):
    """
    Returns {name: {column: value}} for a file of whitespace-separated rows
    under a header row. Returns {} if the file does not exist.
    """
    if not path.exists():
        return {}
    header, *rows = [line.split() for line in path.read_text().splitlines()]
    if header != columns:
        sys.exit(f"{path}: expected the columns {' '.join(columns)}")
    return {row[0]: dict(zip(header, row)) for row in rows}


def write_table(path, columns, table):
    lines = [" ".join(columns)]
    lines += [" ".join(str(row[column]) for column in columns) for row in table.values()]
    path.write_text("\n".join(lines) + "\n")


def number(text):
    return int(text) if text is not None and text.isdigit() else None


def ratio(a, b, digits=2, scale=1):
    if a is None or b is None or b == 0:
        return "-"
    return f"{scale * a / b:.{digits}f}"


def geometric_mean(ratios):
    return math.exp(sum(math.log(r) for r in ratios) / len(ratios))


class Minisat:
    """minisat's time on each file, measured once and kept in a file."""

    def __init__(self, path, limit, work, l2_misses):
        self.path, self.limit, self.work, self.l2_misses = path, limit, work, l2_misses
        self.table = read_table(path, MINISAT_COLUMNS)
        self.installed = shutil.which("minisat") is not None

    def ms(self, name, file, expected):
        """Returns minisat's milliseconds on the file, or None if it timed out or is not installed."""
        saved = self.table.get(name)
        # A saved timeout says nothing about a longer limit.
        if saved and (saved["ms"] != "timeout" or int(saved["limit"]) >= self.limit):
            return number(saved["ms"])
        if not self.installed:
            return None
        result = measure(["minisat", "-verb=0"], file, expected, self.limit, self.work, self.l2_misses)
        if result == "wrong":
            sys.exit(f"minisat gave the wrong answer on {file}")
        ms = "timeout" if result == "timeout" else result.ms
        self.table[name] = {"name": name, "ms": ms, "limit": self.limit}
        write_table(self.path, MINISAT_COLUMNS, self.table)
        return number(str(ms))


def columns(perf):
    """Returns (header, width, cell) for each column. cell takes (result, before, minisat_ms)."""
    def solved(cell):
        return lambda result, before, minisat_ms: cell(result, before, minisat_ms) if isinstance(result, Measurement) else "-"

    def conflicts(result):
        return result.counters.get("Conflicts")

    def saved(before, column):
        return number(before.get(column)) if before else None

    # A millisecond floor keeps the minisat ratio finite for instant runs.
    shown = [
        ("seconds", 8, lambda r, b, m: f"{r.ms / 1000:.3f}" if isinstance(r, Measurement) else r.upper()),
        ("speedup", 8, solved(lambda r, b, m: ratio(saved(b, "cycles"), r.cycles))),
        ("x minisat", 10, solved(lambda r, b, m: ratio(max(r.ms, 1), m and max(m, 1), digits=1))),
        ("MB", 6, solved(lambda r, b, m: f"{r.kilobytes / 1024:.0f}")),
        ("x base", 7, solved(lambda r, b, m: ratio(r.kilobytes, saved(b, "kilobytes")))),
        ("conflicts", 10, solved(lambda r, b, m: str(conflicts(r) if conflicts(r) is not None else "-"))),
        ("x base", 7, solved(lambda r, b, m: ratio(conflicts(r), saved(b, "conflicts")))),
        ("props/confl", 12, solved(lambda r, b, m: ratio(r.counters.get("Propagations"), conflicts(r), digits=1))),
    ]
    if perf:
        shown += [
            ("ins (G)", 9, solved(lambda r, b, m: ratio(r.instructions, 1e9, digits=3))),
            ("ins/cycle", 10, solved(lambda r, b, m: ratio(r.instructions, r.cycles))),
            ("L2 miss/kins", 13, solved(lambda r, b, m: ratio(r.l2_misses, r.instructions, scale=1000))),
        ]
    return shown


def main():
    parser = argparse.ArgumentParser(description="Benchmark a SAT solver against a saved baseline.")
    parser.add_argument("solver")
    parser.add_argument("tier", help="a directory under bench/, such as quick or long")
    parser.add_argument("--save", action="store_true", help="make this run the baseline")
    parser.add_argument("--perf", action="store_true", help="show instruction and cache miss columns")
    parser.add_argument("--limit", type=int, default=120, help="seconds allowed per file (default 120)")
    args = parser.parse_args()

    bench = Path(__file__).parent
    host = socket.gethostname()
    baseline_path = bench / f"baseline-{args.tier}-{host}.txt"
    baseline = read_table(baseline_path, BASELINE_COLUMNS)
    l2_misses = l2_miss_event()
    files = [(file, UNSATISFIABLE) for file in sorted((bench / args.tier / "unsat").glob("*.cnf"))]
    files += [(file, SATISFIABLE) for file in sorted((bench / args.tier / "sat").glob("*.cnf"))]
    shown = columns(args.perf)

    print(f"{'':<20}" + "".join(f"{header:>{width}}" for header, width, _ in shown))

    failed = False
    solved_ms = []
    speedups, conflict_ratios, slowdowns = [], [], []
    saved = {}
    with tempfile.TemporaryDirectory() as work:
        work = Path(work)
        minisat = Minisat(bench / f"minisat-{args.tier}-{host}.txt", args.limit, work, l2_misses)
        for file, expected in files:
            name = file.stem
            before = baseline.get(name)
            result = measure([args.solver], file, expected, args.limit, work, l2_misses)
            minisat_ms = minisat.ms(name, file, expected)
            print(f"{name:<20}" + "".join(f"{cell(result, before, minisat_ms):>{width}}" for _, width, cell in shown), flush=True)

            if result == "wrong":
                failed = True
            elif result == "timeout":
                failed = failed or (before is not None and before["ms"] != "timeout")
                saved[name] = {"name": name, "ms": "timeout", "cycles": "-", "kilobytes": "-", "conflicts": "-"}
            else:
                conflicts = result.counters.get("Conflicts")
                saved[name] = {
                    "name": name, "ms": result.ms, "cycles": result.cycles, "kilobytes": result.kilobytes,
                    "conflicts": "-" if conflicts is None else conflicts,
                }
                solved_ms.append(result.ms)
                # The time to find a model depends on luck in the search, so
                # the means cover the unsatisfiable files only.
                if expected == UNSATISFIABLE:
                    before_cycles = number(before["cycles"]) if before else None
                    before_conflicts = number(before["conflicts"]) if before else None
                    if result.cycles and before_cycles:
                        speedups.append(before_cycles / result.cycles)
                    if conflicts and before_conflicts:
                        conflict_ratios.append(conflicts / before_conflicts)
                    if minisat_ms is not None:
                        slowdowns.append(max(result.ms, 1) / max(minisat_ms, 1))

    print(f"\nsolved {len(solved_ms)} of {len(files)} in {sum(solved_ms) / 1000:.3f} seconds")
    if speedups:
        print(f"speedup over baseline, geometric mean of unsat: {geometric_mean(speedups):.2f}")
    if conflict_ratios:
        print(f"conflicts over baseline, geometric mean of unsat: {geometric_mean(conflict_ratios):.2f}")
    if slowdowns:
        print(f"times slower than minisat, geometric mean of unsat: {geometric_mean(slowdowns):.1f}")

    if args.save:
        write_table(baseline_path, BASELINE_COLUMNS, saved)
        print(f"saved {baseline_path}")

    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        sys.exit(130)
