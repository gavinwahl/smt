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
  Mprops/s       millions of literals assigned per second of wall-clock
                 time. The time includes loading the file.
  minisat        the same for minisat
and with --shuffles:
  solved         the runs that finished, of the runs made
  spread         the largest conflict count of those runs divided by the
                 smallest
and with --perf:
  ins (G)        billions of instructions
  ins/cycle      instructions per cycle
  L2 miss/kins   L2 cache misses per 1000 instructions
Cycles, instructions and misses are perf's user-space counts. Conflicts and
propagations come from the solver's "c Conflicts N" and "c Propagations N"
lines, and are "-" for a solver that prints none.

With --save, this run becomes the baseline in bench/baseline-TIER-HOST.txt.
Each machine has its own baseline.

minisat's times and propagations are measured once per machine and kept in
bench/minisat-TIER-HOST.txt. Delete the file to measure them again.

The order of the literals in a clause changes the search. The same clauses
in another order can take half or twice the conflicts. With --shuffles N,
the solver runs N times on each file, each time with the literals of every
clause in a different random order, and each number printed is the
geometric mean of the runs that finished. Peak memory is the largest of
them. A file is in the means and in the baseline only if every run
finished. The orders are the same in every run of
this script, so two solvers are compared on the same N files. Use it to
compare changes to the search: restarts, decisions, clause learning and
deletion. A change that leaves the conflicts of every file as they were
needs no shuffles. The baseline for N shuffles is kept apart, in
bench/baseline-TIER-shufflesN-HOST.txt. minisat always runs on the file as
written.

The speedup compares cycles because they vary less between runs than time
does: 0.2% against up to 4%. Two runs of the same search differ by under
0.1% in instructions.

Compare the geometric means, not single files. A change in decision order
moves individual files by tens of percent in either direction. The
satisfiable files have means of their own, because most of them move far
more than that.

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
  bmc-ibm-12             Strichman, bounded model checking instances in SATLIB
                         https://www.cs.ubc.ca/~hoos/SATLIB/benchm.html
  hanoi5                 Selman, towers of Hanoi, from the DIMACS instances in
                         SATLIB
  aprove09-N             SAT Competition 2009, AProVE09-N.cnf,
                         https://benchmark-database.de
  pipeN                  Velev, pipe_unsat_1.0 (Npipe_k)
                         https://cs.ubc.ca/~hoos/SATLIB/I-Velev03/index.htm
  uf150, uuf150          SATLIB uniform random 3-SAT
  the big, huge and      SAT Competition instances from
  unsolved tiers         https://benchmark-database.de, downloaded with
                         make bench-fetch TIER=big, TIER=huge and
                         TIER=unsolved
  rand200, rand225       random 3-SAT at 4.26 clauses per variable
"""

import argparse
import math
import os
import random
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
MINISAT_COLUMNS = ["name", "ms", "propagations", "limit"]

# Each matches (name, count) in a line of a solver's output.
SOLVER_COUNTERS = r"^c (\w+) (\d+)$"
MINISAT_COUNTERS = r"^(\w+)\s+: (\d+)"


@dataclass
class Measurement:
    ms: int
    cycles: int | None
    kilobytes: int
    instructions: int | None
    l2_misses: int | None
    counters: dict[str, int] = field(default_factory=dict)
    # A mean of several runs has their number and the largest conflict count
    # among them divided by the smallest.
    runs: int = 1
    spread: float | None = None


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


def measure(command, file, expected, limit, work, l2_misses, counter_pattern=SOLVER_COUNTERS):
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
        for name, value in re.findall(counter_pattern, out_path.read_text(), re.M)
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


def write_shuffle(file, seed, path):
    """Writes the DIMACS file to path with the literals of each clause in an order drawn from the seed."""
    order = random.Random(seed)
    clause = []
    with open(file) as source, open(path, "w") as shuffle:
        for line in source:
            if line.startswith("c"):
                continue
            if line.startswith("p"):
                shuffle.write(line)
                continue
            for token in line.split():
                if token == "0":
                    order.shuffle(clause)
                    shuffle.write(" ".join(clause) + " 0\n")
                    clause = []
                else:
                    clause.append(token)


def mean_measurement(measurements):
    """
    Returns a Measurement with the geometric mean of each count, the largest
    peak memory, the number of measurements and the spread of their conflicts.
    """
    def mean(values):
        if None in values:
            return None
        # A conflict count can be 0. The floor keeps its logarithm defined.
        return round(geometric_mean([max(value, 1) for value in values]))

    conflicts = [m.counters.get("Conflicts") for m in measurements]
    return Measurement(
        ms=mean([m.ms for m in measurements]),
        cycles=mean([m.cycles for m in measurements]),
        kilobytes=max(m.kilobytes for m in measurements),
        instructions=mean([m.instructions for m in measurements]),
        l2_misses=mean([m.l2_misses for m in measurements]),
        counters={
            name: mean([m.counters.get(name) for m in measurements])
            for name in measurements[0].counters
        },
        runs=len(measurements),
        spread=None if None in conflicts else max(*conflicts, 1) / max(min(conflicts), 1),
    )


def measure_shuffles(command, file, expected, limit, work, l2_misses, shuffles):
    """
    Runs a command on that many shuffles of a file.
    Returns the mean Measurement of the runs that finished.
    Returns "timeout" if none did.
    Returns "wrong" if any run exited with a status other than the expected one.
    """
    shuffle = work / "shuffle.cnf"
    measurements = []
    for index in range(shuffles):
        write_shuffle(file, f"{file.stem} {index}", shuffle)
        result = measure(command, shuffle, expected, limit, work, l2_misses)
        if result == "wrong":
            return "wrong"
        if result != "timeout":
            measurements.append(result)
    return mean_measurement(measurements) if measurements else "timeout"


class Minisat:
    """minisat's time and propagations on each file, measured once and kept in a file."""

    def __init__(self, path, limit, work, l2_misses):
        self.path, self.limit, self.work, self.l2_misses = path, limit, work, l2_misses
        self.table = read_table(path, MINISAT_COLUMNS)
        self.installed = shutil.which("minisat") is not None

    def measurement(self, name, file, expected):
        """
        Returns (milliseconds, propagations) for minisat on the file.
        Both are None if it timed out or is not installed.
        """
        saved = self.table.get(name)
        # A saved timeout says nothing about a longer limit.
        if not saved or (saved["ms"] == "timeout" and int(saved["limit"]) < self.limit):
            if not self.installed:
                return None, None
            # minisat prints its propagations only at -verb=1.
            result = measure(["minisat", "-verb=1"], file, expected, self.limit, self.work, self.l2_misses, MINISAT_COUNTERS)
            if result == "wrong":
                sys.exit(f"minisat gave the wrong answer on {file}")
            saved = {"name": name, "ms": "timeout", "propagations": "-", "limit": self.limit}
            if result != "timeout":
                saved |= {"ms": str(result.ms), "propagations": str(result.counters["propagations"])}
            self.table[name] = saved
            write_table(self.path, MINISAT_COLUMNS, self.table)
        return number(saved["ms"]), number(saved["propagations"])


def columns(perf, shuffles):
    """Returns (header, width, cell) for each column. cell takes (result, before, minisat), minisat being (ms, propagations)."""
    def solved(cell):
        return lambda result, before, minisat: cell(result, before, minisat) if isinstance(result, Measurement) else "-"

    def conflicts(result):
        return result.counters.get("Conflicts")

    def saved(before, column):
        return number(before.get(column)) if before else None

    # A millisecond floor keeps the minisat ratio finite for instant runs.
    shown = [
        ("seconds", 8, lambda r, b, m: f"{r.ms / 1000:.3f}" if isinstance(r, Measurement) else r.upper()),
        ("speedup", 8, solved(lambda r, b, m: ratio(saved(b, "cycles"), r.cycles))),
        ("x minisat", 10, solved(lambda r, b, m: ratio(max(r.ms, 1), m[0] and max(m[0], 1), digits=1))),
        ("MB", 6, solved(lambda r, b, m: f"{r.kilobytes / 1024:.0f}")),
        ("x base", 7, solved(lambda r, b, m: ratio(r.kilobytes, saved(b, "kilobytes")))),
        ("conflicts", 10, solved(lambda r, b, m: str(conflicts(r) if conflicts(r) is not None else "-"))),
        ("x base", 7, solved(lambda r, b, m: ratio(conflicts(r), saved(b, "conflicts")))),
        ("props/confl", 12, solved(lambda r, b, m: ratio(r.counters.get("Propagations"), conflicts(r), digits=1))),
        ("Mprops/s", 9, solved(lambda r, b, m: ratio(r.counters.get("Propagations"), max(r.ms, 1), scale=1e-3))),
        ("minisat", 8, solved(lambda r, b, m: ratio(m[1], m[0] and max(m[0], 1), scale=1e-3))),
    ]
    if shuffles:
        shown += [
            ("solved", 8, lambda r, b, m: f"{r.runs if isinstance(r, Measurement) else 0}/{shuffles}"),
            ("spread", 8, solved(lambda r, b, m: ratio(r.spread, 1))),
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
    parser.add_argument("tier", help="a directory under bench/: quick, long, big, huge or unsolved")
    parser.add_argument("--save", action="store_true", help="make this run the baseline")
    parser.add_argument("--perf", action="store_true", help="show instruction and cache miss columns")
    parser.add_argument("--limit", type=int, default=120, help="seconds allowed per file (default 120)")
    parser.add_argument("--shuffles", type=int, default=0, help="run each file this many times, each with its literals in a different order")
    args = parser.parse_args()

    bench = Path(__file__).parent
    host = socket.gethostname()
    shuffles = f"-shuffles{args.shuffles}" if args.shuffles else ""
    baseline_path = bench / f"baseline-{args.tier}{shuffles}-{host}.txt"
    baseline = read_table(baseline_path, BASELINE_COLUMNS)
    l2_misses = l2_miss_event()
    files = [(file, UNSATISFIABLE) for file in sorted((bench / args.tier / "unsat").glob("*.cnf"))]
    files += [(file, SATISFIABLE) for file in sorted((bench / args.tier / "sat").glob("*.cnf"))]
    if not files:
        sys.exit(f"no .cnf files in {bench / args.tier}")
    shown = columns(args.perf, args.shuffles)

    print(f"{'':<20}" + "".join(f"{header:>{width}}" for header, width, _ in shown))

    failed = False
    runs = args.shuffles or 1
    solved_runs = 0
    solved_ms = []
    # The time to find a model depends on luck in the search, so the
    # satisfiable files have means of their own.
    speedups = {UNSATISFIABLE: [], SATISFIABLE: []}
    conflict_ratios = {UNSATISFIABLE: [], SATISFIABLE: []}
    slowdowns = {UNSATISFIABLE: [], SATISFIABLE: []}
    saved = {}
    with tempfile.TemporaryDirectory() as work:
        work = Path(work)
        minisat = Minisat(bench / f"minisat-{args.tier}-{host}.txt", args.limit, work, l2_misses)
        for file, expected in files:
            name = file.stem
            before = baseline.get(name)
            if args.shuffles:
                result = measure_shuffles([args.solver], file, expected, args.limit, work, l2_misses, args.shuffles)
            else:
                result = measure([args.solver], file, expected, args.limit, work, l2_misses)
            minisat_ms, minisat_propagations = minisat.measurement(name, file, expected)
            print(f"{name:<20}" + "".join(f"{cell(result, before, (minisat_ms, minisat_propagations)):>{width}}" for _, width, cell in shown), flush=True)

            if result == "wrong":
                failed = True
                continue
            finished = result.runs if isinstance(result, Measurement) else 0
            solved_runs += finished
            if finished:
                solved_ms.append(result.ms)
            if finished < runs:
                failed = failed or (before is not None and before["ms"] != "timeout")
                saved[name] = {"name": name, "ms": "timeout", "cycles": "-", "kilobytes": "-", "conflicts": "-"}
                continue
            conflicts = result.counters.get("Conflicts")
            saved[name] = {
                "name": name, "ms": result.ms, "cycles": result.cycles, "kilobytes": result.kilobytes,
                "conflicts": "-" if conflicts is None else conflicts,
            }
            before_cycles = number(before["cycles"]) if before else None
            before_conflicts = number(before["conflicts"]) if before else None
            if result.cycles and before_cycles:
                speedups[expected].append(before_cycles / result.cycles)
            if conflicts and before_conflicts:
                conflict_ratios[expected].append(conflicts / before_conflicts)
            if minisat_ms is not None:
                slowdowns[expected].append(max(result.ms, 1) / max(minisat_ms, 1))

    print(f"\nsolved {solved_runs} of {len(files) * runs}{' runs' if args.shuffles else ''} in {sum(solved_ms) / 1000:.3f} seconds")
    for title, ratios, digits in (
        ("speedup over baseline", speedups, 2),
        ("conflicts over baseline", conflict_ratios, 2),
        ("times slower than minisat", slowdowns, 1),
    ):
        for expected, kind in ((UNSATISFIABLE, "unsat"), (SATISFIABLE, "sat")):
            if ratios[expected]:
                print(f"{title}, geometric mean of {kind}: {geometric_mean(ratios[expected]):.{digits}f}")

    if args.save:
        write_table(baseline_path, BASELINE_COLUMNS, saved)
        print(f"saved {baseline_path}")

    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        sys.exit(130)
