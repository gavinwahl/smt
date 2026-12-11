#!/usr/bin/env python3
"""
Downloads the big or the huge tier into bench/TIER/unsat and bench/TIER/sat.

The files are SAT Competition instances from the Global Benchmark Database,
https://benchmark-database.de. They are not in the repository because the
big tier totals 180 MB and the huge tier 1.6 GB.

  big    170,000 to 540,000 variables, 1.5 to 2.6 million clauses
  huge   500,000 to 4.4 million variables, 8.5 to 16 million clauses

wb-4m8s-47 and mem-ctrl-27 are refuted by unit propagation, without a
decision.

A file that is already present is not downloaded again.
"""

import argparse
import lzma
import sys
import urllib.request
from dataclasses import dataclass
from pathlib import Path

URL = "https://benchmark-database.de/file/{hash}?context=cnf"


@dataclass
class Instance:
    name: str
    result: str
    hash: str
    variables: int
    clauses: int
    database_name: str


TIERS = {
    "big": [
        Instance("cbmc-aes", "unsat", "d2ac39de7a7d1c322a0624e14db31cc5", 270963, 1601376,
                 "post-cbmc-aes-ele-noholes.cnf"),
        Instance("smt-bench-7219", "unsat", "5a1490abe58872b7b1705f6bfd720e2c", 433765, 1530100,
                 "bench_7219.smt2.cnf"),
        Instance("hard-2-U-9007", "unsat", "efe204e6f0b514d4cc429cb8a9ce17d0", 535401, 1597483,
                 "hard-2-U-9007.cnf"),
        Instance("velev-live-sat-01", "sat", "c19bb3d425ef822f8f2b9bb4f4ce6b5b", 171648, 2614464,
                 "velev-live-sat-1.0-01.cnf"),
        Instance("openstacks-p30", "sat", "1e91b465bc8ea51467272b44487428f8", 324116, 1621926,
                 "openstacks-sequencedstrips-nonadl-nonnegated-os-sequencedstrips-p30_1.085-SAT.cnf"),
    ],
    "huge": [
        Instance("g2-T99", "unsat", "28e45a3e488ddac73b6116cc6f3e67e0", 3467274, 12115112,
                 "g2-T99.2.0.cnf"),
        Instance("narain-vpn-10", "unsat", "2ad7bdd61a586efb518cc1a175102598", 2270930, 8901946,
                 "narain-vpn-clauses-10.cnf"),
        Instance("blocks-37-120", "unsat", "6d2916a0453dcc757ce187fe29c863aa", 516641, 9436757,
                 "blocks-blocks-37-1.120-NOTKNOWN.cnf"),
        Instance("wb-4m8s-47", "unsat", "17b4137d43f987b947c5b7d4729801c7", 2691008, 8517027,
                 "wb_4m8s-problem.dimacs_47.filtered.cnf"),
        Instance("mem-ctrl-27", "unsat", "623b53371465dcccc006bdf60afccbbe", 4426259, 15983633,
                 "mem_ctrl-problem.dimacs_27.filtered.cnf"),
        Instance("blocks-36-130", "sat", "4c5d4cce5ac439c0540b76bbf3e9b44c", 530375, 9511460,
                 "blocks-blocks-36-0.130-NOTKNOWN.cnf"),
        Instance("vliw-9stages-bug3", "sat", "22db60babd4b54fb86dee87ead8e14ca", 521046, 13376161,
                 "9vliw_m_9stages_iq3_C1_bug3.cnf"),
    ],
}


def header(cnf):
    """Returns (variables, clauses) from the "p cnf" line of DIMACS bytes."""
    for line in cnf.splitlines():
        if line.startswith(b"p cnf"):
            _, _, variables, clauses = line.split()
            return int(variables), int(clauses)
    sys.exit("no p cnf line")


def fetch(instance, path):
    request = urllib.request.Request(URL.format(hash=instance.hash), headers={"User-Agent": "curl"})
    with urllib.request.urlopen(request, timeout=300) as response:
        cnf = lzma.decompress(response.read())
    if header(cnf) != (instance.variables, instance.clauses):
        sys.exit(f"{instance.name}: expected {instance.variables} variables and {instance.clauses} clauses, got {header(cnf)}")
    # A download that is interrupted must not leave a partial .cnf behind.
    partial = path.with_suffix(".partial")
    partial.write_bytes(cnf)
    partial.rename(path)


def main():
    parser = argparse.ArgumentParser(description="Download a benchmark tier.")
    parser.add_argument("tier", choices=TIERS)
    args = parser.parse_args()

    for instance in TIERS[args.tier]:
        path = Path(__file__).parent / args.tier / instance.result / f"{instance.name}.cnf"
        if path.exists():
            print(f"{instance.name}: present")
            continue
        path.parent.mkdir(parents=True, exist_ok=True)
        print(f"{instance.name}: downloading", flush=True)
        fetch(instance, path)


if __name__ == "__main__":
    main()
