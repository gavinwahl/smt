#!/usr/bin/env python3
"""
Downloads the big, huge or unsolved tier into bench/TIER/unsat and
bench/TIER/sat.

The files are SAT Competition instances from the Global Benchmark Database,
https://benchmark-database.de. They are not in the repository because the
big tier totals 80 MB, the huge tier 770 MB and the unsolved tier 420 MB.

A file's tier is the time the solver took on it when the tiers were sorted,
on 2026-12-16:

  big       under 30 seconds
  huge      30 seconds to 2 minutes, the limit make bench allows a file
  unsolved  no answer in 2 minutes

The result on some files depends on one part of the search. These were
measured on the same day, over three orders of the literals in each clause.
The preprocessing rows compare minisat with minisat -no-pre.

  A prune schedule ten times as long
    2 to 8 times fewer conflicts    countbitssrl016, minxorminand032,
                                    minandmaxor032, maxand064, minor064,
                                    engine-5, edit-distance-041
  No restarts
    3 to 18 times the conflicts     goldb-term1mul, minor064, maxand064,
                                    cbmc-aes
    no answer                       md5-zeroout12
    a third to a half of the        manol-pipe-c10nidw, aprove09-20
    conflicts
    an answer in 12 to 84 seconds   mp1-21.0, mp1-21.3, mp1-21.7,
                                    mizh-sha0-35-3, mizh-md5-47-3, c3-2-31
  Equal activities decided lowest variable first
    4 to 60 times the conflicts     strip-E03N17, strip-E04N18
    no answer                       minand128
    under 400 conflicts             sha256-zeroout00, sha1-zeroout03
    an answer in 1 to 5 minutes     velev-pipe-sat-b10, intel036
    a quarter of the conflicts      manol-pipe-c10nidw
  minisat's preprocessing
    search 2 to 9 times faster      simon-fifo8-300, minor064, coli-l60,
                                    uts-l05-h27
    3 to 45 times the conflicts     manol-pipe-g7nidw, manol-pipe-c10nidw,
                                    minxorminand032
  Five million clauses or more      blocks-37-120, blocks-36-130,
                                    vliw-9stages-bug8, velev-pipe-sat-b10,
                                    intel036
  A fifth or more of the clauses    strip-*, matmul-2x3-6-6, md4-zeroout14,
  have seven or more literals       md5-zeroout12, divu-624-11, mp1-*,
                                    c3-2-31, sha1-zeroout03,
                                    sha256-zeroout00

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
        Instance("strip-E04N18", "unsat", "7162f7f1e18ff7e3010af4ca4396bd4e", 7794, 120068,
                 "E04N18.cnf"),
        Instance("strip-E03N17", "unsat", "09fb57fff97fc30b723f91d1c80965a6", 6664, 93544,
                 "E03N17.cnf"),
        Instance("matmul-2x3-6-6", "unsat", "0dbefa4968becff56e3e821af50d66b5", 1698, 48771,
                 "mm-2x3-6-6-sb.1.shuffled-as.sat03-1502.cnf"),
        Instance("goldb-term1mul", "unsat", "9f939a249b15a528f977dd23378a553d", 3504, 22229,
                 "goldb-heqc-term1mul.cnf"),
        Instance("countbitssrl016", "unsat", "cfadfe2cd2189294d81ab27bfcf1d265", 4567, 13652,
                 "countbitssrl016.cnf"),
        Instance("manol-pipe-g7nidw", "unsat", "b43ab1a690e84e49683e8aafa802279b", 75496, 222379,
                 "manol-pipe-g7nidw.cnf"),
        Instance("minor064", "unsat", "d58b7011586b7aab745f6def9ca31820", 14578, 42581,
                 "minor064.cnf"),
        Instance("cbmc-aes", "unsat", "d2ac39de7a7d1c322a0624e14db31cc5", 270963, 1601376,
                 "post-cbmc-aes-ele-noholes.cnf"),
        Instance("velev-live-uns-ebuf", "unsat", "6ee6e0675e127fa25583f5804f60fcc8", 14628, 161477,
                 "velev-live-uns-2.0-ebuf.cnf"),
        Instance("atree-braun-9", "unsat", "404e5e1feab38d57a8f10a8f1d666ccd", 892, 3006,
                 "eq.atree.braun.9.unsat.cnf"),
        Instance("minxorminand032", "unsat", "dc8ddb17b01d65aebc2223d4c26f9d00", 10794, 31997,
                 "minxorminand032.cnf"),
        Instance("schup-abp4-k31", "unsat", "87e935f794f0397ab10cdecac94ad0ff", 14809, 48483,
                 "schup-l2s-abp4-1-k31.cnf"),
        Instance("minandmaxor032", "unsat", "7aa9083488761f6a0adf8db702739a78", 16239, 48332,
                 "minandmaxor032.cnf"),
        Instance("maxand064", "unsat", "fb04ad4cd67638d54ff400b9c0bf8726", 14578, 42581,
                 "maxand064.cnf"),
        Instance("vmpc-24", "sat", "220bb8aa093e502c47afcdac3140d67c", 576, 67872,
                 "vmpc_24.cnf"),
        Instance("lambda-l40", "sat", "7038db784772628e70510df5f3a5ce91", 28488, 140544,
                 "q_query_3_l40_lambda.cnf"),
        Instance("vmpc-25", "sat", "ae3d525bc2b1d134b2aadd1f70d61199", 625, 76775,
                 "vmpc_25.cnf"),
        Instance("vmpc-26", "sat", "728d8551228f43ee4b1d76a516144e88", 676, 86424,
                 "vmpc_26.cnf"),
        Instance("diagnosis-ur-10-5p1", "sat", "342b5051905c00be7850050ff6d41658", 104856, 508020,
                 "UR-10-5p1.cnf"),
        Instance("strip-E04F17", "sat", "dfa2742e02d62edd6bea01be4c87d201", 6664, 80716,
                 "E04F17.cnf"),
        Instance("strip-E05F18", "sat", "c6be4aa0528dbebf2ef44e7db82d8124", 7794, 126826,
                 "E05F18.cnf"),
        Instance("md4-zeroout14", "sat", "9f7b07a2434f2147b6e2a2a74214b211", 7089, 121197,
                 "md4__zeroOut_14__freeIn_18__seed_2.cnf"),
    ],
    "huge": [
        Instance("uts-l05-h27", "unsat", "bafe29b777d8546e978ca83952bdcf88", 95421, 439508,
                 "uts-l05-ipc5-h27-unknown.cnf"),
        Instance("blocks-37-120", "unsat", "6d2916a0453dcc757ce187fe29c863aa", 516641, 9436757,
                 "blocks-blocks-37-1.120-NOTKNOWN.cnf"),
        Instance("bubble-pancake-6-6", "unsat", "c1b30b4e03c3024ad9d084e29e79aa46", 2281, 8725,
                 "BubbleVsPancakeSort_6_6.cnf"),
        Instance("minand128", "unsat", "0ff3de964d342de828b09a544fb51f55", 53999, 159692,
                 "minand128.cnf"),
        Instance("simon-fifo8-300", "unsat", "62fbb4341a3f74065e2d13f7c0619f63", 194762, 530713,
                 "simon-s03-fifo8-300.cnf"),
        Instance("manol-pipe-c10nidw", "unsat", "5b5e80f3a48f1bbaca741fa6d5a9da85", 404382, 1204273,
                 "manol-pipe-c10nidw_s.cnf"),
        Instance("md5-zeroout12", "sat", "69aa66915df3f0ab59376e4f05451bd0", 15233, 211949,
                 "md5__zeroOut_12__freeIn_16__seed_2.cnf"),
        Instance("vliw-9stages-bug8", "sat", "125b1b687d66d1b60ac2356117fef571", 521179, 13378617,
                 "9vliw_m_9stages_iq3_C1_bug8.cnf"),
        Instance("lambda-l43", "sat", "8157c6aa84b505772a17e0ccd77b152d", 30771, 153033,
                 "q_query_3_l43_lambda.cnf"),
        Instance("coli-l60", "sat", "195a008f3434898f8af7a966230ca760", 187517, 863483,
                 "q_query_3_L60_coli.sat.cnf"),
        Instance("strip-E04F19", "sat", "01bc4d75a43a8293132d0be627341207", 9044, 295685,
                 "E04F19.cnf"),
        Instance("blocks-36-130", "sat", "4c5d4cce5ac439c0540b76bbf3e9b44c", 530375, 9511460,
                 "blocks-blocks-36-0.130-NOTKNOWN.cnf"),
        Instance("aprove09-20", "sat", "ca84d59560f424f43ba7edc8540a0318", 33054, 108377,
                 "AProVE09-20.cnf"),
        Instance("sha1-zeroout03", "sat", "4cf373cad2b740fcf21c55e830e28a98", 13409, 478985,
                 "sha1__zeroOut_03__freeIn_07__seed_1.cnf"),
    ],
    "unsolved": [
        Instance("divu-624-11", "unsat", "da43a3ef0ef5d34143e765d480dedc7a", 624, 612150,
                 "DivU_624_11.cnf.sanitized.cnf"),
        Instance("engine-5", "unsat", "e3bdd4ce6c61373e6d586c85abb8c6ce", 18788, 214095,
                 "engine_5.cnf"),
        Instance("mp1-21.7", "sat", "cd72a64e1b857fd30b9ec831cf462bf1", 3968, 119208,
                 "mp1-21.7.cnf"),
        Instance("mp1-21.3", "sat", "0f58a7071d2f55a22c5aa62c42e26675", 3968, 119208,
                 "mp1-21.3.cnf"),
        Instance("mp1-21.0", "sat", "c7521de7185e34acff45bb634335c82a", 3968, 119208,
                 "mp1-21.0.cnf"),
        Instance("mizh-sha0-35-3", "sat", "c6c0333f0865d7fcd5621fa80d44c661", 48689, 204067,
                 "mizh-sha0-35-3.cnf"),
        Instance("c3-2-31", "sat", "ccfe15077c8b8b41fc7d96deadb70af8", 2208, 624047,
                 "C3-2-31.cnf"),
        Instance("mizh-md5-47-3", "sat", "d8e9d33780aa854af40e47c5bb86b2f6", 65604, 273522,
                 "g2-mizh-md5-47-3.cnf"),
        Instance("sha256-zeroout00", "sat", "8bab516f1a44b1f0183675b51ab1c87f", 37633, 618749,
                 "sha256__zeroOut_00__freeIn_04__seed_0.cnf"),
        Instance("velev-pipe-sat-b10", "sat", "75e0c8b167b220c2aecb64c9e265c949", 118040, 8804672,
                 "velev-pipe-sat-1.0-b10.cnf"),
        Instance("intel036", "sat", "4db2404ba78dda6f3bc89a2b03057fd2", 1736748, 5506112,
                 "intel036_Iter109.cnf"),
        Instance("edit-distance-041", "unsat", "a7aac5c83f236fd8b3de3275e3f5499d", 24062, 454302,
                 "edit_distance041_183.cnf"),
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
