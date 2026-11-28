#!/bin/bash
# Usage: bench/run.sh SOLVER TIER [save]
#
# Runs SOLVER on every file in bench/TIER/unsat and bench/TIER/sat. For each
# file it prints:
#   seconds        wall-clock time
#   speedup        the baseline's cycles divided by this run's cycles
#   x minisat      how many times slower than minisat the solver is
#   MB             peak resident memory
#   x baseline     peak resident memory divided by the baseline's
#   ins (G)        billions of instructions
#   ins/cycle      instructions per cycle
#   L2 miss/kins   L2 cache misses per 1000 instructions
# Cycles, instructions and misses are perf's user-space counts.
#
# With "save", this run becomes the baseline in bench/baseline-TIER-HOST.txt.
# Each machine has its own baseline.
#
# The speedup compares cycles because they vary less between runs than time
# does: 0.2% against up to 4%. Two runs of the same search differ by under
# 0.1% in instructions.
#
# Compare the geometric means, not single files. A change in decision order
# moves individual files by tens of percent in either direction. The means
# leave out the satisfiable files, which move far more than that.
#
# A timeout is a result, not a failure, unless the baseline solved that file.
# A wrong answer is always a failure.
#
# Sources:
#   assoc-N, wang-N        generated from Circuit (associativity of addition,
#                          injectivity of the Wang hash, N-bit words)
#   adder-ks-N             generators/adder_ks.py: ripple-carry adder equals
#                          Kogge-Stone adder
#   mul-tree-N             generators/mul_tree.py: shift-and-add multiplier
#                          equals adder-tree multiplier
#   mul-tree-shared-N      the same, with the partial products shared
#   mul-succ-N             generators/mul_succ.py: (x + 1) * y = x * y + y
#   barrel, queueinvar,    Biere et al., bounded model checking examples
#   longmult               https://www.cs.cmu.edu/~modelcheck/bmc/bmc-benchmarks.html
#   pipeN                  Velev, pipe_unsat_1.0 (Npipe_k)
#                          https://cs.ubc.ca/~hoos/SATLIB/I-Velev03/index.htm
#   uf150, uuf150          SATLIB uniform random 3-SAT
#   rand200, rand225       random 3-SAT at 4.26 clauses per variable

solver=$1
tier=$2
save=$3
limit=${LIMIT:-120}
dir=$(dirname "$0")/$tier
baseline=$(dirname "$0")/baseline-$tier-$(hostname).txt
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
results=$work/results
failed=0

# perf has no generic name for L2 misses.
case $(awk '/^vendor_id/ { print $3; exit }' /proc/cpuinfo) in
  AuthenticAMD) l2_misses=l2_cache_req_stat.ic_dc_miss_in_l2:u ;;
  GenuineIntel) l2_misses=l2_rqsts.miss:u ;;
  *) echo "no L2 miss event known for this CPU vendor" >&2; exit 2 ;;
esac

# Prints the milliseconds, cycles, peak resident kilobytes, instructions and
# L2 misses of a command on a file. The first field is "timeout" or "wrong"
# and the rest are "-" if the command did not exit with the expected status.
measure() {
  local expected=$1 file=$2
  shift 2
  local status
  timeout "$limit" \
    perf stat -o "$work/perf" -e "instructions:u,cycles:u,$l2_misses" \
    /usr/bin/time -q -f %M -o "$work/rss" \
    "$@" "$file" > /dev/null 2>&1
  status=$?
  if [ "$status" -eq 124 ]; then
    echo timeout - - - -
  elif [ "$status" -ne "$expected" ]; then
    echo wrong - - - -
  else
    awk -v l2_misses="$l2_misses" -v rss="$(cat "$work/rss")" '
      { gsub(/,/, "", $1) }
      $2 ~ /:u$/ { count[$2] = $1 }
      /seconds time elapsed/ { ms = int($1 * 1000) }
      END { print ms, count["cycles:u"], rss, count["instructions:u"], count[l2_misses] }
    ' "$work/perf"
  fi
}

run() {
  local file=$1 expected=$2
  local name ms cycles rss instructions misses before reference
  name=$(basename "$file" .cnf)
  read -r ms cycles rss instructions misses < <(measure "$expected" "$file" "$solver")
  before=$(awk -v n="$name" '$1 == n { print $2, $3, $4 }' "$baseline" 2> /dev/null)
  reference=-
  if command -v minisat > /dev/null; then
    read -r reference _ < <(measure "$expected" "$file" minisat -verb=0)
  fi
  if [ "$ms" = wrong ]; then
    failed=1
  elif [ "$ms" = timeout ] && [ -n "$before" ] && [ "${before%% *}" != timeout ]; then
    failed=1
  fi
  echo "$name $ms $cycles $rss $instructions $misses ${before:-- - -} $reference $expected" >> "$results"
  tail -n 1 "$results" | awk "$fields"'
    {
      printf "%-22s %9s %8s %10s %6s %11s %8s %10s %13s\n", $1, time(ms), per(before_cycles, cycles, 1),
        slower(ms, reference), megabytes(rss), per(rss, before_rss, 1),
        billions(instructions), per(instructions, cycles, 1), per(misses, instructions, 1000)
    }'
}

# Shared by the per-file rows and the summary.
# A millisecond floor keeps the minisat ratio finite for instant runs.
fields='
  { ms = $2; cycles = $3; rss = $4; instructions = $5; misses = $6 }
  { before_ms = $7; before_cycles = $8; before_rss = $9; reference = $10; expected = $11 }
  function isnum(x) { return x ~ /^[0-9]+$/ }
  function floor1(ms) { return ms < 1 ? 1 : ms }
  function time(ms) { return isnum(ms) ? sprintf("%.3f", ms / 1000) : toupper(ms) }
  function slower(ms, reference) { return isnum(ms) && isnum(reference) ? sprintf("%.1f", floor1(ms) / floor1(reference)) : "-" }
  function megabytes(kb) { return isnum(kb) ? sprintf("%.0f", kb / 1024) : "-" }
  function billions(n) { return isnum(n) ? sprintf("%.3f", n / 1e9) : "-" }
  function per(a, b, scale) { return isnum(a) && isnum(b) ? sprintf("%.2f", scale * a / b) : "-" }
'

printf '%-22s %9s %8s %10s %6s %11s %8s %10s %13s\n' \
  "" seconds speedup "x minisat" MB "x baseline" "ins (G)" ins/cycle "L2 miss/kins"

for file in "$dir"/unsat/*.cnf; do run "$file" 20; done
for file in "$dir"/sat/*.cnf; do run "$file" 10; done

awk "$fields"'
  {
    files++
    if (isnum(ms)) { solved++; total += ms }
    # The time to find a model depends on luck in the search, so the means
    # cover the unsatisfiable files only.
    if (expected != 20) next
    if (isnum(cycles) && isnum(before_cycles)) { logspeedup += log(before_cycles / cycles); compared++ }
    if (isnum(ms) && isnum(reference)) { logslower += log(floor1(ms) / floor1(reference)); referenced++ }
  }
  END {
    printf "\nsolved %d of %d in %s seconds\n", solved, files, time(total)
    if (compared) printf "speedup over baseline, geometric mean of unsat: %.2f\n", exp(logspeedup / compared)
    if (referenced) printf "times slower than minisat, geometric mean of unsat: %.1f\n", exp(logslower / referenced)
  }
' "$results"

if [ "$save" = save ]; then
  awk '{ print $1, $2, $3, $4 }' "$results" > "$baseline"
  echo "saved $baseline"
fi

exit $failed
