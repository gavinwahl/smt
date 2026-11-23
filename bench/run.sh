#!/bin/bash
# Usage: bench/run.sh SOLVER TIER [save]
#
# Runs SOLVER on every file in bench/TIER/unsat and bench/TIER/sat. For each
# file it prints the time, the speedup over the saved baseline, and how many
# times slower than minisat the solver is. With "save", the times become the
# new baseline in bench/baseline-TIER.txt.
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
baseline=$(dirname "$0")/baseline-$tier.txt
results=$(mktemp)
trap 'rm -f "$results"' EXIT
failed=0

# Prints the milliseconds a command took on a file, or "timeout" or "wrong".
time_ms() {
  local expected=$1 file=$2
  shift 2
  local start end status
  start=$(date +%s%N)
  timeout "$limit" "$@" "$file" > /dev/null 2>&1
  status=$?
  end=$(date +%s%N)
  if [ "$status" -eq 124 ]; then
    echo timeout
  elif [ "$status" -ne "$expected" ]; then
    echo wrong
  else
    echo $(( (end - start) / 1000000 ))
  fi
}

run() {
  local file=$1 expected=$2
  local name ms before reference
  name=$(basename "$file" .cnf)
  ms=$(time_ms "$expected" "$file" "$solver")
  before=$(awk -v n="$name" '$1 == n { print $2 }' "$baseline" 2> /dev/null)
  reference=-
  if command -v minisat > /dev/null; then
    reference=$(time_ms "$expected" "$file" minisat -verb=0)
  fi
  if [ "$ms" = wrong ]; then
    failed=1
  elif [ "$ms" = timeout ] && [ -n "$before" ] && [ "$before" != timeout ]; then
    failed=1
  fi
  echo "$name $ms ${before:--} $reference $expected" >> "$results"
  tail -n 1 "$results" | awk "$ratios"'
    { printf "%-22s %9s %10s %11s\n", $1, time($2), speedup($2, $3), slower($2, $4) }'
}

# Shared by the per-file rows and the summary.
# A millisecond floor keeps the ratios finite for instant runs.
ratios='
  function isnum(x) { return x ~ /^[0-9]+$/ }
  function floor1(ms) { return ms < 1 ? 1 : ms }
  function time(ms) { return isnum(ms) ? sprintf("%.3f", ms / 1000) : toupper(ms) }
  function speedup(ms, before) { return isnum(ms) && isnum(before) ? sprintf("%.2f", floor1(before) / floor1(ms)) : "-" }
  function slower(ms, reference) { return isnum(ms) && isnum(reference) ? sprintf("%.1f", floor1(ms) / floor1(reference)) : "-" }
'

printf '%-22s %9s %10s %11s\n' "" seconds speedup "x minisat"

for file in "$dir"/unsat/*.cnf; do run "$file" 20; done
for file in "$dir"/sat/*.cnf; do run "$file" 10; done

awk "$ratios"'
  {
    files++
    if (isnum($2)) { solved++; total += $2 }
    # The time to find a model depends on luck in the search, so the means
    # cover the unsatisfiable files only.
    if ($5 != 20) next
    if (isnum($2) && isnum($3)) { logspeedup += log(floor1($3) / floor1($2)); compared++ }
    if (isnum($2) && isnum($4)) { logslower += log(floor1($2) / floor1($4)); referenced++ }
  }
  END {
    printf "\nsolved %d of %d in %s seconds\n", solved, files, time(total)
    if (compared) printf "speedup over baseline, geometric mean of unsat: %.2f\n", exp(logspeedup / compared)
    if (referenced) printf "times slower than minisat, geometric mean of unsat: %.1f\n", exp(logslower / referenced)
  }
' "$results"

if [ "$save" = save ]; then
  awk '{ print $1, $2 }' "$results" > "$baseline"
  echo "saved $baseline"
fi

exit $failed
