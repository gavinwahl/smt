# Profiled builds go in their own directory so that they do not replace the
# optimized build.
PROF = --enable-profiling --profiling-detail=none \
       --ghc-options=-fprof-late --ghc-options=-rtsopts \
       --builddir=dist-prof

# hspec arguments. For example:
#   make test MATCH='/CDCL/rup refutation/' SEED=1956039130
HSPEC = $(if $(MATCH),--match "$(MATCH)") $(if $(SEED),--seed $(SEED))

# PERF=0 is the same as leaving PERF out.
PERF_RUNS = $(filter-out 0,$(PERF))

.PHONY: build test sat prof prof-test bench bench-save prof-bench bench-fetch

build:
	cabal build all

# GHC does not recompile a module when -fcheck-prim-bounds changes.
# Each build directory is used either always with it or never.
CHECK_BOUNDS = --ghc-options=-fcheck-prim-bounds --constraint='vector +unsafechecks'

test:
	cabal test $(CHECK_BOUNDS) --builddir=dist-checked --test-show-details=direct --test-options='$(HSPEC)'

# make sat FILE=puzzle.cnf
# make sat FILE=puzzle.cnf PERF=5    perf stat over 5 runs in place of time
# make sat FILE=puzzle.cnf PERF=5 PERF_FLAGS="-e L1-dcache-load-misses:u"
# perf estimates the counts when it is given more events than the CPU has
# counters.
PERF_EVENTS = instructions:u,cycles:u,branch-misses:u,cache-misses:u
PERF_STAT = perf stat -r $(PERF_RUNS) --table -e $(PERF_EVENTS) $(PERF_FLAGS)

sat:
	cabal build -v0 exe:sat
	BIN=$$(cabal list-bin exe:sat); $(if $(PERF_RUNS),$(PERF_STAT),time) $$BIN $(FILE); rc=$$?; [ $$rc -eq 10 ] || [ $$rc -eq 20 ]

# make prof FILE=puzzle.cnf
# Writes sat.prof.
prof:
	cabal run -v0 exe:sat $(PROF) -- $(FILE) +RTS -p -RTS; rc=$$?; [ $$rc -eq 10 ] || [ $$rc -eq 20 ]

# Runs the tests with a stack trace for every exception raised.
prof-test:
	cabal test $(PROF) $(CHECK_BOUNDS) --builddir=dist-prof-checked --test-show-details=direct --test-options='$(HSPEC) +RTS -xc -RTS'

# make bench              the quick tier
# make bench TIER=long    the long tier
# make bench TIER=big     the big tier, after make bench-fetch TIER=big
# make bench TIER=huge    the huge tier, after make bench-fetch TIER=huge
# make bench TIER=unsolved  the unsolved tier, after make bench-fetch
#                         TIER=unsolved
# make bench LIMIT=300    seconds allowed per file
# make bench PERF=1       also shows instructions and cache misses
# make bench SHUFFLES=3   the mean of 3 runs of each file, each with the
#                         literals of its clauses in a different order
# Prints each file's time, its speedup over the saved baseline, how many
# times slower than minisat it is, its peak resident memory, its conflicts
# against the baseline's, its propagations per conflict, and its and
# minisat's propagations per second.
TIER = quick
BENCH = bench/run.py $$(cabal list-bin exe:sat) $(TIER) \
        $(if $(LIMIT),--limit $(LIMIT)) $(if $(PERF_RUNS),--perf) \
        $(if $(SHUFFLES),--shuffles $(SHUFFLES))

bench:
	cabal build -v0 exe:sat
	$(BENCH)

# make bench-fetch TIER=big
# Downloads the big, huge or unsolved tier. Their files are not in the
# repository.
bench-fetch:
	bench/fetch.py $(TIER)

# Makes this run the baseline that later runs on this machine are compared
# with.
bench-save:
	cabal build -v0 exe:sat
	$(BENCH) --save

# One profile covering every file in the quick tier. Writes sat.prof.
bench-prof:
	cabal run -v0 exe:sat $(PROF) -- bench/quick/unsat/*.cnf bench/quick/sat/*.cnf +RTS -p -RTS
