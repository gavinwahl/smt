# Profiled builds go in their own directory so that they do not replace the
# optimized build.
PROF = --enable-profiling --profiling-detail=none \
       --ghc-options=-fprof-late --ghc-options=-rtsopts \
       --builddir=dist-prof

# hspec arguments. For example:
#   make test MATCH='/CDCL/rup refutation/' SEED=1956039130
HSPEC = $(if $(MATCH),--match "$(MATCH)") $(if $(SEED),--seed $(SEED))

.PHONY: build test sat prof prof-test bench bench-save prof-bench

build:
	cabal build all

test:
	cabal test --test-show-details=direct --test-options='$(HSPEC)'

# make sat FILE=puzzle.cnf
sat:
	cabal run -v0 exe:sat -- $(FILE); rc=$$?; [ $$rc -eq 10 ] || [ $$rc -eq 20 ]

# make prof FILE=puzzle.cnf
# Writes sat.prof.
prof:
	cabal run -v0 exe:sat $(PROF) -- $(FILE) +RTS -p -RTS; rc=$$?; [ $$rc -eq 10 ] || [ $$rc -eq 20 ]

# Runs the tests with a stack trace for every exception raised.
prof-test:
	cabal test $(PROF) --test-show-details=direct --test-options='$(HSPEC) +RTS -xc -RTS'

# make bench              the quick tier
# make bench TIER=long    the long tier
# Prints each file's time, its speedup over the saved baseline, how many
# times slower than minisat it is, its peak resident memory, and counters
# from perf.
TIER = quick

bench:
	cabal build -v0 exe:sat
	bench/run.sh $$(cabal list-bin exe:sat) $(TIER)

# Makes this run the baseline that later runs on this machine are compared
# with.
bench-save:
	cabal build -v0 exe:sat
	bench/run.sh $$(cabal list-bin exe:sat) $(TIER) save

# One profile covering every file in the quick tier. Writes sat.prof.
bench-prof:
	cabal run -v0 exe:sat $(PROF) -- bench/quick/unsat/*.cnf bench/quick/sat/*.cnf +RTS -p -RTS
