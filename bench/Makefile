CXX ?= c++
CXXFLAGS ?= -O3 -march=native -std=c++17 -Wall

bench: main.cpp network.hpp ac9.hpp baselines.hpp
	$(CXX) $(CXXFLAGS) -o $@ main.cpp

test: bench
	./bench test

# Overwrites results.csv. Four races at a time by default; JOBS=1 is slower and quieter.
JOBS ?= 4
results: bench
	{ for g in tree graph; do for r in hour minute; do for l in 120 1200; do for c in gaps solid; do for o in front back mixed random; do \
	  echo $$g $$r $$l $$c $$o; done; done; done; done; done; \
	  echo fixed gaps once; for c in gaps solid; do for o in front back mixed random; do echo fixed $$c $$o; done; done; } \
	| xargs -P $(JOBS) -L 1 sh -c './bench "$$@"' bench > results.csv.tmp
	sort -s -t, -k1,1 -k2,2n results.csv.tmp > results.csv
	rm results.csv.tmp

report:
	python3 report.py results.csv

clean:
	rm -f bench results.csv.tmp

.PHONY: test results report clean
