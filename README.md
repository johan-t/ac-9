# AC-9

AC-9 is an arc consistency algorithm for constraints that are given as ranges, such as "start between 9:00 and 11:30, or between 14:00 and 15:00". This repository has a Lean 4 proof about a model of it, a Python and a C++ implementation, and a benchmark that includes the cases it loses.

If you want the idea with pictures, start with the [interactive explainer](https://johantrieloff.com/ac-9). This is the technical follow-up.

I'm a computer science student at TU Berlin. I asked Claude Fable 5.2, half as a joke, to invent a better arc consistency algorithm, and it came back with this one. Claude also wrote the proof, the code and the benchmarks.

## Is it new?

Probably not in its parts. AC-9 combines ideas from AC-5, AC-6 and watched literals with power-of-two blocks. I found no paper with this exact combination, but that doesn't mean there is none. [RELATED_WORK.md](RELATED_WORK.md) lists the closest papers and what they share with AC-9. If you know a closer one, please open an issue.

## How it works

For every value `v` of `x` and every constraint between `x` and `y`, you get the values of `y` that fit `v` as a sorted list of ranges. AC-6 would remember one fitting value of `y` and look for another when that value disappears. AC-9 remembers one part of a range that still has a live value in it:

- If the range reaches the first live value of `y`, it is alive as long as that first value is not past the end of the range. AC-9 waits for the low end of the domain to move that far.
- If the range reaches the last live value, the same works from the other side.
- Otherwise AC-9 cuts the range into aligned power-of-two blocks and watches the first block that still has a live value. The range 5 to 14, for example, is cut into 5, 6–7, 8–11, 12–13 and 14.

When a value is deleted, AC-9 looks up the whole dead stretch around it. Only watches on blocks and domain ends that died with this stretch wake up, and each one moves forward to the next live part. If there is none left, its own value is deleted too.

A range of length `l` has at most `2·⌊log₂ l⌋ + 2` blocks, so a watch moves about `2·log₂ l` times per range, where AC-6 can move up to `l` times.

## What is proved

[`proof/AC9.lean`](proof/AC9.lean) models AC-9 as a transition system. It uses only Lean's core library and has no `sorry`.

| Theorem | Statement |
|---|---|
| `ac9_correct` | When no work is left, the remaining values are the largest arc consistent subdomain. |
| `ac9_confluent` | The result doesn't depend on the order of the steps. |
| `ac9_terminates` | There is no infinite execution. |
| `code_steps_le` | An execution that chooses blocks like the implementation takes at most `2·e·d + Σ (2·B + 2)` steps, summed over all ranges. `B` is 0 for a range that touches an end of the initial domain, and at most `min(l, 2·⌊log₂ l⌋ + 2)` for any other. |
| `code_terminal` | Where such an execution stops, the result is correct. |

Here `e` is the number of directed constraints and `d` the domain size.

The proof does not cover:

- **The code.** `python/test_refinement.py` runs the Python version next to the model and checks that every action is a legal step (63,000 runs). That is a test.
- **The running time.** `code_steps_le` counts steps of the model. Finding a dead stretch is one step there, and real data structures have to do that work.
- **Whether the log factor is needed.** It comes from the blocks. The model itself would also allow a watch on a whole range.

## Benchmark

All competitors get the same ranges. They are AC-3 with prefix sums and three versions of AC-6, which remember the first, the last or a random fitting value.

Each instance has 100 or 200 variables with 3,000 values and two irregular windows per value. After the first propagation, 20 variables lose most of their values one at a time, and arc consistency is restored after every deletion. The order of the deletions matters a lot, so there are four: from the front, from the back, ten variables from each side ("mixed"), and random.

The table shows one of the eight instance types, a tree of 200 variables with windows of up to 1,200 values. Times are in milliseconds and include setup, as the median of three seeds on an Apple M4 Pro.

| Deletions | Order | AC-3 | AC-6 first | AC-6 last | AC-6 random | AC-9 |
|---|---|---:|---:|---:|---:|---:|
| solid | mixed | 486 | 79.3 | 58.6 | 18.8 | **7.9** |
| solid | front | 499 | 164 | **4.3** | 26.3 | 8.3 |
| solid | back | 486 | **4.7** | 107 | 9.2 | 7.4 |
| solid | random | 354 | 7.7 | **6.0** | 11.9 | 7.8 |
| gaps | mixed | 395 | 6.6 | **5.7** | 9.2 | 6.1 |
| gaps | front | 397 | 7.1 | **4.4** | 9.0 | 5.7 |
| gaps | back | 392 | **5.2** | 6.6 | 10.0 | 6.4 |
| gaps | random | 396 | 6.2 | **5.6** | 10.1 | 6.5 |

"Solid" means that one stretch of 70% of the values is deleted without a gap. With "gaps", about 20% of the values survive, spread over the domain.

Over all 64 cases:

- With solid deletions in mixed order, AC-9 was the fastest in 6 of 8 instance types, by up to 3.2×. In the other two it was 1.3× and 1.4× slower than the best.
- With solid deletions in any other order, it always lost to at least one version of AC-6, by 1.2× to 5×.
- With gaps, AC-9 and AC-6 are close. AC-9 ranged from 1.1× faster to 1.5× slower than the best.
- AC-9's worst result was 5× slower than the best algorithm for that case. For the AC-6 versions it was 9× (random), 23× (last) and 62× (first).

If you know the order in which values disappear, pick the matching version of AC-6. AC-9 is useful when you don't.

There are also cases where you shouldn't use it at all:

- **Fixed offsets** such as "15 minutes to 3 hours before". A method in the style of AC-5 that computes the affected values directly was 2× to 3.7× faster.
- **Propagating only once.** On fixed offsets, a bitset version of AC-3 was 4.8× faster.
- **Tables without a pattern.** AC-9 first has to test every pair to find the ranges. With 320 values it was 100× slower than AC-2001 (`python/bench_tables.py`).

I haven't compared it with real solvers such as OR-Tools or Gecode, and I haven't tested it inside a backtracking search, where deletions have to be undone. All instances are synthetic. The raw numbers are in [`bench/results.csv`](bench/results.csv).

## Run it

The proof needs [elan](https://github.com/leanprover/elan), which installs the right Lean version. Compiling takes a few seconds.

```bash
sh proof/check.sh
```

The Python version needs Python 3.10 or newer and no packages.

```bash
cd python
python3 test_ac9.py
python3 test_refinement.py
```

The benchmark needs a C++17 compiler (Clang or GCC). `make test` compares every algorithm with a naive one on 20,000 random networks. `make report` prints the results in `results.csv`. `make results` measures them again on your machine, which takes about two minutes.

```bash
cd bench
make test
make report
```

A small example in Python:

```python
from ac9 import Rows, ac9

# y starts 1 to 3 slots after x
domains = {"x": range(10), "y": range(5)}
constraints = {
    ("x", "y"): Rows(lambda x: [(x + 1, x + 3)]),
    ("y", "x"): Rows(lambda y: [(y - 3, y - 1)]),
}
print(ac9(domains, constraints))  # {'x': {0, 1, 2, 3}, 'y': {1, 2, 3, 4}}
```

## Files

```
proof/    AC9.lean, a check for unexpected axioms, and the Lean version
python/   ac9.py, its tests, and AC-3, AC-4, AC-5, AC-6 and AC-2001 as baselines
bench/    the C++ versions, the instance generator and the results
```

## License

[MIT](LICENSE)
