"""The worst case for AC-9: tables without any pattern, given as a black-box predicate.
AC-9 has to test every pair just to find its ranges; AC-2001 and AC-6 stop at the first match."""
import random
import time

from ac9 import ac9
from baselines.ac3_ac4 import naive
from baselines.ac6_ac2001 import ac2001, ac6
from test_ac9 import random_directed


def random_table(n, d, seed):
    """Half of all pairs allowed, on a cycle: consistent, nothing to prune."""
    rng = random.Random(seed)
    preds = {}
    for i in range(n):
        j = (i + 1) % n
        R = {(v, u) for v in range(d) for u in range(d) if rng.random() < 0.5}
        preds[i, j] = lambda v, u, R=R: (v, u) in R
        preds[j, i] = lambda u, v, R=R: (v, u) in R
    return {x: range(d) for x in range(n)}, preds, dict(preds)


def best(run):
    times = []
    for _ in range(3):
        start = time.perf_counter()
        out = run()
        times.append(time.perf_counter() - start)
    return out, min(times) * 1000


if __name__ == "__main__":
    rng = random.Random(2001)
    for _ in range(20_000):
        domains, _, preds = random_directed(rng, 6)
        expected = naive(domains, preds)
        assert ac2001(domains, preds, [0]) == ac6(domains, preds, [0]) == expected
    print("AC-2001 and AC-6 agree with the fixpoint on 20000 random instances\n")
    print(f"{'d':>4}{'AC-9 ms':>10}{'AC-2001 ms':>12}{'AC-6 ms':>10}")
    for d in (40, 80, 160, 320):
        domains, preds, arcs = random_table(10, d, 7)
        r9, t9 = best(lambda: ac9(domains, arcs))
        r1, t1 = best(lambda: ac2001(domains, preds, [0]))
        r6, t6 = best(lambda: ac6(domains, preds, [0]))
        assert r9 == r1 == r6
        print(f"{d:>4}{t9:>10.1f}{t1:>12.1f}{t6:>10.1f}")
