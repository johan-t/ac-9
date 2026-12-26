"""AC-9 against AC-3, AC-4, AC-5 and a naive fixpoint on random instances. Takes about a minute."""
from math import inf
import random
import time

from ac9 import Rows, _Var, ac9
from baselines.ac3_ac4 import ac3, ac4, counted, naive
from baselines.ac5 import AntiFunctional, Functional, General, Monotonic, ac5

SPAN = range(-2, 10)


def blocks(lo, hi):
    """Aligned blocks ac9 can visit in the run lo..hi (none when the run starts at position 0)."""
    count, c = 0, lo
    while 0 < c <= hi:
        k = min((c & -c).bit_length(), (hi - c + 1).bit_length()) - 1
        count, c = count + 1, c + (1 << k)
    return count


def step_bound(domains, arcs):
    """(sum over runs of 2 * blocks + 1, number of runs): the proven ceiling on ac9's steps."""
    total = runs = 0
    for (i, j), arc in arcs.items():
        J = _Var(domains[j])
        for v in set(domains[i]):
            for lo, hi in J.runs(arc, v):
                total += 2 * blocks(lo, hi) + 1
                runs += 1
    return total, runs


def random_domains(rng, max_vars):
    keep = rng.random()
    return {x: [v for v in SPAN if rng.random() < keep] for x in range(rng.randint(1, max_vars))}


def random_rows(rng):
    """A random interval-coded arc (messy on purpose) and the predicate it stands for."""
    ends = [-inf, inf, *SPAN, -3.5, 4.5, 20]

    def row():
        out = []
        for _ in range(rng.choice([0, 1, 1, 2, 2, 3, 5])):
            a = rng.choice(ends)
            out.append((a, a if rng.random() < 0.3 else rng.choice(ends)))
        return out

    table = {v: row() for v in SPAN}
    return Rows(table.__getitem__), lambda v, w: any(a <= w <= b for a, b in table[v])


def random_pred(rng):
    tight = rng.random()
    R = {(v, w) for v in SPAN for w in SPAN if rng.random() > tight}
    ok = lambda v, w: (v, w) in R
    return ok, ok


def random_directed(rng, max_vars):
    domains = random_domains(rng, max_vars)
    arcs, preds = {}, {}
    density = rng.random()
    for i in domains:
        for j in domains:
            if i != j and rng.random() < density:
                make = random_rows if rng.random() < 0.6 else random_pred
                arcs[i, j], preds[i, j] = make(rng)
    return domains, arcs, preds


def mixed_pair(rng):
    """One constraint between x and y: its two AC-9 arcs, its two AC-5 arcs, and rel(x, y)."""
    c, g = rng.randint(-2, 2), rng.randint(1, 4)
    kind = rng.choice(["eq", "ne", "le", "lt", "dist", "band", "table"])
    flip = lambda rel: (lambda w, v: rel(v, w))
    if kind == "eq":     # x = y + c
        rel = lambda v, w: v == w + c
        return (Rows(lambda v: [(v - c, v - c)]), Rows(lambda w: [(w + c, w + c)]),
                Functional(lambda v: v - c), Functional(lambda w: w + c), rel)
    if kind == "ne":     # x != y + c
        rel = lambda v, w: v != w + c
        return (Rows(lambda v: [(-inf, v - c - 1), (v - c + 1, inf)]),
                Rows(lambda w: [(-inf, w + c - 1), (w + c + 1, inf)]),
                AntiFunctional(lambda v: v - c), AntiFunctional(lambda w: w + c), rel)
    if kind in ("le", "lt"):   # x <= y + c  or  x < y + c
        s = kind == "lt"
        rel = (lambda v, w: v < w + c) if s else (lambda v, w: v <= w + c)
        return (Rows(lambda v: [(v - c + s, inf)]), Rows(lambda w: [(-inf, w + c - s)]),
                Monotonic(rel), Monotonic(flip(rel), flipped=True), rel)
    if kind == "dist":   # |x - y| >= g
        rel = lambda v, w: abs(v - w) >= g
        row = Rows(lambda v: [(-inf, v - g), (v + g, inf)])
    elif kind == "band":  # |x - y| <= g
        rel = lambda v, w: abs(v - w) <= g
        row = Rows(lambda v: [(v - g, v + g)])
    else:
        tight = rng.random()
        R = {(v, w) for v in SPAN for w in SPAN if rng.random() > tight}
        rel = lambda v, w: (v, w) in R
        return rel, flip(rel), General(rel), General(flip(rel)), rel
    return row, row, General(rel), General(flip(rel)), rel


def random_symmetric(rng):
    domains = random_domains(rng, 6)
    arcs9, arcs5, preds = {}, {}, {}
    density = rng.random()
    for i in domains:
        for j in domains:
            if i < j and rng.random() < density:
                arcs9[i, j], arcs9[j, i], arcs5[i, j], arcs5[j, i], rel = mixed_pair(rng)
                preds[i, j] = rel
                preds[j, i] = lambda w, v, rel=rel: rel(v, w)
    return domains, arcs9, arcs5, preds


def cycle(n, d, forward, backward, rows_forward, rows_backward):
    """x_0 .. x_{n-1} over 0..d-1 with the same constraint on every (x_i, x_{i+1 mod n})."""
    preds, arcs9, ahead = {}, {}, set()
    for i in range(n):
        j = (i + 1) % n
        preds[i, j], preds[j, i] = forward, backward
        arcs9[i, j], arcs9[j, i] = rows_forward, rows_backward
        ahead.add((i, j))
    return {x: range(d) for x in range(n)}, preds, arcs9, ahead


def timed(run):
    start = time.perf_counter()
    result = run()
    return result, time.perf_counter() - start


if __name__ == "__main__":
    rng = random.Random(9)

    worst = max(blocks(lo, hi) - max(1, 2 * ((hi - lo + 1).bit_length() - 1))
                for lo in range(1, 400) for hi in range(lo, 400))
    assert worst <= 0
    print("blocks:    a run of length l has at most max(1, 2*floor(log2 l)) blocks (all runs < 400)")

    pruned = wiped = slack = 0
    for _ in range(150_000):
        domains, arcs, preds = random_directed(rng, 6)
        expected = naive(domains, preds)
        steps = [0]
        assert ac9(domains, arcs, steps) == expected
        bound, _ = step_bound(domains, arcs)
        assert steps[0] <= bound
        slack = max(slack, steps[0] / bound if bound else 0)
        pruned += expected != {x: set(v) for x, v in domains.items()}
        wiped += any(domains[x] and not expected[x] for x in domains)
    print(f"directed:  150000 instances agree (AC-9 == fixpoint), steps within the bound "
          f"(worst {slack:.2f} of it); {pruned} pruned, {wiped} wiped out")

    for _ in range(5_000):
        domains, arcs, preds = random_directed(rng, 14)
        steps = [0]
        assert ac9(domains, arcs, steps) == ac4(domains, preds) == naive(domains, preds)
        assert steps[0] <= step_bound(domains, arcs)[0]
    print("large:     5000 instances up to 14 variables agree (AC-9 == AC-4 == fixpoint)")

    for _ in range(100_000):
        domains, arcs9, arcs5, preds = random_symmetric(rng)
        expected = naive(domains, preds)
        steps = [0]
        assert ac9(domains, arcs9, steps) == expected
        assert steps[0] <= step_bound(domains, arcs9)[0]
        assert ac5(domains, arcs5) == expected
        assert ac4(domains, preds) == expected
        assert ac3(domains, preds) == expected
    print("symmetric: 100000 arithmetic instances agree "
          "(AC-9 == AC-5 == AC-4 == AC-3 == fixpoint)")

    # Bigger, sparser domains with interior runs: values 0, 3, 6, ... and windows that miss them.
    for _ in range(2_000):
        n, d = rng.randint(2, 8), rng.randint(1, 60)
        domains = {x: [3 * v for v in range(d) if rng.random() < 0.9] for x in range(n)}
        arcs, preds = {}, {}
        for i in range(n):
            for j in range(n):
                if i != j and rng.random() < 0.35:
                    width, shift = rng.randint(0, 25), rng.randint(-40, 40)
                    gap = rng.randint(0, 60)
                    table = {3 * v: [(3 * v + shift, 3 * v + shift + width),
                                     (3 * v + shift + gap, 3 * v + shift + gap + width)]
                             for v in range(d)}
                    arcs[i, j] = Rows(table.__getitem__)
                    preds[i, j] = lambda v, w, t=table: any(a <= w <= b for a, b in t[v])
        steps = [0]
        assert ac9(domains, arcs, steps) == ac4(domains, preds)
        assert steps[0] <= step_bound(domains, arcs)[0]
    print("windows:   2000 two-window instances up to 60 values agree (AC-9 == AC-4)")

    # The three AC-5 classes cost a constant number of steps per run.
    lt, gt = (lambda a, b: a < b), (lambda a, b: a > b)
    print("\n'<' cycle, 10 variables (inconsistent): constraint checks vs AC-9 steps")
    for d in (20, 40, 80, 160):
        domains, preds, arcs9, ahead = cycle(
            10, d, lt, gt, Rows(lambda v: [(v + 1, inf)]), Rows(lambda w: [(-inf, w - 1)]))
        t3, t4, t5, t9 = [0], [0], [0], [0]
        r3 = ac3(domains, counted(preds, t3))
        r4 = ac4(domains, counted(preds, t4))
        r5 = ac5(domains, {arc: Monotonic(ok, flipped=arc not in ahead)
                           for arc, ok in counted(preds, t5).items()})
        r9 = ac9(domains, arcs9, t9)
        assert r3 == r4 == r5 == r9 and not any(r9.values())
        bound, runs = step_bound(domains, arcs9)
        assert t9[0] <= runs
        print(f"  d={d:>3}: AC-3 {t3[0]:>8}  AC-4 {t4[0]:>7}  AC-5 {t5[0]:>5}  "
              f"AC-9 {t9[0]:>5}  (e*d = {len(preds) * d})")

    # A constraint AC-5 has no class for: 1 <= x_{i+1} - x_i <= w, one interior window per row.
    print("\nwindow cycle 1 <= x[i+1] - x[i] <= d/4, 10 variables (inconsistent)")
    for d in (20, 40, 80, 160, 320, 640):
        w = d // 4
        fwd = lambda v, u, w=w: 1 <= u - v <= w
        bwd = lambda u, v, w=w: 1 <= u - v <= w
        domains, preds, arcs9, _ = cycle(
            10, d, fwd, bwd, Rows(lambda v, w=w: [(v + 1, v + w)]),
            Rows(lambda u, w=w: [(u - w, u - 1)]))
        t4, t9 = [0], [0]
        r9, s9 = timed(lambda: ac9(domains, arcs9, t9))
        bound, runs = step_bound(domains, arcs9)
        assert t9[0] <= bound
        line = f"  d={d:>3}: AC-9 {t9[0]:>6} steps {s9 * 1000:>7.1f} ms"
        if d <= 320:
            r4, s4 = timed(lambda: ac4(domains, counted(preds, t4)))
            assert r4 == r9 and not any(r9.values())
            line += f"   AC-4 {t4[0]:>8} checks {s4 * 1000:>8.1f} ms"
        print(line + f"   (e*d = {len(preds) * d})")
