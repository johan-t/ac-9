"""AC-5 (Van Hentenryck, Deville & Teng, 1992) checked against AC-3, AC-4 and a naive fixpoint."""
from collections import defaultdict, deque
import random

from baselines.ac3_ac4 import ac3, ac4, counted, naive


class Domain:
    """Ordered finite domain: membership, size, min, max, neighbours and removal are all O(1)."""

    def __init__(self, values):
        ordered = sorted(set(values))
        self._prev = dict(zip(ordered, [None] + ordered[:-1]))
        self._next = dict(zip(ordered, ordered[1:] + [None]))
        self.min = ordered[0] if ordered else None
        self.max = ordered[-1] if ordered else None

    def __contains__(self, v):
        return v in self._prev

    def __len__(self):
        return len(self._prev)

    def __iter__(self):
        v = self.min
        while v is not None:
            yield v
            v = self._next[v]

    def prev(self, v):
        return self._prev[v]

    def next(self, v):
        return self._next[v]

    def remove(self, v):
        p, n = self._prev.pop(v), self._next.pop(v)
        if p is None:
            self.min = n
        else:
            self._next[p] = n
        if n is None:
            self.max = p
        else:
            self._prev[n] = p


# An arc (i, j) is described from i's side: which w in D[j] support a value v in D[i].
# arc_cons(Di, Dj) returns the values of Di without support, plus the arc's
# local_arc_cons(w): the values of Di that lost their last support when w left Dj.


class General:
    """Any predicate ok(v, w), with AC-4's counters: O(d^2) for the arc."""

    def __init__(self, ok):
        self.ok = ok

    def arc_cons(self, Di, Dj):
        count, supports, delta = {}, defaultdict(list), []
        for v in Di:
            total = 0
            for w in Dj:
                if self.ok(v, w):
                    total += 1
                    supports[w].append(v)
            if total:
                count[v] = total
            else:
                delta.append(v)

        def local_arc_cons(w):
            gone = []
            for v in supports.pop(w, ()):
                count[v] -= 1
                if count[v] == 0 and v in Di:
                    gone.append(v)
            return gone

        return delta, local_arc_cons


class Functional:
    """v is supported by f(v) and nothing else (x = y + c, x = 2y, ...): O(d) for the arc."""

    def __init__(self, f):
        self.f = f

    def arc_cons(self, Di, Dj):
        preimage, delta = defaultdict(list), []
        for v in Di:
            w = self.f(v)
            if w in Dj:
                preimage[w].append(v)
            else:
                delta.append(v)
        return delta, lambda w: [v for v in preimage.pop(w, ()) if v in Di]


class AntiFunctional:
    """v is supported by everything except f(v) (x != y, x != y + c, ...): O(d) for the arc."""

    def __init__(self, f):
        self.f = f

    def arc_cons(self, Di, Dj):
        preimage = defaultdict(list)
        for v in Di:
            preimage[self.f(v)].append(v)

        def unsupported(_w=None):
            if len(Dj) > 1:
                return ()
            if not Dj:
                return list(Di)
            return [v for v in preimage.pop(Dj.min, ()) if v in Di]

        return unsupported(), unsupported


class Monotonic:
    """ok(v, w) stays true when v shrinks and w grows (x <= y, x < y + c, ...);
    with flipped=True, when v grows and w shrinks (x >= y, ...): O(d) for the arc."""

    def __init__(self, ok, flipped=False):
        self.ok, self.flipped = ok, flipped

    def arc_cons(self, Di, Dj):
        def unsupported(_w=None):
            if not Dj:
                return list(Di)
            if self.flipped:
                v, best, step = Di.min, Dj.min, Di.next
            else:
                v, best, step = Di.max, Dj.max, Di.prev
            delta = []
            while v is not None and not self.ok(v, best):
                delta.append(v)
                v = step(v)
            return delta

        return unsupported(), unsupported


def ac5(domains, constraints):
    """domains: {var: iterable of orderable values}
    constraints: {(i, j): arc}, one entry per directed arc.
    Returns the arc-consistent domains; an empty domain means no solution."""
    D = {x: Domain(vals) for x, vals in domains.items()}
    arcs_into = defaultdict(list)
    for i, j in constraints:
        arcs_into[j].append(i)
    queue = deque()  # (i, j, w): w has left D[j] and arc (i, j) has not reacted yet
    local_arc_cons = {}

    def remove(i, delta):
        for v in delta:
            D[i].remove(v)
            queue.extend((k, i, v) for k in arcs_into[i])

    for (i, j), arc in constraints.items():
        delta, local_arc_cons[i, j] = arc.arc_cons(D[i], D[j])
        remove(i, delta)
    while queue:
        i, j, w = queue.popleft()
        remove(i, local_arc_cons[i, j](w))
    return {x: set(d) for x, d in D.items()}


# ---------------------------------------------------------------- tests


def check_domain(rng):
    values = [v for v in range(12) if rng.random() < 0.7]
    dom, model = Domain(values), set(values)
    for v in rng.sample(values, len(values)):
        dom.remove(v)
        model.remove(v)
        order = sorted(model)
        assert list(dom) == order and len(dom) == len(model)
        assert dom.min == (order[0] if order else None)
        assert dom.max == (order[-1] if order else None)
        assert all((u in dom) == (u in model) for u in range(12))
        for a, b in zip(order, order[1:]):
            assert dom.next(a) == b and dom.prev(b) == a
        if order:
            assert dom.prev(order[0]) is None and dom.next(order[-1]) is None


def random_arc(rng, values):
    """One arc of a random class, plus the plain predicate it stands for."""
    kind = rng.choice("GFAM")
    if kind == "G":
        tight = rng.random()
        R = {(v, w) for v in values for w in values if rng.random() > tight}
        ok = lambda v, w: (v, w) in R
        return General(ok), ok
    if kind in "FA":
        table = {v: rng.choice([None, *values]) for v in values}  # None: f(v) is in no domain
        if kind == "F":
            return Functional(table.get), lambda v, w: table[v] == w
        return AntiFunctional(table.get), lambda v, w: table[v] != w
    t = sorted(rng.randint(-1, len(values)) for _ in values)  # thresholds, non-decreasing in v
    if rng.random() < 0.5:
        ok = lambda v, w: w >= t[v]
        return Monotonic(ok), ok
    ok = lambda v, w: w <= t[v]
    return Monotonic(ok, flipped=True), ok


def random_directed(rng, max_vars, max_values):
    values = range(rng.randint(1, max_values))
    keep = rng.random()
    n = rng.randint(1, max_vars)
    domains = {x: [v for v in values if rng.random() < keep] for x in range(n)}
    arcs, preds = {}, {}
    density = rng.random()
    for i in range(n):
        for j in range(n):
            if i != j and rng.random() < density:
                arcs[i, j], preds[i, j] = random_arc(rng, values)
    return domains, arcs, preds


def arithmetic_pair(rng):
    """Both arcs of one constraint between x and y, plus its predicate rel(x, y)."""
    c = rng.randint(-2, 2)
    kind = rng.choice(["eq", "ne", "le", "lt", "table"])
    if kind == "eq":
        return Functional(lambda v: v - c), Functional(lambda w: w + c), lambda v, w: v == w + c
    if kind == "ne":
        return (AntiFunctional(lambda v: v - c), AntiFunctional(lambda w: w + c),
                lambda v, w: v != w + c)
    if kind == "le":
        rel = lambda v, w: v <= w + c
    elif kind == "lt":
        rel = lambda v, w: v < w + c
    else:
        tight = rng.random()
        R = {(v, w) for v in range(6) for w in range(6) if rng.random() > tight}
        rel = lambda v, w: (v, w) in R
        return General(rel), General(lambda w, v: rel(v, w)), rel
    return Monotonic(rel), Monotonic(lambda w, v: rel(v, w), flipped=True), rel


def random_symmetric(rng):
    n = rng.randint(1, 6)
    domains = {x: [v for v in range(6) if rng.random() < 0.8] for x in range(n)}
    arcs, preds = {}, {}
    density = rng.random()
    for i in range(n):
        for j in range(i + 1, n):
            if rng.random() < density:
                arcs[i, j], arcs[j, i], rel = arithmetic_pair(rng)
                preds[i, j] = rel
                preds[j, i] = lambda w, v, rel=rel: rel(v, w)
    return domains, arcs, preds


if __name__ == "__main__":
    rng = random.Random(5)

    for _ in range(2_000):
        check_domain(rng)
    print("domain:    2000 random removal sequences match a sorted-set model")

    pruned = wiped = 0
    for _ in range(100_000):
        domains, arcs, preds = random_directed(rng, 6, 6)
        expected = naive(domains, preds)
        assert ac5(domains, arcs) == expected
        pruned += expected != {x: set(v) for x, v in domains.items()}
        wiped += any(domains[x] and not expected[x] for x in domains)
    print(f"directed:  100000 mixed-class instances agree (AC-5 == fixpoint); "
          f"{pruned} pruned, {wiped} wiped out")

    for _ in range(3_000):
        domains, arcs, preds = random_directed(rng, 12, 15)
        assert ac5(domains, arcs) == naive(domains, preds)
    print("large:     3000 instances up to 12 variables x 15 values agree (AC-5 == fixpoint)")

    for _ in range(100_000):
        domains, arcs, preds = random_symmetric(rng)
        expected = naive(domains, preds)
        assert ac5(domains, arcs) == expected
        assert ac4(domains, preds) == expected
        assert ac3(domains, preds) == expected
    print("symmetric: 100000 arithmetic instances agree (AC-5 == AC-4 == AC-3 == fixpoint)")

    # Arc objects are stateless descriptions: one object may serve many arcs and many runs.
    ne = AntiFunctional(lambda v: v)
    alldiff = {(i, j): ne for i in range(5) for j in range(5) if i != j}
    stairs = {x: range(x + 1) for x in range(5)}  # D0={0}, D1={0,1}, ... forces x_k = k
    for _ in range(2):
        assert ac5(stairs, alldiff) == {x: {x} for x in range(5)}
    print("alldiff:   shared != arc object, D_k = 0..k -> x_k = {k}")

    lt, gt = (lambda a, b: a < b), (lambda a, b: a > b)
    chain = {(i, i + 1): Monotonic(lt) for i in range(4)}
    chain.update({(i + 1, i): Monotonic(gt, flipped=True) for i in range(4)})
    assert ac5({x: range(1, 6) for x in range(5)}, chain) == {x: {x + 1} for x in range(5)}
    print("chain:     x0<x1<x2<x3<x4 over 1..5 -> x_k = {k+1}")

    # Constraint checks on the inconsistent '<' cycle used for AC-3 vs AC-4.
    for n, d in ((10, 20), (10, 40), (10, 80), (10, 160)):
        preds, forward = {}, set()
        for i in range(n):
            j = (i + 1) % n
            preds[i, j], preds[j, i] = lt, gt
            forward.add((i, j))
        domains = {x: range(d) for x in range(n)}
        t3, t4, t5 = [0], [0], [0]
        r3 = ac3(domains, counted(preds, t3))
        r4 = ac4(domains, counted(preds, t4))
        arcs = {arc: Monotonic(ok, flipped=arc not in forward)
                for arc, ok in counted(preds, t5).items()}
        r5 = ac5(domains, arcs)
        assert r3 == r4 == r5 and not any(r5.values())
        e = len(preds)
        assert t5[0] <= 2 * e * d
        print(f"cycle n={n} d={d:>3}: AC-3 {t3[0]:>8}  AC-4 {t4[0]:>7}  AC-5 {t5[0]:>5} checks "
              f"(e*d = {e * d}, e*d^2 = {e * d * d})")
