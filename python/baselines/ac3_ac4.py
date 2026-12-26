"""AC-4 (Mohr & Henderson, 1986) checked against AC-3 and a naive fixpoint."""
from collections import defaultdict, deque
import random


def ac4(domains, constraints):
    """domains: {var: iterable of values}
    constraints: {(i, j): pred(a, b)}, one entry per directed arc.
    Returns the arc-consistent domains; an empty domain means no solution."""
    D = {x: set(vals) for x, vals in domains.items()}
    counter = {}                      # (i, j, a) -> number of supports of (i, a) in D[j]
    supported_by = defaultdict(list)  # (j, b)    -> every (i, a) that b supports
    queue = deque()                   # removed values not yet propagated

    # Phase 1: count supports once, remember who supports whom.
    for (i, j), ok in constraints.items():
        for a in list(D[i]):
            total = 0
            for b in D[j]:
                if ok(a, b):
                    total += 1
                    supported_by[j, b].append((i, a))
            if total == 0:
                D[i].remove(a)
                queue.append((i, a))
            else:
                counter[i, j, a] = total

    # Phase 2: each removed value costs its dependants exactly one support.
    while queue:
        j, b = queue.popleft()
        for i, a in supported_by[j, b]:
            counter[i, j, a] -= 1
            if counter[i, j, a] == 0 and a in D[i]:
                D[i].remove(a)
                queue.append((i, a))
    return D


def ac3(domains, constraints):
    D = {x: set(vals) for x, vals in domains.items()}
    queue = deque(constraints)
    while queue:
        i, j = queue.popleft()
        ok = constraints[i, j]
        dead = {a for a in D[i] if not any(ok(a, b) for b in D[j])}
        if dead:
            D[i] -= dead
            queue.extend((k, l) for (k, l) in constraints if l == i and k != j)
    return D


def naive(domains, constraints):
    D = {x: set(vals) for x, vals in domains.items()}
    changed = True
    while changed:
        changed = False
        for (i, j), ok in constraints.items():
            for a in list(D[i]):
                if not any(ok(a, b) for b in D[j]):
                    D[i].remove(a)
                    changed = True
    return D


def random_csp(rng, symmetric):
    n = rng.randint(1, 6)
    domains = {x: list(range(rng.randint(0, 5))) for x in range(n)}
    constraints = {}
    density, tightness = rng.random(), rng.random()

    def relation(i, j):
        return {(a, b) for a in domains[i] for b in domains[j] if rng.random() > tightness}

    for i in range(n):
        for j in range(i + 1, n):
            if symmetric:
                if rng.random() < density:
                    R = relation(i, j)
                    constraints[i, j] = lambda a, b, R=R: (a, b) in R
                    constraints[j, i] = lambda a, b, R=R: (b, a) in R
            else:  # independent directed arcs: AC-4 and the fixpoint need no symmetry
                for x, y in ((i, j), (j, i)):
                    if rng.random() < density:
                        R = relation(x, y)
                        constraints[x, y] = lambda a, b, R=R: (a, b) in R
    return domains, constraints


def counted(constraints, tally):
    def wrap(ok):
        def checked(a, b):
            tally[0] += 1
            return ok(a, b)
        return checked
    return {arc: wrap(ok) for arc, ok in constraints.items()}


if __name__ == "__main__":
    rng = random.Random(4)
    pruned = wiped = 0
    for _ in range(100_000):
        domains, constraints = random_csp(rng, symmetric=True)
        expected = naive(domains, constraints)
        assert ac3(domains, constraints) == expected
        assert ac4(domains, constraints) == expected
        pruned += expected != {x: set(v) for x, v in domains.items()}
        wiped += any(domains[x] and not expected[x] for x in domains)
    print(f"symmetric: 100000 instances agree (AC-4 == AC-3 == fixpoint); "
          f"{pruned} pruned, {wiped} wiped out")

    for _ in range(100_000):
        domains, constraints = random_csp(rng, symmetric=False)
        assert ac4(domains, constraints) == naive(domains, constraints)
    print("directed:  100000 instances agree (AC-4 == fixpoint)")

    # Known result: x0 < x1 < ... < x4 over 1..5 forces x_k = k + 1.
    chain = {(i, i + 1): (lambda a, b: a < b) for i in range(4)}
    chain.update({(i + 1, i): (lambda a, b: a > b) for i in range(4)})
    assert ac4({x: range(1, 6) for x in range(5)}, chain) == {x: {x + 1} for x in range(5)}
    print("chain:     x0<x1<x2<x3<x4 over 1..5 -> x_k = {k+1}")

    # Constraint checks on an inconsistent '<' cycle, where AC-3 re-revises arcs over and over.
    for n, d in ((10, 20), (10, 40), (10, 80)):
        cycle = {}
        for i in range(n):
            j = (i + 1) % n
            cycle[i, j] = lambda a, b: a < b
            cycle[j, i] = lambda a, b: a > b
        domains = {x: range(d) for x in range(n)}
        t3, t4 = [0], [0]
        r3 = ac3(domains, counted(cycle, t3))
        r4 = ac4(domains, counted(cycle, t4))
        assert r3 == r4 and not any(r4.values())
        print(f"cycle n={n} d={d}: AC-3 {t3[0]:>9} checks, AC-4 {t4[0]:>7} checks "
              f"(e*d^2 = {2 * n * d * d})")
