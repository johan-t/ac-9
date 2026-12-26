"""Refinement check: every action of the Python AC-9 is a legal step of the Lean transition system.

ac9_checked is ac9 from ac9.py, line for line, with a shadow copy of the Lean state
(live, flag, sweptLo, sweptHi, ev, watch) that is updated only through the Lean rules
(Move, DropStep, EventStep) after asserting each rule's guard. At the end the shadow state
must be quiescent and equal to the Python state.

It also checks what the Lean cost theorems assume and conclude: every block watch follows the
policy `Frugal` (the run touches neither end of the domain, the block is the largest aligned one
that fits), and the number of model steps is at most `codeBound`, which is at most `lengthBound`."""
from collections import deque
import random

from ac9 import Rows, _Var
from baselines.ac3_ac4 import naive
from test_ac9 import mixed_pair, random_directed, random_domains


def aligned(b, e):
    size = e - b + 1
    return size > 0 and size & (size - 1) == 0 and b % size == 0


def ac9_checked(domains, constraints, tally):
    var = {x: _Var(vals) for x, vals in domains.items()}
    rows = {}
    queue = deque()

    # ---- shadow Lean state
    live = {x: set(range(X.m)) for x, X in var.items()}
    flag = {x: set() for x in var}                       # blocks (b, e)
    swept_lo = {x: 0 for x in var}
    swept_hi = {x: X.m for x, X in var.items()}          # one past Python's swept_hi
    ev = set()                                           # (x, p, L, R)
    watch = {}                                           # (i, j, p) -> Watch, default idle 0 0
    steps = [0]                                          # model steps taken (Lean: n in CodeRun n s)

    def current(i, j, p):
        return watch.get((i, j, p), ("idle", 0, 0))

    def move(i, j, p, new):
        """Lean `Move`: assert the guard of the rule that leads from the current watch to new."""
        old, runs, m = current(i, j, p), rows[i, j][p], var[j].m
        tally[new[0] if old[0] == "idle" else "fire"] += 1
        steps[0] += 1
        if old[0] == "idle":
            _, r, c = old
            assert r < len(runs)
            lo, hi = runs[r]
            assert 0 <= lo and hi < m                               # Net.hi_lt
            if new[0] == "pre":                                     # regPre
                assert new == ("pre", r, hi)
                assert all(q not in live[j] for q in range(lo))
            elif new[0] == "suf":                                   # regSuf
                assert new == ("suf", r, lo)
                assert all(q not in live[j] for q in range(hi + 1, m))
            elif new[0] == "blk":                                   # regBlk
                _, r2, b, e = new
                assert r2 == r and b == max(c, lo) and b <= e <= hi and aligned(b, e)
                # Lean `Frugal`: not a boundary run, and the greedy (largest fitting) block
                size = e + 1 - b
                assert lo != 0 and hi + 1 != m
                assert b % size == 0 and not (b % (2 * size) == 0 and b + 2 * size <= hi + 1)
            else:                                                   # skip
                assert new == ("idle", r + 1, 0)
                assert all(q not in live[j] for q in range(max(lo, c), hi + 1))
        elif old[0] == "pre":                                       # firePre
            assert new == ("idle", old[1] + 1, 0) and old[2] < swept_lo[j]
        elif old[0] == "suf":                                       # fireSuf
            assert new == ("idle", old[1] + 1, 0) and swept_hi[j] <= old[2]
        else:                                                       # fireBlk
            assert new == ("idle", old[1], old[3] + 1) and (old[2], old[3]) in flag[j]
        watch[i, j, p] = new

    def seek(i, j, p, r, c):
        J, runs = var[j], rows[i, j][p]
        assert current(i, j, p) == ("idle", r, c)
        while r < len(runs):
            lo, hi = runs[r]
            if lo <= J.first:
                if J.first <= hi:
                    move(i, j, p, ("pre", r, hi))
                    J.on_prefix[hi].append((i, p, r))
                    return True
            elif hi >= J.last:
                if J.last >= lo:
                    move(i, j, p, ("suf", r, lo))
                    J.on_suffix[lo].append((i, p, r))
                    return True
            else:
                c = max(c, lo)
                while c <= hi:
                    k = min((c & -c).bit_length(), (hi - c + 1).bit_length()) - 1
                    move(i, j, p, ("blk", r, c, c + (1 << k) - 1))
                    if (k, c >> k) not in J.dead:
                        J.on_block[k, c >> k].append((i, p, r))
                        return True
                    move(i, j, p, ("idle", r, c + (1 << k)))
                    c += 1 << k
            move(i, j, p, ("idle", r + 1, 0))
            r, c = r + 1, 0
        return False

    def drop(i, p):
        L, R = var[i].unlink(p)
        # Lean `DropStep`: every arc on which p was sought and failed has an exhausted idle watch
        assert p in live[i]
        live[i].discard(p)
        assert L <= p <= R < var[i].m
        assert all(q not in live[i] for q in range(L, R + 1))
        assert L == 0 or L - 1 in live[i]
        assert R + 1 == var[i].m or R + 1 in live[i]
        ev.add((i, p, L, R))
        queue.append((i, p, L, R))
        tally["drop"] += 1
        steps[0] += 1

    def resume(j, watches, next_run, c, kind):
        for i, p, r in watches:
            if var[i].alive[p]:
                old = current(i, j, p)
                assert old[0] == kind and old[1] == r
                move(i, j, p, ("idle", r + next_run, c))      # the fire rule
                if not seek(i, j, p, r + next_run, c):
                    old = current(i, j, p)
                    assert old[0] == "idle" and old[1] >= len(rows[i, j][p])
                    drop(i, p)

    for (i, j), arc in constraints.items():
        I, J = var[i], var[j]
        rows[i, j] = {}
        p = I.first
        while p < I.m:
            following = I.next[p]
            rows[i, j][p] = J.runs(arc, I.values[p])
            if not seek(i, j, p, 0, 0):
                old = current(i, j, p)
                assert old[0] == "idle" and old[1] >= len(rows[i, j][p])
                drop(i, p)
            p = following

    while queue:
        j, p, L, R = queue.popleft()
        J = var[j]
        # Lean `EventStep`, taken in one go before the Python handler runs
        assert (j, p, L, R) in ev
        ev.discard((j, p, L, R))
        if L == 0:
            swept_lo[j] = max(swept_lo[j], R + 1)
        if R + 1 == J.m:
            swept_hi[j] = min(swept_hi[j], L)
        for k in range(J.m.bit_length() + 1):               # all levels, no early stop
            b = p >> k << k
            if L <= b and b + (1 << k) - 1 <= R:
                flag[j].add((b, b + (1 << k) - 1))
        tally["event"] += 1
        steps[0] += 1

        if L == 0:
            while J.swept_lo <= R:
                resume(j, J.on_prefix.pop(J.swept_lo, ()), 1, 0, "pre")
                J.swept_lo += 1
        if R == J.m - 1:
            while J.swept_hi >= L:
                resume(j, J.on_suffix.pop(J.swept_hi, ()), 1, 0, "suf")
                J.swept_hi -= 1
        k = 0
        while (p >> k << k) >= L and (p >> k << k) + (1 << k) - 1 <= R:
            J.dead.add((k, p >> k))
            resume(j, J.on_block.pop((k, p >> k), ()), 0, (p >> k << k) + (1 << k), "blk")
            k += 1
        # after the handler the Python state and the Lean state agree again
        assert J.swept_lo == swept_lo[j] and J.swept_hi + 1 == swept_hi[j]
        assert {(i << k, (i << k) + (1 << k) - 1) for k, i in J.dead} == flag[j]   # walk_exact

    # ---- the final state is the Lean `Quiescent`, and the two states agree
    assert not ev
    for x, X in var.items():
        assert live[x] == {p for p in range(X.m) if X.alive[p]}
    for (i, j) in constraints:
        for p in live[i]:
            w = current(i, j, p)
            assert w[0] != "idle"
            if w[0] == "pre":
                assert swept_lo[j] <= w[2]
            elif w[0] == "suf":
                assert w[2] < swept_hi[j]
            else:
                assert (w[2], w[3]) not in flag[j]
    # ---- the Lean step bounds: steps <= codeBound <= lengthBound
    code_bound = length_bound = 0
    for (i, j) in constraints:
        m = var[j].m
        for p in range(var[i].m):
            code_bound += 2
            length_bound += 2
            for lo, hi in rows[i, j].get(p, ()):
                length = hi + 1 - lo
                assert 0 <= lo <= hi < m
                allowance = 0 if lo == 0 or hi + 1 == m else min(length, 2 * length.bit_length())
                code_bound += 2 * allowance + 2
                length_bound += 2 * length + 2
    assert steps[0] <= code_bound <= length_bound, (steps[0], code_bound, length_bound)
    tally["steps"] += steps[0]
    tally["codeBound"] += code_bound
    tally["lengthBound"] += length_bound
    if steps[0] == code_bound and any(len(runs) for arc in rows.values() for runs in arc.values()):
        tally["tight"] += 1
    return {x: {X.values[p] for p in live[x]} for x, X in var.items()}


if __name__ == "__main__":
    rng = random.Random(99)
    tally = dict.fromkeys(["pre", "suf", "blk", "idle", "fire", "drop", "event",
                           "steps", "codeBound", "lengthBound", "tight"], 0)
    count = 0

    for _ in range(40_000):
        domains, arcs, preds = random_directed(rng, 6)
        assert ac9_checked(domains, arcs, tally) == naive(domains, preds)
        count += 1

    for _ in range(20_000):
        domains = random_domains(rng, 6)
        arcs, preds = {}, {}
        density = rng.random()
        for i in domains:
            for j in domains:
                if i < j and rng.random() < density:
                    arcs[i, j], arcs[j, i], _, _, rel = mixed_pair(rng)
                    preds[i, j] = rel
                    preds[j, i] = lambda w, v, rel=rel: rel(v, w)
        assert ac9_checked(domains, arcs, tally) == naive(domains, preds)
        count += 1

    for _ in range(3_000):          # bigger domains, interior windows: long block walks
        n, d = rng.randint(2, 8), rng.randint(1, 60)
        domains = {x: [3 * v for v in range(d) if rng.random() < 0.9] for x in range(n)}
        arcs, preds = {}, {}
        for i in range(n):
            for j in range(n):
                if i != j and rng.random() < 0.35:
                    width, shift, gap = rng.randint(0, 25), rng.randint(-40, 40), rng.randint(0, 60)
                    table = {3 * v: [(3 * v + shift, 3 * v + shift + width),
                                     (3 * v + shift + gap, 3 * v + shift + gap + width)]
                             for v in range(d)}
                    arcs[i, j] = Rows(table.__getitem__)
                    preds[i, j] = lambda v, w, t=table: any(a <= w <= b for a, b in t[v])
        assert ac9_checked(domains, arcs, tally) == naive(domains, preds)
        count += 1

    kinds = ["pre", "suf", "blk", "idle", "fire", "drop", "event"]
    assert sum(tally[k] for k in kinds) == tally["steps"]
    print(f"refinement: {count} runs, every Python action a legal Lean step, final state quiescent")
    print("            " + ", ".join(f"{k} {tally[k]}" for k in kinds))
    print(f"cost:       every block watch follows the policy; steps {tally['steps']} <= codeBound "
          f"{tally['codeBound']} <= lengthBound {tally['lengthBound']} on every run "
          f"(bound attained on {tally['tight']} runs that have rows)")
