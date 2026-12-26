"""AC-9: arc consistency for constraints given as ranges. Tests: test_ac9.py."""
from bisect import bisect_left, bisect_right
from collections import defaultdict, deque
from math import inf


class Rows:
    """An arc given row by row: intervals(v) lists the closed value intervals (a, b)
    that support v. Use -inf / inf for open ends."""

    def __init__(self, intervals):
        self.intervals = intervals


class _Var:
    """One variable: its values by position, the live positions, and who is watching them."""

    def __init__(self, vals):
        self.values = sorted(set(vals))
        m = self.m = len(self.values)
        self.index = {w: q for q, w in enumerate(self.values)}
        self.alive = [True] * m
        self.next = list(range(1, m + 1))    # next live position, m when there is none
        self.prev = list(range(-1, m - 1))   # previous live position, -1 when there is none
        self.first, self.last = 0, m - 1     # m and -1 once the domain is empty
        self.dead = set()                    # aligned blocks (k, index) with no live position left
        self.on_block = defaultdict(list)    # block -> watches
        self.on_prefix = defaultdict(list)   # hi -> watches of runs that live while first <= hi
        self.on_suffix = defaultdict(list)   # lo -> watches of runs that live while last >= lo
        self.swept_lo, self.swept_hi = 0, m - 1

    def unlink(self, p):
        """Remove position p and return the maximal dead interval (L, R) around it."""
        a, b = self.prev[p], self.next[p]
        self.alive[p] = False
        if a < 0:
            self.first = b
        else:
            self.next[a] = b
        if b == self.m:
            self.last = a
        else:
            self.prev[b] = a
        return a + 1, b - 1

    def runs(self, arc, v):
        """Runs of positions of this variable that support value v at the arc's other end."""
        out = []
        if isinstance(arc, Rows):
            for a, b in arc.intervals(v):
                if a == b:
                    lo = hi = self.index.get(a, -1)
                else:
                    lo = (0 if a == -inf else self.index[a] if a in self.index
                          else bisect_left(self.values, a))
                    hi = (self.m - 1 if b == inf else self.index[b] if b in self.index
                          else bisect_right(self.values, b) - 1)
                if 0 <= lo <= hi:
                    out.append((lo, hi))
        else:  # plain predicate ok(v, w): one scan, len(values) checks
            lo = None
            for q, w in enumerate(self.values):
                if arc(v, w):
                    if lo is None:
                        lo = q
                elif lo is not None:
                    out.append((lo, q - 1))
                    lo = None
            if lo is not None:
                out.append((lo, self.m - 1))
        return out


def ac9(domains, constraints, steps=None):
    """domains: {var: iterable of orderable values}
    constraints: {(i, j): arc}, one entry per directed arc; an arc is a predicate ok(v, w)
    or a Rows object. steps, if given, is a one-element list that receives the step count.
    Returns the arc-consistent domains; an empty domain means no solution."""
    var = {x: _Var(vals) for x, vals in domains.items()}
    rows = {}        # (i, j) -> {position of a value of i: runs of positions of j supporting it}
    queue = deque()  # (j, p, L, R): p has left D[j]; L..R was the dead interval around it
    work = steps if steps is not None else [0]

    def seek(i, j, p, r, c):
        """Find a live part in the runs of value p on arc (i, j), from run r at position c on.
        Leave one watch there and return True, or return False: p has no support left."""
        J, runs = var[j], rows[i, j][p]
        while r < len(runs):
            work[0] += 1
            lo, hi = runs[r]
            if lo <= J.first:        # run reaches the low end of D[j]: alive iff first <= hi
                if J.first <= hi:
                    J.on_prefix[hi].append((i, p, r))
                    return True
            elif hi >= J.last:       # run reaches the high end of D[j]: alive iff last >= lo
                if J.last >= lo:
                    J.on_suffix[lo].append((i, p, r))
                    return True
            else:                    # interior run: walk its aligned power-of-two blocks
                c = max(c, lo)
                while c <= hi:
                    work[0] += 1
                    k = min((c & -c).bit_length(), (hi - c + 1).bit_length()) - 1
                    if (k, c >> k) not in J.dead:
                        J.on_block[k, c >> k].append((i, p, r))
                        return True
                    c += 1 << k
            r, c = r + 1, 0
        return False

    def drop(i, p):
        queue.append((i, p, *var[i].unlink(p)))

    def resume(j, watches, next_run, c):
        for i, p, r in watches:
            if var[i].alive[p] and not seek(i, j, p, r + next_run, c):
                drop(i, p)

    for (i, j), arc in constraints.items():
        I, J = var[i], var[j]
        rows[i, j] = {}
        p = I.first
        while p < I.m:
            following = I.next[p]
            rows[i, j][p] = J.runs(arc, I.values[p])
            if not seek(i, j, p, 0, 0):
                drop(i, p)
            p = following

    while queue:
        j, p, L, R = queue.popleft()
        J = var[j]
        if L == 0:                   # the low end moved up: runs ending at or below R are dead
            while J.swept_lo <= R:
                resume(j, J.on_prefix.pop(J.swept_lo, ()), 1, 0)
                J.swept_lo += 1
        if R == J.m - 1:             # the high end moved down: runs starting at or above L are dead
            while J.swept_hi >= L:
                resume(j, J.on_suffix.pop(J.swept_hi, ()), 1, 0)
                J.swept_hi -= 1
        k = 0                        # every aligned block around p that lies inside L..R just died
        while (p >> k << k) >= L and (p >> k << k) + (1 << k) - 1 <= R:
            J.dead.add((k, p >> k))
            resume(j, J.on_block.pop((k, p >> k), ()), 0, (p >> k << k) + (1 << k))
            k += 1
    return {x: {X.values[p] for p in range(X.m) if X.alive[p]} for x, X in var.items()}
