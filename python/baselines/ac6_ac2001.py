"""AC-2001/3.1 and AC-6 for black-box constraints ok(v, w). tally[0] counts the checks."""
from collections import defaultdict, deque


def ac2001(domains, constraints, tally):
    """AC-2001 / AC-3.1: AC-3 that resumes each support search after the last support found."""
    vals = {x: sorted(set(v)) for x, v in domains.items()}
    alive = {x: [True] * len(v) for x, v in vals.items()}
    into = defaultdict(list)
    for i, j in constraints:
        into[j].append(i)
    last = {}                                  # (i, j, p) -> position of the last support
    queue, queued = deque(constraints), set(constraints)
    while queue:
        i, j = arc = queue.popleft()
        queued.discard(arc)
        ok, vi, vj, aj = constraints[arc], vals[i], vals[j], alive[j]
        changed = False
        for p in range(len(vi)):
            if not alive[i][p]:
                continue
            q = last.get((i, j, p), -1)
            if q >= 0 and aj[q]:
                continue
            q += 1
            while q < len(vj):
                if aj[q]:
                    tally[0] += 1
                    if ok(vi[p], vj[q]):
                        break
                q += 1
            if q < len(vj):
                last[i, j, p] = q
            else:
                alive[i][p] = False
                changed = True
        if changed:
            for k in into[i]:
                if (k, i) not in queued:
                    queued.add((k, i))
                    queue.append((k, i))
    return {x: {v for v, a in zip(vals[x], alive[x]) if a} for x in vals}


def ac6(domains, constraints, tally):
    """AC-6: one support per (arc, value); a removed value hands its dependants on."""
    vals = {x: sorted(set(v)) for x, v in domains.items()}
    alive = {x: [True] * len(v) for x, v in vals.items()}
    supported = defaultdict(list)              # (j, q) -> [(i, p)] whose support on (i, j) is q
    queue = deque()

    def find(i, j, p, q):
        ok, v, vj, aj = constraints[i, j], vals[i][p], vals[j], alive[j]
        while q < len(vj):
            if aj[q]:
                tally[0] += 1
                if ok(v, vj[q]):
                    supported[j, q].append((i, p))
                    return True
            q += 1
        return False

    for i, j in constraints:
        for p in range(len(vals[i])):
            if alive[i][p] and not find(i, j, p, 0):
                alive[i][p] = False
                queue.append((i, p))
    while queue:
        j, q = queue.popleft()
        for i, p in supported.pop((j, q), ()):
            if alive[i][p] and not find(i, j, p, q + 1):
                alive[i][p] = False
                queue.append((i, p))
    return {x: {v for v, a in zip(vals[x], alive[x]) if a} for x in vals}
