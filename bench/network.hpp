// The problem: variables with positions 0..d-1, and directed arcs whose rows list, for every
// position p of `from`, the ranges of positions of `to` that support it.
#pragma once
#include <algorithm>
#include <cstdint>
#include <random>
#include <vector>

struct Range { int lo, hi; };                       // closed
using Row = std::vector<Range>;                     // sorted, disjoint
using Alive = std::vector<uint8_t>;                 // alive[x * d + p]

struct Arc {
    int from, to;
    std::vector<int> offset;                        // row p is runs[offset[p] .. offset[p + 1])
    std::vector<Range> runs;
    std::vector<Range> shifts;                      // set if the rule is "to - from in one of these"
};

struct Network {
    int n = 0, d = 0;
    std::vector<Arc> arcs;
    std::vector<std::vector<int>> into;             // arcs that end in x

    Network(int n, int d) : n(n), d(d), into(n) {}

    void add_arc(int from, int to, const std::vector<Row>& rows, std::vector<Range> shifts = {}) {
        Arc a{from, to, {0}, {}, std::move(shifts)};
        for (const Row& row : rows) {
            a.runs.insert(a.runs.end(), row.begin(), row.end());
            a.offset.push_back((int)a.runs.size());
        }
        into[to].push_back((int)arcs.size());
        arcs.push_back(std::move(a));
    }

    // A constraint between x and y: the row of y is the exact transpose of the row of x.
    void add_rule(int x, int y, const std::vector<Row>& rows) {
        std::vector<Row> back(d);
        for (int p = 0; p < d; p++)
            for (Range r : rows[p])
                for (int q = r.lo; q <= r.hi; q++) {
                    if (!back[q].empty() && back[q].back().hi >= p - 1) back[q].back().hi = p;
                    else back[q].push_back({p, p});
                }
        add_arc(x, y, rows);
        add_arc(y, x, back);
    }

    // y - x has to lie in one of the given shifts.
    void add_shift_rule(int x, int y, std::vector<Range> shifts) {
        for (int side = 0; side < 2; side++) {
            std::vector<Row> rows(d);
            for (int p = 0; p < d; p++)
                for (Range s : shifts) {
                    int lo = std::max(0, p + s.lo), hi = std::min(d - 1, p + s.hi);
                    if (lo <= hi) rows[p].push_back({lo, hi});
                }
            add_arc(x, y, rows, shifts);
            std::swap(x, y);
            for (Range& s : shifts) s = {-s.hi, -s.lo};
            std::reverse(shifts.begin(), shifts.end());
        }
    }
};

inline Row normalized(Row row) {
    std::sort(row.begin(), row.end(), [](Range a, Range b) { return a.lo < b.lo; });
    Row out;
    for (Range r : row) {
        if (r.lo > r.hi) continue;
        if (!out.empty() && r.lo <= out.back().hi + 1) out.back().hi = std::max(out.back().hi, r.hi);
        else out.push_back(r);
    }
    return out;
}

using Rng = std::mt19937;
inline int uniform(Rng& g, int a, int b) { return a + (int)(g() % (unsigned)(b - a + 1)); }

// Every algorithm: load() makes the initial domains arc consistent, remove() takes positions
// lo..hi of x away and restores arc consistency. Both return false once a domain is empty.
struct Algorithm {
    const Network& net;
    int n, d;
    bool failed = false;
    Alive alive;
    std::vector<int> size;

    explicit Algorithm(const Network& net) : net(net), n(net.n), d(net.d) {}
    virtual ~Algorithm() = default;
    virtual bool load(const Alive& initial) = 0;
    virtual bool remove(int x, int lo, int hi) = 0;
    virtual Alive domains() const { return alive; }

protected:
    void reset(const Alive& initial) {
        alive = initial;
        size.assign(n, 0);
        for (int x = 0; x < n; x++) {
            for (int p = 0; p < d; p++) size[x] += alive[x * d + p];
            if (!size[x]) failed = true;
        }
    }
};
