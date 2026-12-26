// AC-9. Every (arc, value) has one watch, on a part of its row that still has a live position:
//   prefix  the run reaches the first live position; it dies when the low end moves past run.hi
//   suffix  the run reaches the last live position; it dies when the high end moves past run.lo
//   block   the run is interior; watch one aligned power-of-two block inside it
// A removal looks up the maximal dead interval around the position and wakes only the watches
// of prefixes, suffixes and blocks that died with it. Watches only ever move forward.
#pragma once
#include "network.hpp"

struct AC9 : Algorithm {
    using Algorithm::Algorithm;

    bool load(const Alive& initial) override {
        reset(initial);
        if (failed) return false;
        const int m = (int)net.arcs.size();
        span = 1;
        while (span < d) span *= 2;
        on_prefix.assign(n * d, -1);
        on_suffix.assign(n * d, -1);
        on_block.assign(n * 2 * span, -1);
        dead.assign(n * 2 * span, 1);
        link.assign(m * d, -1);
        run_of.assign(m * d, 0);
        next.assign(n * d, d);
        prev.assign(n * d, -1);
        first.assign(n, d);
        last.assign(n, -1);
        for (int x = 0; x < n; x++) {
            for (int p = 0, l = -1; p < d; p++) {
                prev[x * d + p] = l;
                if (!alive[x * d + p]) continue;
                if (l < 0) first[x] = p;
                l = last[x] = p;
            }
            for (int p = d - 1, r = d; p >= 0; p--) {
                next[x * d + p] = r;
                if (alive[x * d + p]) r = p;
            }
            uint8_t* tree = &dead[x * 2 * span];
            for (int p = 0; p < d; p++) tree[span + p] = !alive[x * d + p];
            for (int i = span - 1; i; i--) tree[i] = tree[2 * i] & tree[2 * i + 1];
        }
        swept_lo = first;
        swept_hi = last;
        for (int e = 0; e < m; e++)
            for (int p = 0; p < d; p++)
                if (alive[net.arcs[e].from * d + p] && !seek(e, p, 0, 0)) {
                    drop(net.arcs[e].from, p);
                    if (failed) return false;
                }
        return propagate();
    }

    bool remove(int x, int lo, int hi) override {
        for (int p = lo; p <= hi; p++)
            if (alive[x * d + p]) drop(x, p);
        return propagate();
    }

private:
    struct Event { int x, p, lo, hi; };             // p left x; lo..hi is the dead interval around it

    int span = 1;                                   // smallest power of two >= d
    std::vector<int> on_prefix, on_suffix, on_block;  // heads of watch lists, chained through link
    std::vector<int> link, next, prev, first, last, swept_lo, swept_hi;
    std::vector<uint8_t> dead, run_of;              // dead: one flag per block, heap order
    std::vector<Event> queue;
    size_t head = 0;

    // Block of size 2^k that contains p.
    int block(int x, int p, int k) const { return x * 2 * span + (span >> k) + (p >> k); }

    void watch(std::vector<int>& lists, int key, int w) { link[w] = lists[key]; lists[key] = w; }

    void drop(int x, int p) {
        const int a = prev[x * d + p], b = next[x * d + p];
        alive[x * d + p] = 0;
        if (!--size[x]) failed = true;
        if (a < 0) first[x] = b; else next[x * d + a] = b;
        if (b == d) last[x] = a; else prev[x * d + b] = a;
        queue.push_back({x, p, a + 1, b - 1});
    }

    // Leave a watch on something live in the row of (e, p), from run k and position c on.
    bool seek(int e, int p, int k, int c) {
        const Arc& arc = net.arcs[e];
        const int y = arc.to, w = e * d + p, begin = arc.offset[p], end = arc.offset[p + 1];
        for (k += begin; k < end; k++, c = 0) {
            const auto [lo, hi] = arc.runs[k];
            run_of[w] = k - begin;
            if (lo <= first[y]) {
                if (first[y] <= hi) return watch(on_prefix, y * d + hi, w), true;
            } else if (hi >= last[y]) {
                if (last[y] >= lo) return watch(on_suffix, y * d + lo, w), true;
            } else {
                for (c = std::max(c, lo); c <= hi;) {   // largest aligned block at c inside the run
                    const int j = std::min(__builtin_ctz(c), 31 - __builtin_clz(hi - c + 1));
                    const int id = block(y, c, j);
                    if (!dead[id]) return watch(on_block, id, w), true;
                    c += 1 << j;
                }
            }
        }
        return false;
    }

    void wake(std::vector<int>& lists, int key, int skip_run, int c) {
        int w = lists[key];
        lists[key] = -1;
        while (w >= 0) {
            const int following = link[w], e = w / d, p = w % d, x = net.arcs[e].from;
            if (alive[x * d + p] && !seek(e, p, run_of[w] + skip_run, c)) drop(x, p);
            w = following;
        }
    }

    bool propagate() {
        while (head < queue.size() && !failed) {
            const Event v = queue[head++];
            if (v.lo == 0)
                while (swept_lo[v.x] <= v.hi) wake(on_prefix, v.x * d + swept_lo[v.x]++, 1, 0);
            if (v.hi == d - 1)
                while (swept_hi[v.x] >= v.lo) wake(on_suffix, v.x * d + swept_hi[v.x]--, 1, 0);
            for (int k = 0; (1 << k) <= span; k++) {
                const int b = v.p >> k << k, e = b + (1 << k) - 1;
                if (b < v.lo || e > v.hi) break;
                const int id = block(v.x, v.p, k);
                dead[id] = 1;
                wake(on_block, id, 0, e + 1);
            }
        }
        if (head == queue.size()) { queue.clear(); head = 0; }
        return !failed;
    }
};
