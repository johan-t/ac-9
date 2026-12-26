// The competition. All of these read the ranges too; none of them tests single pairs.
#pragma once
#include "network.hpp"

// AC-3 with a queue of variables. Prefix counts of the live positions of y answer
// "is anything live in lo..hi?" in O(1), so revising an arc costs O(d + runs).
struct AC3 : Algorithm {
    using Algorithm::Algorithm;

    bool load(const Alive& initial) override {
        reset(initial);
        if (failed) return false;
        queued.assign(n, 0);
        count.assign(d + 1, 0);
        for (int x = 0; x < n; x++) push(x);
        return propagate();
    }

    bool remove(int x, int lo, int hi) override {
        bool changed = false;
        for (int p = lo; p <= hi; p++)
            if (alive[x * d + p]) { alive[x * d + p] = 0; size[x]--; changed = true; }
        if (!size[x]) return !(failed = true);
        if (changed) push(x);
        return propagate();
    }

private:
    std::vector<int> queue, queued, count;

    void push(int x) { if (!queued[x]) { queued[x] = 1; queue.push_back(x); } }

    bool supported(const Arc& arc, int p) const {
        for (int k = arc.offset[p]; k < arc.offset[p + 1]; k++)
            if (count[arc.runs[k].hi + 1] > count[arc.runs[k].lo]) return true;
        return false;
    }

    bool propagate() {
        for (size_t head = 0; head < queue.size(); head++) {
            const int y = queue[head];
            queued[y] = 0;
            for (int p = 0; p < d; p++) count[p + 1] = count[p] + alive[y * d + p];
            for (int e : net.into[y]) {
                const Arc& arc = net.arcs[e];
                bool changed = false;
                for (int p = 0; p < d; p++)
                    if (alive[arc.from * d + p] && !supported(arc, p)) {
                        alive[arc.from * d + p] = 0;
                        changed = true;
                        if (!--size[arc.from]) return !(failed = true);
                    }
                if (changed) push(arc.from);
            }
        }
        queue.clear();
        return true;
    }
};

// AC-6: every (arc, value) remembers one live partner and looks for a new one when it goes.
// Dead positions are skipped with path-compressed jumps. The policies differ only in which
// live partner of a run they take.
enum class Pick { First, Last, Random };

template <Pick pick>
struct AC6 : Algorithm {
    using Algorithm::Algorithm;

    bool load(const Alive& initial) override {
        reset(initial);
        if (failed) return false;
        const int m = (int)net.arcs.size();
        jump.resize(n * (d + 2));                   // slots 0 and d + 1 are sentinels
        for (int x = 0; x < n; x++)
            for (int i = 0; i < d + 2; i++) {
                const bool gone = i > 0 && i <= d && !alive[x * d + i - 1];
                jump[x * (d + 2) + i] = gone ? i + step : i;
            }
        partners.assign(n * d, -1);
        link.assign(m * d, -1);
        run_of.assign(m * d, 0);
        for (int e = 0; e < m; e++)
            for (int p = 0; p < d; p++)
                if (alive[net.arcs[e].from * d + p] && !seek(e, p, 0)) {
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
    static constexpr int step = pick == Pick::Last ? -1 : 1;
    std::vector<int> jump, partners, link, queue;
    std::vector<uint8_t> run_of;                    // runs already used up; they never come back
    size_t head = 0;
    uint32_t seed = 2463534242u;

    uint32_t random() { seed ^= seed << 13; seed ^= seed >> 17; return seed ^= seed << 5; }

    // Nearest live position from p on, in the direction of `step`.
    int live(int y, int p) {
        int* to = &jump[y * (d + 2)];
        int root = ++p;
        while (to[root] != root) root = to[root];
        while (to[p] != root) { const int t = to[p]; to[p] = root; p = t; }
        return root - 1;
    }

    int partner(int y, Range r) {
        if (pick == Pick::First) return live(y, r.lo);
        if (pick == Pick::Last) return live(y, r.hi);
        const int start = r.lo + (int)(((uint64_t)random() * (r.hi - r.lo + 1)) >> 32), q = live(y, start);
        return q <= r.hi ? q : live(y, r.lo);
    }

    bool seek(int e, int p, int used) {
        const Arc& arc = net.arcs[e];
        const int w = e * d + p, begin = arc.offset[p], runs = arc.offset[p + 1] - begin;
        for (; used < runs; used++) {
            const Range r = arc.runs[pick == Pick::Last ? begin + runs - 1 - used : begin + used];
            const int q = partner(arc.to, r);
            if (q < r.lo || q > r.hi) continue;
            run_of[w] = used;
            link[w] = partners[arc.to * d + q];
            partners[arc.to * d + q] = w;
            return true;
        }
        return false;
    }

    void drop(int x, int p) {
        alive[x * d + p] = 0;
        jump[x * (d + 2) + p + 1] = p + 1 + step;
        if (!--size[x]) failed = true;
        queue.push_back(x * d + p);
    }

    bool propagate() {
        while (head < queue.size() && !failed) {
            int w = partners[queue[head]];
            partners[queue[head++]] = -1;
            while (w >= 0) {
                const int following = link[w], e = w / d, p = w % d, x = net.arcs[e].from;
                if (alive[x * d + p] && !seek(e, p, run_of[w])) drop(x, p);
                w = following;
            }
        }
        if (head == queue.size()) { queue.clear(); head = 0; }
        return !failed;
    }
};

// ---- The next two only handle rules of the form "to - from lies in one of these shifts".

// AC-3 on bitsets: the supported positions of x are the OR of shifted copies of y.
struct AC3Bitset : Algorithm {
    using Algorithm::Algorithm;

    bool load(const Alive& initial) override {
        words = (d + 63) / 64;
        bits.assign(n * words, 0);
        for (int x = 0; x < n; x++)
            for (int p = 0; p < d; p++)
                if (initial[x * d + p]) bits[x * words + p / 64] |= 1ull << (p % 64);
        for (int x = 0; x < n; x++) if (empty(x)) return !(failed = true);
        queued.assign(n, 0);
        for (int x = 0; x < n; x++) push(x);
        return propagate();
    }

    bool remove(int x, int lo, int hi) override {
        for (int p = lo; p <= hi; p++) bits[x * words + p / 64] &= ~(1ull << (p % 64));
        if (empty(x)) return !(failed = true);
        push(x);
        return propagate();
    }

    Alive domains() const override {
        Alive out(n * d);
        for (int x = 0; x < n; x++)
            for (int p = 0; p < d; p++) out[x * d + p] = bits[x * words + p / 64] >> (p % 64) & 1;
        return out;
    }

private:
    using Bits = std::vector<uint64_t>;
    int words = 0;
    Bits bits;
    std::vector<int> queue, queued;

    void push(int x) { if (!queued[x]) { queued[x] = 1; queue.push_back(x); } }
    bool empty(int x) const {
        for (int i = 0; i < words; i++) if (bits[x * words + i]) return false;
        return true;
    }

    // out[p] |= in[p + s]
    void or_shifted(Bits& out, const uint64_t* in, int s) const {
        const int whole = std::abs(s) / 64, part = std::abs(s) % 64;
        for (int i = 0; i < words; i++) {
            const int j = s >= 0 ? i + whole : i - whole, k = s >= 0 ? j + 1 : j - 1;
            uint64_t v = 0;
            if (j >= 0 && j < words) v = s >= 0 ? in[j] >> part : in[j] << part;
            if (part && k >= 0 && k < words) v |= s >= 0 ? in[k] << (64 - part) : in[k] >> (64 - part);
            out[i] |= v;
        }
    }

    // out |= OR of all shifts from..to, both on the same side of zero, by doubling from `from`.
    void or_window(Bits& out, const uint64_t* in, int from, int to) const {
        const int need = std::abs(to - from) + 1, sign = to >= from ? 1 : -1;
        Bits acc(words, 0);
        or_shifted(acc, in, from);
        for (int have = 1; have < need;) {
            const int s = std::min(have, need - have);
            const Bits copy = acc;
            or_shifted(acc, copy.data(), sign * s);
            have += s;
        }
        for (int i = 0; i < words; i++) out[i] |= acc[i];
    }

    bool propagate() {
        for (size_t head = 0; head < queue.size(); head++) {
            const int y = queue[head];
            queued[y] = 0;
            for (int e : net.into[y]) {
                const Arc& arc = net.arcs[e];
                Bits supported(words, 0);
                for (Range s : arc.shifts) {
                    const int lo = std::max(s.lo, 1 - d), hi = std::min(s.hi, d - 1);
                    if (lo <= hi && hi >= 0) or_window(supported, &bits[y * words], std::max(lo, 0), hi);
                    if (lo <= hi && lo < 0) or_window(supported, &bits[y * words], std::min(hi, -1), lo);
                }
                uint64_t changed = 0;
                for (int i = 0; i < words; i++) {
                    uint64_t& word = bits[arc.from * words + i];
                    changed |= word & ~supported[i];
                    word &= supported[i];
                }
                if (changed && empty(arc.from)) return !(failed = true);
                if (changed) push(arc.from);
            }
        }
        queue.clear();
        return true;
    }
};

// In the spirit of AC-5: when the dead interval L..R grows, the positions whose shifted window
// lies inside it are known from arithmetic, so nothing has to be remembered per value.
struct AC5Shift : Algorithm {
    using Algorithm::Algorithm;

    bool load(const Alive& initial) override {
        reset(initial);
        if (failed) return false;
        gap_lo.assign(n * d, -1);
        gap_hi.assign(n * d, -1);
        jump.resize(n * (d + 1));
        for (int x = 0; x < n; x++)
            for (int p = 0, start = -1; p <= d; p++) {
                const bool gone = p < d && !alive[x * d + p];
                jump[x * (d + 1) + p] = gone ? p + 1 : p;
                if (gone && start < 0) start = p;
                if (!gone && start >= 0) {
                    gap_hi[x * d + start] = p - 1;
                    gap_lo[x * d + p - 1] = start;
                    start = -1;
                }
            }
        for (const Arc& arc : net.arcs)
            for (int p = 0; p < d; p++)
                if (alive[arc.from * d + p] && !supported(arc, p)) {
                    drop(arc.from, p);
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
    std::vector<int> gap_lo, gap_hi, jump, queue;   // gap_*: other end of a dead interval
    size_t head = 0;

    int live(int y, int p) {
        int* to = &jump[y * (d + 1)];
        int root = p;
        while (to[root] != root) root = to[root];
        while (to[p] != root) { const int t = to[p]; to[p] = root; p = t; }
        return root;
    }

    bool supported(const Arc& arc, int p) {
        for (Range s : arc.shifts) {
            const int lo = std::max(0, p + s.lo), hi = std::min(d - 1, p + s.hi);
            if (lo <= hi && live(arc.to, lo) <= hi) return true;
        }
        return false;
    }

    void drop(int x, int p) {
        alive[x * d + p] = 0;
        if (!--size[x]) failed = true;
        queue.push_back(x * d + p);
    }

    bool propagate() {
        while (head < queue.size() && !failed) {
            const int y = queue[head] / d, q = queue[head] % d;
            head++;
            int *lo_of = &gap_lo[y * d], *hi_of = &gap_hi[y * d], L = q, R = q;
            if (q > 0 && lo_of[q - 1] >= 0) L = lo_of[q - 1];
            if (q < d - 1 && hi_of[q + 1] >= 0) R = hi_of[q + 1];
            hi_of[L] = R;
            lo_of[R] = L;
            if (hi_of[q] < 0) hi_of[q] = q;
            if (lo_of[q] < 0) lo_of[q] = q;
            jump[y * (d + 1) + q] = q + 1;
            const int from = L ? L : -2 * d, to = R < d - 1 ? R : 3 * d;   // nothing lives outside
            for (int e : net.into[y]) {
                const Arc& arc = net.arcs[e];
                for (Range s : arc.shifts) {
                    const int a = std::max({0, from - s.lo, q - s.hi}), b = std::min({d - 1, to - s.hi, q - s.lo});
                    for (int p = a; p <= b; p++)
                        if (alive[arc.from * d + p] && !supported(arc, p)) {
                            drop(arc.from, p);
                            if (failed) return false;
                        }
                }
            }
        }
        if (head == queue.size()) { queue.clear(); head = 0; }
        return !failed;
    }
};
