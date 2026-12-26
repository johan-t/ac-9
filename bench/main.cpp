// Usage: bench test                                compare every algorithm with a naive fixpoint
//        bench GRAPH RULES LENGTH CALENDAR ORDER   race; see the comments below
//        bench fixed CALENDAR ORDER                race on fixed "15 min to 3 h before" rules
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <memory>
#include <string>
#include "ac9.hpp"
#include "baselines.hpp"

using std::string;
using std::vector;

struct Contestant { const char* name; bool shifts_only; std::unique_ptr<Algorithm> (*make)(const Network&); };
template <class A> std::unique_ptr<Algorithm> make(const Network& net) { return std::make_unique<A>(net); }
const Contestant contestants[] = {
    {"AC-3", false, make<AC3>},
    {"AC-6 first", false, make<AC6<Pick::First>>},
    {"AC-6 last", false, make<AC6<Pick::Last>>},
    {"AC-6 random", false, make<AC6<Pick::Random>>},
    {"AC-3 bitset", true, make<AC3Bitset>},
    {"AC-5 shift", true, make<AC5Shift>},
    {"AC-9", false, make<AC9>},
};

bool only_shifts(const Network& net) {
    for (const Arc& a : net.arcs) if (a.shifts.empty()) return false;
    return true;
}

// ---------------------------------------------------------------- tests

bool naive(const Network& net, Alive& alive) {
    const int d = net.d;
    for (bool changed = true; changed;) {
        changed = false;
        for (const Arc& a : net.arcs)
            for (int p = 0; p < d; p++) {
                if (!alive[a.from * d + p]) continue;
                bool ok = false;
                for (int k = a.offset[p]; k < a.offset[p + 1]; k++)
                    for (int q = a.runs[k].lo; q <= a.runs[k].hi; q++) ok |= alive[a.to * d + q];
                if (!ok) { alive[a.from * d + p] = 0; changed = true; }
            }
    }
    for (int x = 0; x < net.n; x++) {
        bool any = false;
        for (int p = 0; p < d; p++) any |= alive[x * d + p];
        if (!any) return false;
    }
    return true;
}

void test() {
    Rng g(1);
    const int networks = 20000;
    int removals = 0, emptied = 0;
    for (int i = 0; i < networks; i++) {
        const int n = uniform(g, 2, 5), d = uniform(g, 1, 90), keep = uniform(g, 5, 10);
        Network net(n, d);
        const bool shifts = i % 2;
        for (int x = 0; x < n; x++)
            for (int y = x + 1; y < n; y++) {
                if (uniform(g, 0, 9) >= 6) continue;
                if (shifts) {
                    vector<Range> s;
                    for (int k = uniform(g, 1, 3); k--;) { int a = uniform(g, -d, d); s.push_back({a, a + uniform(g, 0, d / 3)}); }
                    net.add_shift_rule(x, y, normalized(s));
                } else {
                    vector<Row> rows(d);
                    for (Row& row : rows) {
                        for (int k = uniform(g, 0, 9) ? uniform(g, 1, 3) : 0; k--;) { int a = uniform(g, 0, d - 1); row.push_back({a, std::min(d - 1, a + uniform(g, 0, d / 4))}); }
                        row = normalized(row);
                    }
                    net.add_rule(x, y, rows);
                }
            }
        Alive expected(n * d);
        for (auto& a : expected) a = uniform(g, 0, 9) < keep;
        vector<std::pair<const char*, std::unique_ptr<Algorithm>>> running;
        for (const Contestant& c : contestants)
            if (!c.shifts_only || (shifts && !net.arcs.empty())) {
                running.push_back({c.name, c.make(net)});
                running.back().second->load(expected);
            }
        bool ok = naive(net, expected);
        for (int step = 0;; step++) {
            for (auto& [name, a] : running)
                if (a->failed == ok || (ok && a->domains() != expected)) {
                    printf("MISMATCH: %s, network %d, step %d\n", name, i, step);
                    exit(1);
                }
            if (!ok) { emptied++; break; }
            if (step == 8) break;
            const int x = uniform(g, 0, n - 1), lo = uniform(g, 0, d - 1), hi = std::min(d - 1, lo + uniform(g, 0, d / 8));
            for (int p = lo; p <= hi; p++) expected[x * d + p] = 0;
            ok = naive(net, expected);
            for (auto& r : running) r.second->remove(x, lo, hi);
            removals++;
        }
    }
    printf("%d random networks, %d later removals, %d ended with an empty domain: all equal the naive fixpoint\n", networks, removals, emptied);
}

// ---------------------------------------------------------------- races

struct Booking { int x, lo, hi; };
struct Instance { Network net; Alive alive; vector<Booking> bookings; };

// 20 meetings fill up slot by slot. Their hidden solution always stays free, and where the
// other free time lies does not favour a search direction:
// gaps   about 20% of the slots stay free, spread over the week
// solid  one stretch of 70% of the week is booked without a gap; it starts anywhere
// front/back: earliest or latest slot first. mixed: ten meetings each way. random: any order.
vector<Booking> bookings(Rng& g, int n, int d, const string& order, bool solid, const vector<int>& hidden) {
    vector<Booking> out;
    if (order == "once") return out;
    const int busy = 20;
    vector<vector<int>> slots(busy);
    for (int i = 0; i < busy; i++) {
        const int from = solid ? uniform(g, 0, d * 3 / 10) : 0, to = solid ? from + d * 7 / 10 : d;
        for (int p = from; p < to; p++)
            if ((solid || uniform(g, 0, 4)) && p != hidden[i * (n / busy)]) slots[i].push_back(p);
        if (order == "back" || (order == "mixed" && i % 2)) std::reverse(slots[i].begin(), slots[i].end());
    }
    for (size_t k = 0; k < (size_t)d; k++)
        for (int i = 0; i < busy; i++)
            if (k < slots[i].size()) out.push_back({i * (n / busy), slots[i][k], slots[i][k]});
    if (order == "random") std::shuffle(out.begin(), out.end(), g);
    else if (order != "front" && order != "back" && order != "mixed") { fprintf(stderr, "unknown order %s\n", order.c_str()); exit(2); }
    return out;
}

// Two windows per start time, redrawn every hour ("hour") or drifting every minute ("minute").
// A hidden solution keeps every instance solvable.
Instance irregular(bool tree, bool hourly, int length, bool solid, const string& order, int seed) {
    Rng g(seed * 7919 + 13);
    const int n = tree ? 200 : 100, d = 3000;
    Network net(n, d);
    vector<int> hidden(n);
    for (int& t : hidden) t = uniform(g, 0, d - 1);
    auto add = [&](int x, int y) {
        vector<Row> rows(d);
        const int step = hourly ? 60 : 1;
        for (int b = 0; b < d; b += step) {
            int a1 = uniform(g, 0, d - 1), l1 = uniform(g, length / 2, length);
            int a2 = uniform(g, 0, d - 1), l2 = uniform(g, length / 2, length);
            if (!hourly) { a1 = (b + uniform(g, 0, 30) + d / 3) % d; a2 = (b * 3 + uniform(g, 0, 30)) % d; }
            for (int p = b; p < std::min(d, b + step); p++) {
                Row row{{a1 + p - b, std::min(d - 1, a1 + p - b + l1)}, {a2 + p - b, std::min(d - 1, a2 + p - b + l2)}};
                if (p == hidden[x]) row.push_back({std::max(0, hidden[y] - length / 2), std::min(d - 1, hidden[y] + length / 2)});
                rows[p] = normalized(row);
            }
        }
        net.add_rule(x, y, rows);
    };
    for (int c = 1; c < n; c++) add(tree ? (c - 1) / 6 : uniform(g, 0, c - 1), c);
    if (!tree)
        for (int k = 0; k < n; k++) { int x = uniform(g, 0, n - 1), y = uniform(g, 0, n - 1); if (x != y) add(x, y); }
    vector<Booking> b = bookings(g, n, d, order, solid, hidden);
    return {std::move(net), Alive(n * d, 1), std::move(b)};
}

// Pre-meetings start 15 min to 3 h before the meeting they feed, or 9 to 11 h before.
Instance fixed_rules(bool solid, const string& order, int seed) {
    Rng g(seed * 7919 + 13);
    const int n = 200, d = 3000;
    Network net(n, d);
    for (int c = 1; c < n; c++) net.add_shift_rule(c, (c - 1) / 6, {{15, 180}, {540, 660}});
    vector<int> hidden(n, uniform(g, 2400, d - 1));
    for (int c = 1; c < n; c++) hidden[c] = hidden[(c - 1) / 6] - uniform(g, 15, 180);
    Alive alive(n * d, 1);
    if (order == "once")
        for (int x = 0; x < n; x++)
            for (int k = 0; k < 3; k++) { int s = uniform(g, 0, d - 60); for (int p = s; p < s + 60; p++) alive[x * d + p] = 0; }
    vector<Booking> b = bookings(g, n, d, order, solid, hidden);
    return {std::move(net), std::move(alive), std::move(b)};
}

double now() { return std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now().time_since_epoch()).count(); }

// Prints one CSV line per contestant: case, seed, name, ms for load, ms for the bookings,
// bookings handled, share of values left. Best of two runs, except for
// AC-3, which is slow enough to time once.
void race(const string& name, int seed, const Instance& instance) {
    Alive reference;
    size_t reference_handled = 0;
    const bool shifts = only_shifts(instance.net);
    for (const Contestant& c : contestants) {
        if (c.shifts_only && !shifts) continue;
        double load = 1e18, handle = 1e18;
        size_t handled = 0;
        Alive result;
        for (int repeat = 0; repeat < (&c == contestants ? 1 : 2); repeat++) {
            auto a = c.make(instance.net);
            handled = 0;
            const double t0 = now();
            const bool ok = a->load(instance.alive);
            const double t1 = now();
            if (ok) for (const Booking& b : instance.bookings) { handled++; if (!a->remove(b.x, b.lo, b.hi)) break; }
            const double t2 = now();
            load = std::min(load, t1 - t0);
            handle = std::min(handle, t2 - t1);
            result = a->domains();
            if (a->failed) result.clear();          // which domain empties first is up to the algorithm
        }
        if (reference.empty() && &c == contestants) { reference = result; reference_handled = handled; }
        else if (result != reference || handled != reference_handled) { fprintf(stderr, "%s disagrees on %s\n", c.name, name.c_str()); exit(1); }
        double left = 0;
        for (auto v : result) left += v;
        printf("%s,%d,%s,%.3f,%.3f,%zu,%.3f\n", name.c_str(), seed, c.name, load, handle, handled, result.empty() ? 0 : left / result.size());
        fflush(stdout);
    }
}

int main(int argc, char** argv) {
    vector<string> arg(argv + 1, argv + argc);
    if (arg.size() == 1 && arg[0] == "test") return test(), 0;
    string name;
    for (const string& a : arg) name += (name.empty() ? "" : " ") + a;
    if (arg.size() == 3 && arg[0] == "fixed") {
        for (int seed = 1; seed <= 3; seed++) race(name, seed, fixed_rules(arg[1] == "solid", arg[2], seed));
        return 0;
    }
    if (arg.size() == 5) {
        for (int seed = 1; seed <= 3; seed++)
            race(name, seed, irregular(arg[0] == "tree", arg[1] == "hour", std::atoi(arg[2].c_str()), arg[3] == "solid", arg[4], seed));
        return 0;
    }
    fprintf(stderr, "usage: bench test\n"
                    "       bench tree|graph hour|minute LENGTH gaps|solid front|back|mixed|random|once\n"
                    "       bench fixed gaps|solid front|back|mixed|random|once\n");
    return 2;
}
