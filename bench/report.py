"""Summarise results.csv: median of three seeds, load plus bookings, in milliseconds."""
import csv
import statistics
import sys
from collections import defaultdict

times = defaultdict(lambda: defaultdict(list))
for case, _, name, load, handle, *_ in csv.reader(open(sys.argv[1])):
    times[case][name].append(float(load) + float(handle))
median = {case: {name: statistics.median(v) for name, v in row.items()} for case, row in times.items()}


def table(cases, names):
    print(f"{'ms':<32}" + "".join(f"{n:>13}" for n in names) + f"{'AC-9 vs best':>16}")
    worst = dict.fromkeys(names, 0)
    for case in cases:
        row = median[case]
        best = min(row[n] for n in names)
        rival = min(row[n] for n in names if n != "AC-9")
        ratio = rival / row["AC-9"]
        for n in names:
            worst[n] = max(worst[n], row[n] / best)
        verdict = f"{ratio:.1f}x faster" if ratio >= 1 else f"{1 / ratio:.1f}x slower"
        print(f"{case:<32}" + "".join(f"{row[n]:>13.2f}" for n in names) + f"{verdict:>16}")
    print(f"{'worst slowdown vs best':<32}" + "".join(f"{worst[n]:>12.1f}x" for n in names) + "\n")


general = ["AC-3", "AC-6 first", "AC-6 last", "AC-6 random", "AC-9"]
for calendar in ("gaps", "solid"):
    table([c for c in median if f" {calendar} " in c and not c.startswith("fixed")], general)
table([c for c in median if c.startswith("fixed")], general[:-1] + ["AC-3 bitset", "AC-5 shift", "AC-9"])
