"""Reproduce the four-fold one-point extension analysis with Python 3."""

import argparse
import csv
import io
from collections import Counter
from itertools import combinations, groupby
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def restricted_sums(points, h):
    return {sum(subset) for subset in combinations(points, h)}


def read_rows(name):
    for line in (ROOT / 'data' / name).read_text().splitlines():
        if line and not line.startswith('#'):
            h, k, size, *points = map(int, line.split())
            assert len(set(points)) == len(points) == k
            yield h, k, size, tuple(sorted(points))


def load_inputs():
    parents = set()
    for h, k, size, points in read_rows('source_witnesses.txt'):
        if k == 10:
            assert len(restricted_sums(points, h)) == size
            parents.add(points)
    saved = {parent: [] for parent in parents}
    targets = []
    for h, k, size, points in read_rows('k11_fourfold.txt'):
        assert (h, k) == (4, 11) and len(restricted_sums(points, 4)) == size
        matches = [parent for parent in combinations(points, 10) if parent in parents]
        assert len(matches) == 1, (size, matches)
        saved[matches[0]].append(size)
        targets.append(size)
    assert len(parents) == 303 and sorted(targets) == list(range(29, 331))
    return saved


def runs(values):
    groups = groupby(enumerate(sorted(values)), key=lambda item: item[1] - item[0])
    intervals = []
    for _, group in groups:
        members = [value for _, value in group]
        intervals.append((members[0], members[-1]))
    return intervals


def longest(intervals):
    return max(intervals, key=lambda interval: interval[1] - interval[0])


def format_runs(intervals):
    return ' '.join(str(lo) if lo == hi else f'{lo}-{hi}' for lo, hi in intervals)


def extensions(parent, triples, fours):
    overlaps = Counter(x - y for x in fours for y in triples)
    total = len(triples) + len(fours)
    far = max(max(overlaps), max(parent)) + 1
    any_point = {total: far}
    new_maximum = {total: far}
    for u, count in overlaps.items():
        if u in parent:
            continue
        size = total - count
        any_point.setdefault(size, u)
        if u > max(parent):
            new_maximum.setdefault(size, u)
    return any_point, new_maximum


def ranking():
    records = []
    for parent, selected in sorted(load_inputs().items()):
        triples = restricted_sums(parent, 3)
        fours = restricted_sums(parent, 4)
        any_point, new_maximum = extensions(parent, triples, fours)
        # Independently enumerate all four-subsets for a witness of each entry.
        for size, u in set(any_point.items()) | set(new_maximum.items()):
            assert u not in parent and len(restricted_sums((*parent, u), 4)) == size
        assert set(selected) <= any_point.keys()
        intervals, right_intervals = runs(any_point), runs(new_maximum)
        lo, hi = longest(intervals)
        rlo, rhi = longest(right_intervals)
        records.append(dict(parent=' '.join(map(str, parent)), saved=len(selected),
                            saved_targets=format_runs(runs(selected)), s3=len(triples),
                            s4=len(fours), s3_runs=len(runs(triples)), s4_runs=len(runs(fours)),
                            targets=len(any_point), length=hi-lo+1, lo=lo, hi=hi,
                            runs=format_runs(intervals), right_targets=len(new_maximum),
                            right_length=rhi-rlo+1, right_lo=rlo, right_hi=rhi,
                            right_runs=format_runs(right_intervals)))
    # Stable sorting retains lexicographic parent order when length and start tie.
    records.sort(key=lambda row: (-row['length'], row['lo']))
    return records


def check_repeated_winner(points):
    period = max(points) - min(points) + 1
    offsets = [x - min(points) for x in points]
    for n in (10, 11, 12, 20, 30):
        parent = tuple(offsets[i % 10] + period * (i // 10) for i in range(n))
        triples, fours = (restricted_sums(parent, j) for j in (3, 4))
        any_point, _ = extensions(parent, triples, fours)
        lo, hi = longest(runs(any_point))
        print(f'periodic parent n={n:2d}   longest [{lo}, {hi}], length {hi-lo+1}')


def check_family():
    for n in (10, 11, 12, 16, 20, 23, 24, 25, 30, 40):
        parent = (0, 2, *range(18, n+11), *(n+t for t in (14, 17, 19, 23, 24)))
        assert len(set(parent)) == n
        triples, fours = (restricted_sums(parent, j) for j in (3, 4))
        end = max(fours) - min(triples) + 1
        targets = {len(fours | {u+y for y in triples}) for u in range(max(parent)+1, end+1)}
        if n >= 24:
            assert triples == set(range(20, 3*n+58)) | {3*n+j for j in (59, 60, 61, 64, 66)}
            assert fours == set(range(39, 4*n+77)) | {4*n+j for j in (78, 80, 83)}
            assert targets == set(range(4*n+50, 7*n+85))
        print(f'n={n:2d}   right extensions: {format_runs(runs(targets))}')


def check_three_negative_points():
    for m in (7, 8, 12, 20):
        p_last, q_last, r_last = m-1, 3*m-4, 7*m-11
        stages = ([(p, p+1, p+2) for p in range(1, p_last+1)]
                  + [(p_last, q, q+1) for q in range(p_last+1, q_last+1)]
                  + [(p_last, q_last, r) for r in range(q_last+1, r_last+1)])
        attained = set()
        for p, q, r in stages:
            parent = (-r, -q, -p, *range(m))
            triples, fours = (restricted_sums(parent, j) for j in (3, 4))
            assert len(fours) == max(fours) - min(fours) + 1
            end = max(fours) - min(triples) + 1
            targets = {len(fours | {y+u for y in triples}) for u in range(m, end+1)}
            assert targets == set(range(len(fours)+4, len(fours)+len(triples)+1))
            attained.update(targets)
        n = m + 3
        assert targets == set(range(15*n-66, 26*n-114))
        assert set(range(4*n-11, 26*n-114)) <= attained
        step = 4*m + 1
        separated = (*range(m), *(step * t for t in (1, 2, 4, 8)))
        assert len(restricted_sums(separated, 4)) == 32*(n+1)-192
        print(f'three negative points n={n:2d}   full path includes [{4*n-11}, {26*n-115}]')


def check_upper_band():
    for m in (7, 8, 12, 20):
        block = tuple(range(m))
        x = 100 * (4*m + 1)
        y = 3*x
        targets = set()
        for v in range(m, 4*m - 8):
            base = (*block, v)
            pairs, triples, fours = (restricted_sums(base, j) for j in (2, 3, 4))
            baseline = len(fours) + 3*len(triples) + 3*len(pairs) + len(base)
            for deficit in range(8):
                shift = v + m - 3 - deficit
                z = x + y + shift
                points = (*base, x, y, z)
                assert len(set(points)) == m + 4
                count = len(restricted_sums(points, 4))
                assert count == baseline - deficit
                targets.add(count)
        assert targets == set(range(20*m - 35, 32*m - 63))
        print(f'upper construction k={m+4:2d}   [{min(targets)}, {max(targets)}]')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='regenerate parent_profiles.csv')
    args = parser.parse_args()
    records = ranking()
    text = io.StringIO()
    writer = csv.DictWriter(text, records[0].keys(), lineterminator='\n')
    writer.writeheader()
    writer.writerows(records)
    path = ROOT / 'data' / 'parent_profiles.csv'
    if args.write:
        path.write_text(text.getvalue())
    else:
        assert path.read_text() == text.getvalue(), 'parent_profiles.csv differs from recomputation'
    print(f'{len(records)} parents; {sum(r["saved"] for r in records)} certificates; '
          f'{sum(r["saved"] > 0 for r in records)} parents used in certificates')
    for label, rows, key, lo, hi in [
        ('all parents', records, 'length', 'lo', 'hi'),
        ('saved parents', [r for r in records if r['saved']], 'length', 'lo', 'hi'),
        ('new maximum', records, 'right_length', 'right_lo', 'right_hi'),
    ]:
        best = max(row[key] for row in rows)
        for row in rows:
            if row[key] == best:
                print(f'{label}: [{row[lo]}, {row[hi]}], {best} targets, A = {row["parent"]}')
    check_repeated_winner(tuple(map(int, records[0]['parent'].split())))
    check_family()
    check_three_negative_points()
    check_upper_band()


if __name__ == '__main__':
    main()
