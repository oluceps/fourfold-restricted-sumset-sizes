"""Finite checks of the multi-group construction in outliers.md, using direct enumeration."""
from itertools import combinations
from math import comb


def cardinality(points, degree):
    return len({sum(part) for part in combinations(points, degree)})


def distinct_parts(target, limit):
    parts = []
    while target:
        part = min(target, limit)
        assert part > 0
        parts.append(part)
        target -= part
        limit = part - 1
    return parts


def verify(m, r, v, deficits):
    base = (*range(m), v)
    q = r - 1
    groups, remaining = divmod(q, 4)
    counts = [cardinality(base, j) for j in range(5)]
    baseline = sum(comb(q, i) * counts[4-i] for i in range(5))
    high = v + m - 1
    for d in deficits:
        parts = distinct_parts(d, m-2)
        assert len(parts) <= groups
        shifts = [high-part for part in parts]
        shifts.extend(high+i+1 for i in range(groups-len(parts)))
        scale = 4 * max(v, *shifts) + 1
        points = list(base)
        for shift in shifts:
            points.extend((10*scale, 11*scale, 13*scale, 14*scale+shift))
            scale *= 64
        for _ in range(remaining):
            points.append(scale)
            scale *= 64
        assert len(set(points)) == m+r
        assert cardinality(points, 4) == baseline-d, (m, r, v, d)
    print(f'm={m}, r={r}, v={v}: checked {len(deficits)} deficits through {max(deficits)}')


if __name__ == '__main__':
    for r in (5, 8, 9, 12, 13):
        m = 3*r + 6
        maximum = comb(r, 2)
        # At r=8 the largest deficit uses the entire capacity of one group.
        # At r>=9, two active groups can both contribute ambiguous pairs.
        verify(m, r, m, range(maximum+1) if r <= 9 else [0, m-2, m-1, maximum])
        verify(m, r, 4*m-9, [0, 1, maximum])
