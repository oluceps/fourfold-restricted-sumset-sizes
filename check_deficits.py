"""Verify the finite fourth-order deficit construction in thresholds.md."""

from itertools import combinations
from math import comb
from pathlib import Path

from check_short_blocks import sum_masks


CERTIFICATE = Path(__file__).resolve().parent / 'data' / 'fourth_deficits.txt'
FIRST_BUDGET = 17
SMALL_BUDGET = 60
SMALL_CAPACITY = 13_856
ANALYTIC_BUDGET = 2**11


def load_deficits():
    small, ladder = [], []
    for line in CERTIFICATE.read_text().splitlines():
        fields = line.partition('#')[0].split()
        if not fields:
            continue
        role, *numbers = fields
        deficit, *points = map(int, numbers)
        if role not in ('small', 'ladder') or deficit <= 0 or not points:
            raise ValueError(f'invalid certificate row {line!r}')
        if points[0] < 0 or points != sorted(set(points)):
            raise ValueError(f'expected distinct nonnegative points in {line!r}')
        if role == 'small':
            counts = [len({sum(part) for part in combinations(points, j)}) for j in range(5)]
            store = small
        else:
            counts = [mask.bit_count() for mask in sum_masks(points)]
            store = ladder
        size = len(points)
        expected = [comb(size, j) for j in range(5)]
        expected[4] -= deficit
        if counts != expected:
            raise ValueError(f'deficit {deficit} on {size} points has wrong profile {counts}')
        store.append((size, deficit))
    return small, ladder


def cover_budgets(small, ladder):
    # Bit d means that separated copies of small sets realize deficit d within q points.
    clip = (1 << (SMALL_CAPACITY + 1)) - 1
    reachable = [1]
    prefix = [0]
    for q in range(1, SMALL_BUDGET + 1):
        mask = reachable[-1]
        for size, deficit in small:
            if size <= q:
                mask |= (reachable[q - size] << deficit) & clip
        reachable.append(mask)
        first_missing = ~mask & (mask + 1)
        prefix.append(first_missing.bit_length() - 2)

    # If [0,P] is covered with q-size points, adding one copy also covers
    # [deficit,deficit+P]. Their union is an interval when deficit <= P+1.
    for q in range(SMALL_BUDGET + 1, ANALYTIC_BUDGET):
        top = prefix[-1]
        for size, deficit in ladder:
            if size <= q and deficit <= prefix[q - size] + 1:
                top = max(top, prefix[q - size] + deficit)
        prefix.append(top)

    for q in range(FIRST_BUDGET, ANALYTIC_BUDGET):
        required = comb(q + 1, 2)
        if prefix[q] < required:
            raise ValueError(f'{q} points cover through {prefix[q]}, need {required}')
    return prefix


def main():
    small, ladder = load_deficits()
    prefix = cover_budgets(small, ladder)
    print(f'Verified {len(small)} small profiles by combinations and {len(ladder)} ladder profiles by bit sets')
    print(f'Every deficit from 0 through binom(q+1, 2) is covered for {FIRST_BUDGET} <= q < {ANALYTIC_BUDGET}')
    q = ANALYTIC_BUDGET - 1
    print(f'q={q}: verified through deficit {prefix[q]}')


if __name__ == '__main__':
    main()
