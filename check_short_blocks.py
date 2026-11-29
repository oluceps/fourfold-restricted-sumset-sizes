"""Verify finite positive certificates for restricted four-fold sums of short blocks."""
import argparse
from functools import cache
from itertools import combinations
from math import comb
from pathlib import Path


CERTIFICATE = Path(__file__).resolve().parent / 'data' / 'short_blocks.txt'
TAILS = {4: 7, 5: 13, 6: 18, 7: 24}
EXTENDED_CERTIFICATE = CERTIFICATE.with_name('short_blocks_extended.txt')
EXTENDED_TAILS = {r: min(comb(r, 2) + 3, 3*r + 6) for r in range(8, 18)}


def structural_cap(r, m):
    """Fix the 4-j outliers used. The j-sums of the block fill j*(m-j)+1 values."""
    return sum(comb(r, 4-j) * (j*(m-j) + 1) for j in range(min(4, m) + 1))


def read_certificate(path, tails=TAILS):
    rows = {}
    for line in path.read_text().splitlines():
        fields = line.partition('#')[0].split()
        if not fields:
            continue
        r, first, last, denominator = map(int, fields)
        if r not in tails or not (1 <= first <= last < tails[r]) or denominator <= 0:
            raise ValueError(f'invalid certificate line {line!r}')
        for m in range(first, last + 1):
            if (r, m) in rows:
                raise ValueError(f'duplicate certificate row r={r} m={m}')
            rows[r, m] = denominator
    return rows


def sum_masks(points, initial=(1, 0, 0, 0, 0)):
    """Extend the initial sumsets. Bit t at index j records a j-sum of value t."""
    masks = list(initial)
    for point in points:
        # Descend in j so the source mask still omits the new point.
        for j in range(4, 0, -1):
            masks[j] |= masks[j-1] << point
    return masks


def moving_points(m, count, h, denominator):
    return [m + i + (2**i * h) // denominator for i in range(count)]


def witnessed_sizes(r, m, denominator, targets):
    sizes = set()
    for h in range(3*m*denominator + 1):
        parent = [*range(m), *moving_points(m, r-1, h, denominator)]
        if len(parent) != m + r - 1 or sorted(set(parent)) != parent:
            raise ValueError(f'invalid witness parent {parent}')
        _, _, _, triples, quads = sum_masks(parent)
        # At the last u, even the smallest sum using u exceeds every parent four-sum.
        last = sum(parent[-4:]) - sum(parent[:3]) + 1
        total = quads.bit_count() + triples.bit_count()
        for u in range(parent[-1] + 1, last + 1):
            sizes.add(total - ((quads >> u) & triples).bit_count())
        if sizes == targets:
            break
    return sizes


def cover_with_padding(q, m, active, denominator, missing):
    """Remove targets witnessed by active moving points and q-active separated points."""
    padded = q - active
    pair_weight = comb(padded, 2)
    weights = [comb(padded + 1, 4-j) for j in range(5)]
    # S_j([0,m-1]) is an interval of width j*(m-j)+1 starting at binom(j,2).
    block = [0] * 5
    for j in range(min(4, m) + 1):
        width = j*(m-j) + 1
        block[j] = ((1 << width) - 1) << comb(j, 2)
    bottom = min(missing)
    upper = structural_cap(q, m)
    lower = 4*(m+q) - 15
    last_h = 3*m*denominator if active > 1 else 0
    for h in range(last_h + 1):
        extras = moving_points(m, active - 1, h, denominator)
        masks = sum_masks(extras, block)
        # Baseline if u and all padded points were separated: each choice of
        # 4-j such points contributes a disjoint copy of the parent j-sums.
        baseline = sum(weight * mask.bit_count() for weight, mask in zip(weights, masks))
        if baseline < bottom:
            continue
        _, singles, pairs, triples, quads = masks
        first = extras[-1] + 1 if extras else m
        last = max(first, pairs.bit_length(), triples.bit_length(), quads.bit_length())
        for u in range(first, last + 1):
            # At order j in P union {u}, subtract |S_j(P) intersect (u+S_{j-1}(P))|.
            # There are binom(padded,4-j) disjoint choices of padded points in this row.
            size = (baseline - ((quads >> u) & triples).bit_count()
                    - padded * ((triples >> u) & pairs).bit_count()
                    - pair_weight * ((pairs >> u) & singles).bit_count())
            if not lower <= size <= upper:
                raise ValueError(f'r={q} m={m} outside bounds: {size}')
            missing.discard(size)
        if not missing:
            return


@cache
def extended_missing(r, m, denominator):
    """At fixed k=m+r, carry actual coverage forward from the longer block."""
    if r == 0:
        # The block itself realizes the sole target 4*k-15 (all requested k >= 4).
        return frozenset()
    previous_cap = structural_cap(r-1, m+1)
    missing = set(extended_missing(r-1, m+1, denominator))
    missing.update(range(previous_cap + 1, structural_cap(r, m) + 1))
    for active in range(1, r+1):
        if not missing:
            break
        cover_with_padding(r, m, active, denominator, missing)
    return frozenset(missing)


def check_small_lower_endpoints():
    # Fourfold.sums_four_lower_bound proves necessity for every k >= 4.
    # Here direct enumeration checks attainment for the consecutive sets at small k.
    for k in range(4, 8):
        size = len({sum(part) for part in combinations(range(k), 4)})
        if size != 4*k - 15:
            raise ValueError(f'wrong consecutive lower endpoint for k={k}: {size}')
    print('Lower endpoints checked for k=4,5,6,7')


def check_few_outliers():
    targets = 0
    for r in range(4):
        for m in range(4-r, 8):
            missing = extended_missing(r, m, 2)
            if missing:
                raise ValueError(f'r={r} m={m} missing targets: {sorted(missing)}')
            targets += structural_cap(r, m) - (4*(m+r) - 15) + 1
    print(f'Verified {targets} targets with r=0..3 and m<=7')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--extended', action='store_true', help='replay the separate r=8..17 certificate')
    extended = parser.parse_args().extended
    tails = EXTENDED_TAILS if extended else TAILS
    rows = read_certificate(EXTENDED_CERTIFICATE if extended else CERTIFICATE, tails)
    if not extended:
        check_small_lower_endpoints()
        check_few_outliers()
    missing_rows = {}
    for r, tail in tails.items():
        for m in range(1, tail):
            lower = 4*(m+r) - 15
            upper = structural_cap(r, m)
            targets = range(lower, upper + 1)
            denominator = rows.get((r, m))
            if denominator is None:
                missing = targets
            elif extended:
                missing = extended_missing(r, m, denominator)
            else:
                expected = set(targets)
                sizes = witnessed_sizes(r, m, denominator, expected)
                if sizes - expected:
                    raise ValueError(f'r={r} m={m} outside bounds: {sorted(sizes - expected)}')
                missing = expected - sizes
            if missing:
                missing_rows[r, m] = sorted(missing)
            verified = len(targets) - len(missing)
            print(f'r={r} m={m:2}  [{lower}, {upper}]  {verified}/{len(targets)} verified')
    if missing_rows:
        for (r, m), missing in missing_rows.items():
            print(f'r={r} m={m} missing targets: {missing}')
        return 1
    print('Missing targets: none')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
