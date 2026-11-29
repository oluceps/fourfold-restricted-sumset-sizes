"""Search for short-block witnesses, using the families in check_short_blocks.py.

A parent is stored with ranges of positions for its last active point. The
Lean checker verifies the cardinalities on those ranges and their coverage.
"""

import argparse
from itertools import chain
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from check_short_blocks import (  # noqa: E402
    CERTIFICATE,
    EXTENDED_CERTIFICATE,
    EXTENDED_TAILS,
    moving_points,
    read_certificate,
    structural_cap,
    sum_masks,
)


def mask(first, step, count):
    if step == 0:
        return 1 << first
    return (((1 << (step * count)) - 1) // ((1 << step) - 1)) << first


def set_bits(bits):
    while bits:
        low = bits & -bits
        yield low.bit_length() - 1
        bits ^= low


def sweep_ranges(rows, padded, first, last):
    """Find intervals on which the weighted count is affine in the last point."""
    edges = 0
    for j in range(max(2, 4 - padded), 5):
        a, b = rows[j], rows[j - 1]
        left_edges = a ^ (a >> 1)
        for bit in set_bits(b ^ (b << 1)):
            edges |= left_edges >> bit
    edges = (edges >> first) & ((1 << (last - first)) - 1)
    start = first
    for edge in set_bits(edges):
        end = first + edge + 1
        yield start, end
        start = end
    yield start, last


def cover(r, m, denominator, missing, parents):
    block = sum_masks(range(m))
    for active in range(1, r + 1):
        if not missing:
            return missing
        padded = r - active
        weights = [comb(padded + 1, 4 - j) for j in range(5)]
        pair_weight = comb(padded, 2)
        for h in range(3 * m * denominator + 1 if active > 1 else 1):
            extras = moving_points(m, active - 1, h, denominator)
            rows = sum_masks(extras, block)
            base = sum(w * row.bit_count() for w, row in zip(weights, rows))
            if base < (missing & -missing).bit_length() - 1:
                continue
            _, singles, pairs, triples, quads = rows

            def size(u):
                return (base - ((quads >> u) & triples).bit_count()
                        - padded * ((triples >> u) & pairs).bit_count()
                        - pair_weight * ((pairs >> u) & singles).bit_count())

            first = extras[-1] + 1 if extras else m
            last = max(first, pairs.bit_length(), triples.bit_length(), quads.bit_length())
            ranges = []
            for low, high in sweep_ranges(rows, padded, first, last):
                x, y = size(low), size(high)
                step = abs(y - x) // max(1, high - low)
                bits = mask(min(x, y), step, high - low + 1)
                if missing & bits:
                    ranges.append((low, high - low))
                    missing &= ~bits
                    if not missing:
                        break
            if ranges:
                parents.append((extras, ranges))
            if not missing:
                return missing
    return missing


def witness_row(r, m, denominator):
    first = structural_cap(r - 1, m + 1) + 1
    last = structural_cap(r, m)
    if last < first:
        return []
    missing = mask(first, 1, last - first + 1)
    parents = []
    for d in dict.fromkeys([denominator, 2, 4, 8]):
        missing = cover(r, m, d, missing, parents)
        if not missing:
            return parents
    raise ValueError(f"r={r}, m={m}, missing targets {list(set_bits(missing))}")


def length_range(r):
    first = max(1, 4 - r)
    last = 7 if r <= 3 else 6 if r == 4 else comb(r, 2) + 2
    return range(first, last + 1)


def rows(r):
    denominators = read_certificate(CERTIFICATE) | read_certificate(EXTENDED_CERTIFICATE, EXTENDED_TAILS)
    return [(m, witness_row(r, m, denominators.get((r, m), 2))) for m in length_range(r)]


def lean_row(parents):
    entries = []
    for extras, ranges in parents:
        moves = ", ".join(f"({low}, {width})" for low, width in ranges)
        entries.append(f"    ⟨{extras}, [{moves}]⟩")
    return "[\n" + ",\n".join(entries) + "]" if entries else "[]"


def dispatch(r, certs, name, chunks):
    lines = [f"/-- All bounded layers in this table at outlier count {r}. -/",
             f"theorem {name} {{m : ℕ}} (hlo : {certs[0][0]} ≤ m) (hhi : m < {certs[-1][0] + 1}) :",
             f"    Layer m {r} := by"]
    for label, limit in chunks[:-1]:
        lines += [f"  by_cases hc{limit} : m < {limit}",
                  f"  · exact {label} (by omega) hc{limit}"]
    return lines + [f"  exact {chunks[-1][0]} (by omega) hhi", "", "end Fourfold.SmallBlock", ""]


def write_module(r, certs, part=None):
    if r >= 13 and part is None:
        # Split row 13 at a six-row check boundary near the middle of its source.
        # Use smaller modules for the larger kernel checks at higher outlier counts.
        rows_per_part = 42 if r == 13 else 12
        table_parts = []
        for start in range(0, len(certs), rows_per_part):
            subset = certs[start:start + rows_per_part]
            low = subset[0][0]
            write_module(r, subset, part=low)
            table_parts.append((f"SmallBlockPart{r}At{low}", f"layers{r}At{low}", subset[-1][0] + 1))
        lines = ["module", "", *(f"public import Fourfold.Certificates.{module}"
                                  for module, _, _ in table_parts), "", "public section", "",
                 "namespace Fourfold.SmallBlock", ""]
        lines += dispatch(r, certs, f"layers{r}", [(name, limit) for _, name, limit in table_parts])
        Path(__file__).with_name(f"SmallBlockRows{r}.lean").write_text("\n".join(lines))
        return

    lines = ["module", "", "public import Fourfold.Certificates.SmallBlockCheck", "",
             "/-! Generated by `SmallBlockGenerate.py`. The kernel checks each group of rows. -/",
             "", "public section", "", "namespace Fourfold.SmallBlock", "",
             "set_option Elab.async false", ""]
    if part is not None:
        lines += ["set_option maxRecDepth 32768", ""]
    chunks = []
    rewrite = ["  rw [Nat.add_sub_cancel' hlo] at hrow", "  exact hrow"] if part is not None else [
        "  simpa only [Nat.add_sub_cancel' hlo] using hrow"
    ]
    rows_per_check = 6 if r <= 13 else 1
    for start in range(0, len(certs), rows_per_check):
        chunk = certs[start:start + rows_per_check]
        low = chunk[0][0]
        label = f"rows{r}_{low}"
        chunk_rows = ",\n  ".join(lean_row(parents) for _, parents in chunk)
        lines += [f"private def {label} : List (List Parent) := [\n  {chunk_rows}]", "",
                  "set_option maxRecDepth 32768 in", "set_option maxHeartbeats 0 in",
                  f"private theorem {label}_checked : checkRows {r} {low} {label} = true := by",
                  "  decide +kernel", "",
                  f"private theorem {label}_covers {{m : ℕ}} (hlo : {low} ≤ m) "
                  f"(hhi : m < {low+len(chunk)}) : Layer m {r} := by",
                  f"  have hlen : {label}.length = {len(chunk)} := rfl",
                  f"  have hrow := checkRows_sound {label}_checked (i := m - {low}) (by rw [hlen]; omega)",
                  *rewrite, ""]
        chunks.append((f"{label}_covers", low + len(chunk)))
    name = f"layers{r}" if part is None else f"layers{r}At{part}"
    module = f"SmallBlockRows{r}" if part is None else f"SmallBlockPart{r}At{part}"
    lines += dispatch(r, certs, name, chunks)
    Path(__file__).with_name(f"{module}.lean").write_text("\n".join(lines))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("outliers", type=int, nargs="+", choices=range(1, 18))
    parser.add_argument("--write", action="store_true", help="write the Lean certificate modules")
    args = parser.parse_args()
    for r in args.outliers:
        certs = rows(r)
        parents = list(chain.from_iterable(data for _, data in certs))
        spans = list(chain.from_iterable(ranges for _, ranges in parents))
        if args.write:
            write_module(r, certs)
        print(r, len(certs), len(parents), len(spans), sum(width for _, width in spans), flush=True)


if __name__ == "__main__":
    main()
