# The restricted four-fold sumset spectrum for an interval and additional points

For a finite integer set $A$, let $S_j(A)$ be the set of sums of $j$ distinct elements. For every $k=m+r\ge 4$ with $m\ge 1$ and $r\ge 0$, the sizes of $S_4(A)$ among $k$-element sets containing a prescribed block of $m$ consecutive integers are exactly

$$
[4k-15,U_r(m)]\cap\mathbb Z,\qquad U_r(m)=\sum_{j=0}^{\min(4,m)}\binom r{4-j}\bigl(j(m-j)+1\bigr).
$$

Thus every positive block length in the domain works. For $m=3$, the upper endpoint is $\binom k4$, so every size in the unrestricted spectrum has a witness containing three prescribed consecutive integers, for every $k\ge4$. `Fourfold.consecutive_spectrum_exact` proves the full result in Lean. The kernel checks the finite certificates and the induction covering all remaining parameters. [Full proof](thresholds.md) · [Lean theorems](Fourfold/ExactSpectrum.lean)

For $m\ge4$, the cap is the polynomial treated in the earlier parameterized proof. For $r\ge5$, that proof fills the spectrum under $m\ge\binom r2+3$ in Lean or $m\ge3r+6$ on paper. These results supply the long-block starting cases for the general proof. [Earlier proof](outliers.md) · [Lean long-block spectrum](Fourfold/Outliers.lean)

## Four points outside the interval

For every $k\ge11$, the possible values of $|S_4(A)|$ among $k$-element sets containing $k-4$ consecutive integers are exactly

$$
[4k-15,\,32k-192]\cap\mathbb Z.
$$

The left endpoint is attained by a consecutive set. The upper bound counts four-element subsets according to which of the four extra points they use. To fill the interval, one construction realizes the lower range by moving three negative points. A second realizes the upper range by making two classes of four-sums overlap in any chosen number of values from zero to seven. The Lean theorem `Fourfold.fourfold_consecutive_spectrum` proves both directions. [Proof](spectrum.md) · [Lean statement](Fourfold/Spectrum.lean)

At $k=11$, requiring $[0,6]\subseteq A$ gives the complete spectrum $[29,160]$. The finite search over arbitrary eleven-point sets produced witnesses for every size from 29 through 330. This difference illustrates the role of the consecutive block. The upper endpoint 160 is sharp for that block length. [Explicit witnesses for the structured case](Fourfold/BlockSeven.lean) · [Unrestricted finite certificates](data/k11_fourfold.txt)

## Which parents contribute the longest runs?

The original search started from 303 ten-element sets (the parents) and kept one eleven-point witness for each four-fold size from 29 to 330. All 302 saved sets have exactly one ten-point subset in the input pool. They use 28 of the 303 parents. The largest contribution to the saved file is 50 consecutive targets, $256,\ldots,305$, from $\{-310,-182,6,38,77,120,151,163,170,347\}$. The other two most frequently used parents account for 47 targets each. Keeping a single witness per target obscures other parents that realize the same values.

| Parents and allowed insertion | Parent $A$ | Longest interval | Length | Saved rows from $A$ |
| --- | --- | ---: | ---: | ---: |
| All 303, any $u\notin A$ | 15, 17, 26, 28, 49, 57, 76, 90, 95, 100 | 165–249 | 85 | 0 |
| All 303, runner-up, any $u\notin A$ | 3, 6, 8, 10, 17, 48, 64, 83, 96, 100 | 189–271 | 83 | 0 |
| Among the 28 saved parents, any $u\notin A$ | −4, 12, 15, 63, 64, 76, 88, 95, 97, 99 | 188–268 | 81 | 2 |
| All 303, $u>\max A$ | 2, 4, 20, 21, 22, 26, 29, 31, 35, 36 | 87–142 | 56 | 0 |

For the 85-value winner, $|S_3|=101$ and $|S_4|=148$. Its entire unrestricted spectrum is $[162,163]\cup[165,249]$. Its longest run using a new maximum has only 21 values, $[229,249]$. For the right-extension winner, $|S_3|=64$ and $|S_4|=78$, and $[87,142]$ is its entire right-extension spectrum. The ranking uses the input coordinates and orientation. Reflection preserves the unrestricted spectrum but interchanges the right and left insertion conditions. The table ranks within the specified finite pool. [All 303 profiles, including every maximal run](data/parent_profiles.csv)

## Which shapes persist?

The unrestricted winner has 53 disjoint intervals of triple sums and 51 of four-fold sums. Repeating its normalized ten-point pattern with period 86 and taking the first $n$ points gives longest unrestricted runs of lengths 85, 47, 39, 76, 78 at $n=10,11,12,20,30$, respectively. Even the first extension loses the 85-value run. This tests one natural extrapolation of that parent.

The right-extension winner gives a different outcome. Translate it by $-2$ and lengthen its middle block $[18,20]$, shifting the five points to its right by the same amount. For every $n\ge24$ the resulting $n$-point parent has **exact** right-extension spectrum $[4n+50,7n+84]$. For instance, $n=20$ still has a gap at 207, while $n=24$ gives the entire interval $[146,252]$. The proof uses a long initial interval in the triple sums, even though both sumsets have gaps near their upper ends. [Proof and small-size exceptions](families.md#lengthening-the-observed-parent)

An interval with three negative points furnishes a simpler design principle. At $n=10$ the single parent $\{-38,-17,-6,0,1,2,3,4,5,6\}$ realizes $[84,145]$ by right extensions alone, containing the sample winner's $[87,142]$. Moving its three negative points from the consecutive starting configuration gives a family whose right-extension intervals overlap. For every $k\ge11$, the resulting $k$-element sets realize **every** four-fold cardinality from $4k-15$ through $26k-141$. The upper-range construction overlaps this interval and extends it to the structural maximum $32k-192$. [Lower range](families.md#three-negative-points) · [Upper range](spectrum.md#realizing-each-deficit-from-zero-to-seven)

## Reproduction and scope

The project pins Lean and Mathlib to `v4.36.0`. Lake resolves the dependencies in `lake-manifest.json`. The first command downloads cached Mathlib build artifacts for the imports used by this project.

```bash
mapfile -t imports < <(rg --no-filename -o 'Mathlib\.[A-Za-z0-9_.]+' Fourfold -g '*.lean' | sort -u)
lake exe cache get "${imports[@]}"
for part in Fourfold/Certificates/SmallBlockPart*.lean; do
  lake build "$part" || exit 1
done
for r in {1..17}; do
  lake build "Fourfold.Certificates.SmallBlockRows$r" || exit 1
done
lake build
while IFS= read -r source; do
  module=${source%.lean}
  lake env leanchecker -v "${module//\//.}" || exit 1
done < <(rg --files Fourfold -g '*.lean' | sort)
printf 'import Fourfold\n#print axioms Fourfold.consecutive_spectrum_exact\n' | lake env lean --stdin
python3 analyze.py
python3 check_outliers.py
python3 check_short_blocks.py
python3 check_short_blocks.py --extended
python3 check_deficits.py
```

Building the certificate modules in sequence limits peak memory. The checker loop replays each module in its own process. The complete theorem uses `propext`, `Classical.choice`, and `Quot.sound`. Lean checks 856 short-block layers and 483 pure fourth-order deficit profiles. `python3 Fourfold/Certificates/SmallBlockGenerate.py --write {1..17}` regenerates the short-block witness data. The Python scripts use only the standard library. The two short-block runs independently check 505 rows, and `check_deficits.py` checks the deficit profiles and coverage for every tag budget from 17 through 2047. `check_outliers.py` independently enumerates four-element subsets for selected examples of the paper-only linear condition, including cases with two active groups. `analyze.py` checks each saved certificate by direct enumeration, compares the recomputed parent profiles with the committed CSV, and checks selected sizes of the lengthened parent, the lower-range construction, and the tunable upper-range construction. `python3 analyze.py --write` regenerates the CSV. For each parent, put $X=S_4(A)$ and $Y=S_3(A)$. The multiplicity of $u$ among the differences $x-y$, with $(x,y)\in X\times Y$, equals $|X\cap(u+Y)|$. Thus a legal $u$ realizes $|X|+|Y|$ minus that multiplicity. Outside the finite difference set the multiplicity is zero, and one sufficiently large $u$ covers this case in both insertion modes. The script additionally enumerates four-element subsets of an extended set for every reported parent, size, and mode. This accounts for all integer insertions without a cutoff on $u$.

The source witness table is copied byte for byte from Git blob `1d4c5393ae05fc1716190ee3b8e7ca0fa0fe5a07` of the original project. The 302-row table preserves the earlier experiment. Each row starts with $h,k,|S_h|$, followed by the set elements. The Lean definitions and parts of the elementary interval and lower-bound proofs build on the earlier triple-sum project. AI assisted with the research, formalization, verification, and writing. [Source table](data/source_witnesses.txt) · [Upstream license](data/LICENSE) · [302 certificates](data/k11_fourfold.txt) · [Original project](https://github.com/oluceps/restricted-triple-sumset-spectrum-over-z)

## Palomar verification

The independent Challenge states the exact spectrum with a prescribed consecutive block and the two consequences for the full spectrum. Comparator checks their matching proofs in `Fourfold.ExactSpectrum` using Lean and NanoDa. The three deliberate `sorry` placeholders in the Challenge mark the statements to compare. Run the toolchain's Comparator after building the certificate modules above, with Bubblewrap available and dependency checkouts inside the project's `.lake` directory.

```bash
lake env lake comparator
```

The project uses the Apache-2.0 license. The metadata records mathematical sources, the role of automation, and the scope of the Lean proofs. [Challenge](Challenge.lean) · [Comparator configuration](comparator.json) · [Formalization metadata](formalization.yaml) · [License](LICENSE)

## Prior work

Nathanson’s Problem 5 asks which restricted sumset sizes occur without a consecutive-block condition. Bhanja and Pandey studied an interval and one extra point. In the sharpness example for Wang’s Theorem 1.8, the sets $[0,k-2]\cup\{L\}$ with $k-1\le L\le4k-16$ already realize every four-fold size from $4k-15$ through $7k-30$. Those witnesses contain $k-1$ consecutive integers. [Nathanson, Problem 5](https://arxiv.org/html/2411.02365v5#Thmproblem5) · [Bhanja–Pandey, zbMATH](https://api.zbmath.org/v1/document/7056019) · [Wang, Theorem 1.8](https://arxiv.org/html/2610.25073v1#Thmthm8)

The Knowledge Sense preprint gives the full unrestricted four-fold interval for $k\ge8^{80}$. Its proof uses separated profiles and relation blocks, and its fixed-block construction yields structured intervals in a large-size regime. The present proof determines the exact spectrum for every prescribed block length at every $k\ge4$. A targeted check of public sources on 29 November 2026 found no earlier statement of either this full structured theorem or its unrestricted corollary at all sizes. [Pinned preprint, §4](https://github.com/KnowledgeSense/math/blob/b95a52a54597e8b01c1a28486f2a9b29a3a54c58/preprints/Ordinary-and-Restricted-Sumset-Sizes-Beyond-a-Polynomial-Threshold-October-12-2026/article.pdf)
