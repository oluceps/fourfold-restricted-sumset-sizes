# One-point extensions of the 302 four-fold witnesses

[简体中文](README.zh.md)

For a finite integer set $A$, let $S_j(A)$ be its set of sums of $j$ distinct elements. Starting from 303 ten-element parents, the original search retained one eleven-element witness for each four-fold cardinality from 29 to 330. This analysis recovers the parent of every saved witness, enumerates the full extension spectrum of every parent, and tests which features persist as the parent size grows.

The strongest parent in the sample realizes 85 consecutive values. Requiring the added point to be the new maximum changes the winner. Its consecutive block gives an explicit family for every parent size $n\ge24$. A second construction, an interval with three negative points, improves the best single-parent right-extension run at $n=10$ and yields a uniform lower portion of the four-fold spectrum for every child size $k\ge11$. [Parametric constructions and proofs](families.md)

## Which parents contribute the longest runs?

All 302 saved sets have exactly one ten-point subset in the input pool. They use 28 of the 303 parents. The largest contribution to the saved file is 50 consecutive targets, $256,\ldots,305$, from $\{-310,-182,6,38,77,120,151,163,170,347\}$. The other two most frequently used parents account for 47 targets each. Keeping a single witness per target obscures other parents that realize the same values.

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

An interval with three negative points furnishes a simpler design principle. At $n=10$ the single parent $\{-38,-17,-6,0,1,2,3,4,5,6\}$ realizes $[84,145]$ by right extensions alone, containing the sample winner's $[87,142]$. Moving its three negative points from the consecutive starting configuration gives a family whose right-extension intervals overlap. For every $k\ge11$, the resulting $k$-element sets realize **every** four-fold cardinality from $4k-15$ through $26k-141$. This lower portion grows linearly with $k$; the full upper endpoint is $\binom{k}{4}$. The proof proceeds separately for each $k$ and does not establish closure of the eleven-point witnesses under further extensions. [Proof of the uniform interval](families.md#three-negative-points)

## Reproduction and scope

```bash
python3 analyze.py
```

The script needs only Python's standard library. It checks each saved certificate by direct enumeration, compares the recomputed parent profiles with the committed CSV, and checks selected sizes against the two parametric constructions. `python3 analyze.py --write` regenerates the CSV. For each parent, put $X=S_4(A)$ and $Y=S_3(A)$. The multiplicity of $u$ among the differences $x-y$, with $(x,y)\in X\times Y$, equals $|X\cap(u+Y)|$. Thus a legal $u$ realizes $|X|+|Y|$ minus that multiplicity. Outside the finite difference set the multiplicity is zero, and one sufficiently large $u$ covers this case in both insertion modes. The script additionally enumerates four-element subsets of an extended set for every reported parent, size, and mode. This accounts for all integer insertions without a cutoff on $u$.

The source witness table is copied byte for byte from Git blob `1d4c5393ae05fc1716190ee3b8e7ca0fa0fe5a07` of the original project. The 302-row table preserves the earlier experiment. Each row starts with $h,k,|S_h|$, followed by the set elements. The general statements here have paper proofs and finite consistency checks. The original Lean theorem concerns triples. AI assisted with this analysis and its proofs. [Source table](data/source_witnesses.txt) · [Upstream license](data/LICENSE) · [302 certificates](data/k11_fourfold.txt) · [Original project](https://github.com/oluceps/restricted-triple-sumset-spectrum-over-z)

The Knowledge Sense preprint also treats intervals of small and large four-fold cardinalities, with explicit hypotheses in Propositions 4.7 and 4.11. This investigation measures what the specified parents and constructions achieve. Priority or optimality among four-fold constructions has not been established. [Preprint, §4](https://github.com/KnowledgeSense/math/blob/b95a52a54597e8b01c1a28486f2a9b29a3a54c58/preprints/Ordinary-and-Restricted-Sumset-Sizes-Beyond-a-Polynomial-Threshold-October-12-2026/article.pdf)
