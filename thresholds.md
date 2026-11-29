# The exact four-fold spectrum for every consecutive block length

For a finite integer set $A$, write $S_j(A)$ for the set of sums of $j$ distinct elements, with $S_0(A)=\{0\}$. Let $I_m=[0,m-1]\cap\mathbb Z$, let $m\ge1$ and $r\ge0$, and put $k=m+r\ge4$. Define

$$
U_r(m)=\sum_{j=0}^{\min(4,m)}\binom{r}{4-j}\bigl(j(m-j)+1\bigr).
$$

**Theorem.** The sizes of $S_4(A)$ among all $k$-element integer sets $A$ containing $I_m$ are exactly $[4k-15,U_r(m)]\cap\mathbb Z$. Translation gives the same result for a prescribed block starting at any integer.

In particular, every positive block length works for each $r$, subject to $k\ge4$. For $m\le3$, every $j$-subset of $I_m$ has a distinct sum at its order, so $U_r(m)=\binom{k}{4}$. The case $m=3$ therefore gives the full unrestricted four-fold spectrum for every $k\ge4$, with witnesses containing $[0,2]$. For $m\ge4$, the expression for $U_r(m)$ is the polynomial in the earlier formulation. [Earlier formulation](outliers.md)

The lower bound is the usual restricted-sumset bound and the consecutive $k$-point set attains it. For the upper bound, fix the subset of points outside $I_m$ used in a four-sum. If $j$ points remain to be chosen inside $I_m$, the corresponding sums form a translate of $S_j(I_m)$, of size $j(m-j)+1$ for $0\le j\le m$. For these interval counts, increasing a chosen index by one whenever it can move right produces every integer between the minimum and maximum. Summing the sizes of the translates gives the cap. [Lean lower bound](Fourfold/Bounds.lean) · [Lean interval counts](Fourfold/Basic.lean)

## Combining sets with exact deficits

Write $F_A(z)=\sum_{j=0}^4 |S_j(A)|z^j$ and work modulo $z^5$. An $n$-point set with a **pure fourth-order deficit** $d$ has profile $(1+z)^n-dz^4$.

For two finite integer sets $A$ and $B$, keep $A$ fixed and replace each $b\in B$ by $M(b+N)$, with $M>\sum_{a\in A}|a|$ and $N>\sum_{b\in B}|b|$. The copy is disjoint from $A$. A sum using $i$ points of the copy has the form $M(Ni+\sigma_B)+\sigma_A$. For two such sums to be equal, the difference of their $A$-subsums must be a multiple of $M$ and has absolute value less than $M$. Then the difference of the $B$-subsums must be a multiple of $N$ and has absolute value less than $N$. Thus equality is equivalent to having the same $i$ and the same two subsums. The new profile is exactly $F_AF_B$. In particular, multiplying two pure-deficit profiles adds the deficits and one can pad freely with singleton sets. Adjoining a pure deficit $d$ on $q$ points to a fixed $A$ gives the coefficient of $z^4$ in $F_A(1+z)^q$ minus $d$. [Lean separated union](Fourfold/SeparatedUnion.lean) · [Lean deficit transport](Fourfold/Deficit.lean) · [Tagged union precedent, Knowledge Sense, Lemma 2.3](https://github.com/KnowledgeSense/math/blob/b95a52a54597e8b01c1a28486f2a9b29a3a54c58/preprints/Ordinary-and-Restricted-Sumset-Sizes-Beyond-a-Polynomial-Threshold-October-12-2026/article.pdf)

**Deficit lemma.** For every $q\ge17$ and $0\le d\le\binom{q+1}{2}$ there is a $q$-point integer set with pure fourth-order deficit $d$.

### The finite part of the deficit lemma

The certificate lists 481 small sets and two larger sets with their exact deficits. The verifier recomputes all five restricted-sumset counts for every set. It enumerates subsets for the small sets and uses the exact descending subset-sum recurrence for the larger sets. The data were found using affine images and subsets of Bose–Chowla sets. The verifier needs only the integer points listed in the certificate. [Data](data/fourth_deficits.txt) · [Verifier](check_deficits.py)

With at most $q\le60$ slots, start at deficit zero and use the small sets to form sums of deficits with total cost at most $q$, where a set costs its cardinality. If $R_q$ is the set of deficits reached, it includes $R_{q-1}$ and each translate $d+R_{q-n}$ for a verified $n$-point set with deficit $d$ and $n\le q$. The verifier checks the required ranges through $q=60$ and obtains the interval through 13,856 at $q=60$. For larger $q$, keep a verified prefix interval $[0,P_q]$. If a listed set on $n$ points has deficit $d\le P_{q-n}+1$, its translates fill through $d+P_{q-n}$ together with the interval $[0,P_{q-n}]$. This interval recurrence verifies $P_q\ge\binom{q+1}{2}$ at every budget $61\le q<2048$. Each use of a set can be separated from all earlier copies, so the arithmetic checks give actual witnesses. [Finite recurrence](check_deficits.py)

### The part for $q\ge2048$

For a positive integer $h$, take two points $e_i$ and $e_i+w+i\eta$ for each $0\le i<h$, where the $e_i$, $w$, and $\eta$ are separate integer coordinate vectors. The $e_i$ coordinates record the number of points taken from each row. Rows used twice contribute their shifted point automatically, so the $w$ coordinate determines how many rows used once contribute their shifted point. If there are at most three rows used once, each subset of a given size of their indices has a distinct sum. With four such rows, a collision is possible only when two shifted points are used. For $b_1<b_2<b_3<b_4$, the only possible equality of different pair sums is $b_1+b_4=b_2+b_3$, producing one collision. Encoding the coordinates in a radix greater than $4h$ preserves the counts in the integers.

Let $E(h)$ be the pure fourth-order deficit of this $2h$-point set. To count the new collisions when row $h$ is added, write $b_4=h$ and $j=h-b_3$. The relation forces $b_2=b_1+j$, so $0\le b_1<h-2j$. Summing over $j\ge1$ gives

$$
E(h+1)-E(h)=\sum_{j\ge1}\max(h-2j,0)=\left\lfloor\frac{(h-1)^2}{4}\right\rfloor.
$$

Consequently $E(h)=\sum_{j=0}^{h-2}\lfloor j^2/4\rfloor\ge(h-3)^3/12$ for $h\ge3$. For the inequality, use $\lfloor j^2/4\rfloor\ge(j-1)^2/4$ for $j\ge1$ and the sum of squares formula.

Put $r=q+1$, $x=r^{1/3}$, and $h=\lceil 2x^2\rceil+3$. Then $E(h)\ge2r^2/3\ge\binom r2$. Choose the largest $1\le i\le h$ with $E(i)\le d$. The remaining deficit $e=d-E(i)$ is zero if $i=h$. Otherwise it is smaller than the next step, which is at most $h^2/4$.

A relation block on $4u$ points supplies the pure deficit $\binom u2$. Take three separate coordinate vectors $e_{i,1},e_{i,2},e_{i,3}$ for each of the $u$ rows, and a common coordinate vector $w$. The four points in row $i$ are those three vectors and $e_{i,1}+e_{i,2}+e_{i,3}+w$. The local coordinates determine all choices except when they are all ones. That pattern can come from the fourth point alone or from the first three together. The common coordinate fixes how many ambiguous rows use their singleton. A collision through order four requires exactly two ambiguous rows with one singleton and one triple. This uses four points, and each unordered pair of rows gives exactly one collision. Base-five encoding preserves the counts since every coordinate sum through order four is at most four. [Knowledge Sense, Definition 4.1 and Lemmas 4.2–4.4](https://github.com/KnowledgeSense/math/blob/b95a52a54597e8b01c1a28486f2a9b29a3a54c58/preprints/Ordinary-and-Restricted-Sumset-Sizes-Beyond-a-Polynomial-Threshold-October-12-2026/article.pdf)

Use the largest triangular number $\binom u2\le e$, then the largest $\binom v2$ the remainder permits, then unit deficits from eight-point blocks. Zero terms require no points. The first remainder is less than $u$ and the second is less than $v$ whenever the respective triangular term is positive. Since $e\le h^2/4$, we have $u\le3h/4+1$ by $(u-1)^2\le2e$. The first remainder is then at most $3h/4+1$, so $v\le(3/2)\sqrt h+1$ for $h\ge3$. The cost including the $2i$ points is at most

$$
2h+4u+12v\le5h+18\sqrt h+16\le10x^2+27x+36\le r-1=q.
$$

Here $h\le2x^2+4$, $\sqrt h\le3x/2$, and $x\ge25/2$ since $q\ge2048$. The last inequality follows from $10+27/x+37/x^2\le10+54/25+148/625<25/2$. Pad the leftover slots with separated singletons. This completes the deficit lemma.

## From deficits to the complete spectrum

For $m\ge4$, consider $B_v=I_m\cup\{v\}$ with $m\le v\le4m-9$. Let $T_q(v)$ be the coefficient of $z^4$ in $F_{B_v}(z)(1+z)^q$, with $q=r-1$. Its endpoints are $U_q(m+1)$ and $U_{q+1}(m)$. At the first endpoint $v$ completes the block. At the second the rows omitting and using $v$ are disjoint through order four. The only varying restricted counts of $B_v$ are at orders two, three, and four. Each is a union of an interval and a translated interval and increases by at most one per unit shift. Thus the step of $T_q$ is at most $1+q+\binom q2=1+\binom{q+1}{2}$. Taking the first $v$ with $T_q(v)\ge t$ gives a deficit at most $\binom{q+1}{2}$ for each target $U_q(m+1)<t\le U_{q+1}(m)$. The deficit lemma supplies an extension of $B_v$ with exactly this count as soon as $r\ge18$. [Lean weighted bridge](Fourfold/Weighted.lean)

For $m=3$ use the four-point set $B=\{0,1,2,4\}$, whose restricted sums are all distinct at every order. The cap $U_{q+1}(3)$ is $\binom{k}{4}$, and $U_q(4)=\binom{k}{4}-\binom q2$ because $[0,3]$ has exactly one pair collision and none at its other orders. The deficit lemma bridges this interval with $q=r-1$ extra points. Induction on $r$ at fixed $k$ now works for all $m\ge3$ once the cases $r\le17$ are supplied. Witnesses at or below the previous cap have an $(m+1)$-point block and hence an $m$-point block. For $m=1,2$, use the witnesses for $m=3$ at the same $k$, since all three caps are equal.

### Starting cases

For $r=4,\ldots,17$, the finite verifier covers every block length below the earlier quadratic or linear sufficient bound. The ranges include lengths one through three. This part checks 6,016,922 targets over 483 rows. The earlier results cover all larger lengths for these budgets. [Finite certificates](data/short_blocks.txt) · [Extended finite certificates](data/short_blocks_extended.txt) · [Verifier](check_short_blocks.py) · [Long-block proof](outliers.md)

For $r=0$ the block itself suffices. The verifier checks $0\le r\le3$, $m\le7$ and $m+r\ge4$. For $m\ge8$ and $r=1$ the moving point already covers the interval since its step is at most one. For $r=2,3$ use the same weighted bridge and induct on $r$. Its deficits satisfy $d\le\binom r2\le3$. In addition to $v$, put $w=v+3m-8-d$ into the set. The two four-sum rows have intersection $[v+3m-5-d,v+3m-6]$, of size $d$. These endpoints follow from the maximum $v+3m-6$ of $S_4(B_v)$ and the minimum $3$ of $S_3(B_v)$, and the necessary short intervals occur at those ends. At order three, the old maximum is $v+2m-3$ and the new minimum is $w+1$, which is larger because $d\le m-5$. At order two the new minimum $w$ exceeds the old maximum $v+m-1$. The singleton count grows by one as well. Add $r-2$ points freely, preserving the fourth-order deficit. [Verifier for the smallest cases](check_short_blocks.py)

## Scope and prior work

For a given $k$ and attainable size $t$, the largest consecutive block that any witness can contain is the largest $m\in[1,k]$ with $t\le U_{k-m}(m)$. The cap decides necessity and the theorem gives a witness at the largest allowed $m$. For $k\ge6$ and $t=\binom{k}{4}$ this largest length is three. The exact answers at all block lengths also settle the existence part of Nathanson's unrestricted spectrum question over the integers at order four for every $k\ge4$. The Knowledge Sense preprint gives the unrestricted interval for $k\ge8^{80}$ and its construction implies prescribed-block intervals in a large-$k$ regime. The relation blocks and multiplication of separated profiles come from that work. The finite deficit certification and induction here give the spectrum for every prescribed block at every size. The literature search on 29 November 2026 found no earlier theorem with these quantifiers. [Nathanson, Problems 1 and 5](https://arxiv.org/html/2411.02365v5#Thmproblem5) · [Knowledge Sense, Theorem 1.1 and Section 4](https://github.com/KnowledgeSense/math/blob/b95a52a54597e8b01c1a28486f2a9b29a3a54c58/preprints/Ordinary-and-Restricted-Sumset-Sizes-Beyond-a-Polynomial-Threshold-October-12-2026/article.pdf)

The separated-union identities, the deficit transport and the transfer from starting cases and pure deficits to the spectrum are verified in Lean. The large-budget deficit construction is the paper argument above. Python independently verifies the finite starting cases and the finite part of the deficit lemma with exact integer arithmetic. The combined theorem uses all three components. AI assisted with finding the certificates, developing and reviewing the proof, and Lean formalization. [Lean transfer](Fourfold/Threshold.lean) · [Reproduction commands](README.md#reproduction-and-scope)
