# The four-fold spectrum with a variable number of points outside an interval

These long-block constructions supply starting cases for the exact spectrum at every block length. [Complete theorem](thresholds.md)

Let $k=m+r$, where a $k$-element set of integers must contain a prescribed block of $m$ consecutive integers. Write $S_j(A)$ for the set of sums of $j$ distinct elements. Define

$$
U_r(m)=4m-15+r(3m-8)+\binom r2(2m-3)+\binom r3m+\binom r4.
$$

For $r\ge5$ and $m\ge\binom r2+3$, the spectrum is exactly $[4k-15,U_r(m)]\cap\mathbb Z$. For $r=4$ the same formula holds for $m\ge7$. The lower bound holds for all sets. For the upper bound, group four-element subsets by the subset of outside points used. Selecting $i$ outside points leaves a translate of $S_{4-i}([0,m-1])$. Summing these cardinalities gives $U_r(m)$. Separating all outside points attains the maximum. The content of the theorem is realization of every intermediate size with the same block. [Lean theorem](Fourfold/Outliers.lean) · [Four-point base case](spectrum.md)

## Induction on the number of outside points

Keep $k$ fixed. The induction hypothesis with $r-1$ outside points supplies the interval up to $U_{r-1}(m+1)$, since a block of length $m+1$ contains a block of length $m$. Write $q=r-1$ and $B_v=[0,m-1]\cup\{v\}$, with $m\le v\le4m-9$. If $q$ additional points are sufficiently separated, their four-fold count is

$$
T_q(v)=|S_4(B_v)|+q|S_3(B_v)|+\binom q2|S_2(B_v)|+\binom q3|B_v|+\binom q4.
$$

At $v=m$ this equals $U_q(m+1)$. At $v=4m-9$ the old interval sums and the sums using $v$ are disjoint at each order two through four, giving $U_{q+1}(m)$ by Pascal's identity. Each of the three changing cardinalities increases by at most one per unit shift of $v$ because it counts a union of two intervals. Thus the step is at most $D=1+q+\binom q2=1+\binom r2$. For any target between the endpoints, taking the first $v$ whose count reaches the target leaves a deficit $d\in[0,D-1]$. [Weighted counts and intermediate values](Fourfold/Weighted.lean)

Put $H=v+m-1$ and $s=H-2-d$. Adjoin $x,3x,4x+s$ to $B_v$, with $x=100(4m+1)$. The only overlapping rows at order four have shifts $4x$ and $4x+s$. Their intersection after subtracting $4x$ is $S_2(B_v)\cap(s+S_3(B_v))=[H+1-d,H]$, of size $d$. Indeed $[v,H]\subseteq S_2(B_v)$ and $[3,d+2]\subseteq S_3(B_v)$ for $1\le d\le m-3$, and the respective maximum and minimum are $H$ and $3$. At $d=0$ the intersection is empty. At order three the competing rows use $B_v$ and $s+S_2(B_v)$. The hypothesis $d\le m-3$ gives $s\ge v$, so they are disjoint. At order two $s>0$ separates them. [Order-by-order collision proof](Fourfold/TagProfile.lean)

Adjoin the remaining $q-3$ points one at a time, each larger than the sum of all current nonnegative elements. For any order $j$, sums using the new point are disjoint from sums omitting it. After $b$ insertions, the count is $\sum_{i=0}^j\binom bi|S_{j-i}|$ of the base set. Only the order-four count has a deficit, and its coefficient at order four stays one. Hence the final size is exactly $T_q(v)-d$. The bound on $m$ guarantees that every deficit through $D-1$ is available. This completes the induction. [Simultaneous padding lemma](Fourfold/Padding.lean)

## What the theorem says about the shape of witnesses

Fix $k$ and a target $t$. Among all its witnesses, ask for the largest number of consecutive integers that a witness can contain. Whenever the hypotheses above hold and $U_{r-1}(m+1)<t\le U_r(m)$, the answer is exactly $m$. Existence follows from the theorem; grouping by the outside subset rules out a block of length $m+1$ starting at any integer. For example, every target from **34,683 through 42,557** has a 100-point witness with 87 consecutive points, while none has a 100-point witness containing 88 consecutive points. [Lean extremal statement](Fourfold/Outliers.lean)

Taking $r=\lfloor\sqrt{k}\rfloor$ gives witnesses with $k-O(\sqrt{k})$ consecutive points. The leading term of $U_r(k-r)$ is $k^{5/2}/6$. Thus an almost full consecutive block realizes a gap-free initial range of order $k^{5/2}$. A separate corollary in Lean gives a uniform lower estimate for the endpoint. [Dense-block corollary](Fourfold/DenseCorollary.lean)

For unrestricted witnesses, the Knowledge Sense preprint already claims a quartic initial range for sufficiently large $k$, with witnesses containing about half their points in a consecutive block. Its Theorem 1.1 claims the full unrestricted interval above a larger threshold. The distinction is the prescribed block length and the sharp cap for that budget. A targeted check of public sources on 29 November 2026 found the interval-plus-one-point case, results for sets close to the minimal sumset size, and these large-$k$ constructions. It did not locate an earlier theorem with the variable-$r$ structured statement above. [Wang, Theorem 1.8](https://arxiv.org/html/2610.25073v1#Thmthm8) · [Bhanja–Pandey](https://zbmath.org/7056019) · [Manna–Mohan–Pandey](https://arxiv.org/html/2505.07415v1#S1) · [Knowledge Sense, §4](https://github.com/KnowledgeSense/math/blob/b95a52a54597e8b01c1a28486f2a9b29a3a54c58/preprints/Ordinary-and-Restricted-Sumset-Sizes-Beyond-a-Polynomial-Threshold-October-12-2026/article.pdf)

## A linear sufficient condition on the block length (paper proof)

The same exact interval holds for $r\ge5$ and $m\ge3r+6$. This condition improves the quadratic condition for $r\ge8$. This section gives a paper proof. The Lean theorem above uses the single adjustable overlap and the quadratic condition.

Keep the induction, the baseline $T_q(v)$ and the jump bound $D$. Write $g=\lfloor q/4\rfloor$ and $r=4g+a$ with $1\le a\le4$. A group of four added points will supply its own deficit. Select at most $g$ **distinct** positive integers $d_i$ from $[1,m-2]$ with total $d$. For any $j\le g$, the sums of $j$ distinct members of $[1,m-2]$ fill the interval from $\binom{j+1}{2}$ to $j(m-2)-\binom j2$. The intervals for consecutive $j$ touch or overlap since $m-2\ge g$. Including the empty sum, all deficits through $g(m-2)-\binom g2$ are available. At $m=3r+6$ twice the excess of this endpoint over $\binom r2$ is $7g^2+(13-2a)g-a(a-1)\ge7g^2+5g-12\ge0$. Larger $m$ only increases the endpoint.

Assign those positive deficits to distinct groups. In an active group put $s_i=H-d_i$, so $s_i>v$. In the other groups use distinct shifts $s_i>H$. Every shift is positive and the shifts of different groups are distinct. Use four points

$$
10X_i,\quad 11X_i,\quad 13X_i,\quad 14X_i+s_i
$$

in each group. Give each leftover point its own scale with coefficient one. Explicitly, use a separate $X_i=L64^i$ for each group or leftover, starting at $i=0$, where $L>4\max(v,s_1,\ldots,s_g)$. The nonnegative remainder of any four-sum is less than $L$, and each digit in the base-64 quotient is at most $48$. Hence different vectors of group digits always give disjoint rows.

Within one group the pair coefficients are $21,23,24,24,25,27$. The singleton coefficients are $10,11,13,14$, the triple coefficients are $34,35,37,38$, and the empty and full coefficients are $0,48$. The sole ambiguity is $10+14=11+13$. For a fixed digit vector, degree four permits only these possibilities.

- With exactly one ambiguous group and no other added point, the two rows reduce to $S_2(B_v)$ and $s_i+S_2(B_v)$. Their overlap has size $d_i$ in an active group, since $[1,d_i]\subseteq S_2(B_v)$, $[H+1-d_i,H]\subseteq S_2(B_v)$ and these are the extremal positions. An inactive group gives no overlap.
- With exactly one ambiguous group and any other added point, the residual sets are translates of $B_v$ or of $\{0\}$. The shift $s_i>v$ separates the alternatives.
- Two ambiguous groups use all four points. Their four possible remainders are $0,s_i,s_j,s_i+s_j$. Positivity and distinctness make all four different. Without an ambiguous group there is only one row.

Thus the total deficit is the sum of the active deficits and the resulting size is $T_q(v)-d$. The induction hypothesis at $(r-1,m+1)$ follows from $m\ge3r+6$ or the four-outlier base case. This proves the linear condition.

For $k\ge26$, choosing $r=\lfloor(k-6)/4\rfloor$ keeps at least $3k/4$ consecutive points. At this density the ratio $U_r(k-r)/\binom{k}{4}$ tends to $13/256$. This gives a positive fraction of all possible sizes with a prescribed block and determines the entire spectrum within the class. The complete theorem gives the sharp spectrum for shorter blocks as well. [All block lengths](thresholds.md)
