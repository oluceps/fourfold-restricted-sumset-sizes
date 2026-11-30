#import "@preview/arkheion:0.1.3": arkheion

#show: arkheion.with(
  title: "Sizes of four-fold restricted sumsets of integers",
  custom-authors: pad(top: 0.6em, align(center)[
    *Secia Y. Ng* #link("https://orcid.org/0009-0006-9008-1888")[#box(height: 0.75em, baseline: 0.05em, image("orcid.svg"))]
  ]),
  abstract: [
    For a finite set $A$ of integers, let $S_4 (A)$ be its 4-fold restricted sumset, the set of sums of four distinct elements of $A$. We prove that for every $k >= 4$ the sizes $abs(S_4 (A))$ of $k$-element sets $A subset ZZ$ are exactly the integers from $4k - 15$ to $binom(k, 4)$. This answers the existence question in Nathanson's Problem 5 for sums of four distinct elements at every set size. Previously this was established for $k <= 10$ in the author's earlier preprint and claimed for $k >= 8^80$. More precisely, for every $m >= 1$ we determine the sizes for $k$-element sets that contain a prescribed block of $m$ consecutive integers: they fill the interval from $4k - 15$ to an explicit cap, obtained by grouping the sums according to the points used outside the block. Together with known results for fewer summands, this gives $hat(cal(R)) (h, k) = [h(k - h) + 1, binom(k, h)]$ whenever $min(h, k - h) <= 4$. The construction moves one point next to the block and then removes a prescribed number of four-fold sums, using sets whose only coincidences occur among sums of four elements. An induction at fixed $k$ reduces the problem to 856 finite cases, 822 of which require witnesses; these are certified by computer. The proofs of the two main theorems, including all finite certificates, are formalized in Lean 4 with Mathlib and checked by the Lean kernel.
  ],
  keywords: ("restricted sumset", "sumset sizes", "sums of distinct elements", "Nathanson's problem", "Lean 4", "formal verification"),
  date: "30 November 2026",
)
#show link: underline
#set math.equation(numbering: none)
#set text(hyphenate: true)

// Theorem-like environments share one counter.
#show figure.where(kind: "thm"): it => block(width: 100%, above: 1.2em, below: 1.2em, breakable: true, {
  set align(left)
  set par(justify: true)
  strong[#it.supplement #it.counter.display(it.numbering)]
  if it.caption != none [ (#it.caption.body)]
  [. ]
  it.body
})
#let mkenv(supplement, italic: true) = (body, name: none) => figure(
  kind: "thm",
  supplement: supplement,
  numbering: "1",
  outlined: false,
  caption: name,
  if italic { emph(body) } else { body },
)
#let theorem = mkenv([Theorem])
#let lemma = mkenv([Lemma])
#let proposition = mkenv([Proposition])
#let corollary = mkenv([Corollary])
#let definition = mkenv([Definition], italic: false)
#let remark = mkenv([Remark], italic: false)
#let example = mkenv([Example], italic: false)
#let proof(body, of: none) = block(width: 100%, above: 0.9em, below: 1.2em)[
  #if of == none [_Proof._] else [_Proof of #ref(of)._] #body #h(1fr) #sym.square.stroked
]
#let Rh = $hat(cal(R))$
#let Bk = $cal(B)$

#align(center, text(size: 9pt)[_2020 Mathematics Subject Classification._ Primary 11B13; Secondary 11B75.])

= Introduction <sec-intro>

For a finite set $A subset ZZ$ and an integer $j >= 0$, let
$ S_j (A) = lr(\{ sum_(u in U) u mid(|) U subset.eq A, thick abs(U) = j \}) $
be the _$j$-fold restricted sumset_ of $A$, the set of sums of $j$ distinct elements of $A$. It is also written $j^and A$. Thus $S_0 (A) = \{0\}$, and $S_j (A)$ is empty for $j > abs(A)$. Following Nathanson @nathanson2025problems we write
$ #Rh (h, k) = lr(\{ abs(S_h (A)) mid(|) A subset ZZ, thick abs(A) = k \}) $
for the set of possible sizes. For integers $a$ and $b$, $[a, b]$ denotes the set of integers $n$ with $a <= n <= b$. It is empty if $a > b$.

For $0 <= h <= k$, every $k$-element set $A subset ZZ$ satisfies
$ h(k - h) + 1 <= abs(S_h (A)) <= binom(k, h), $
and both bounds are attained @nathanson2025problems[Theorems 1 and 2]: the lower one by arithmetic progressions and the upper one by sets whose $h$-element subsets have distinct sums. The question is which values between the two bounds occur. For sums of four distinct elements, all of them do.

#theorem(name: [Main theorem])[
  For every integer $k >= 4$,
  $ #Rh (4, k) = [4k - 15, binom(k, 4)]. $
] <thm-main>

For instance, for $k = 11$ each of the $302$ integers from $29$ to $330$ is the number of four-fold sums of some eleven-element set of integers.

== Background

Nathanson posed the problem of determining the sets $#Rh (h, k)$ @nathanson2025problems[Problem 1], together with a more specific existence question @nathanson2025problems[Problem 5]: if $G$ is an ordered abelian group or a group of unbounded exponent, $3 <= h <= k$ and $h(k - h) + 1 <= t <= binom(k, h)$, is there a set $A subset.eq G$ with $abs(A) = k$ and $abs(S_h (A)) = t$? He also asked whether this decision problem is NP-complete. His survey @nathanson2026dei places these questions among other problems on sumset sizes.

The cases $h <= 1$ are trivial, and Nathanson proved $#Rh (2, k) = [2k - 3, binom(k, 2)]$ @nathanson2025problems[Theorem 6]. Taking complements gives $#Rh (k - h, k) = #Rh (h, k)$ (@lem-complement). In an earlier preprint the author proved $#Rh (3, k) = [3k - 8, binom(k, 3)]$ for every $k >= 3$, with a Lean formalization, and determined $#Rh (4, k)$ for $k <= 10$, using explicit witnesses for $k = 8, 9, 10$ @ng2026triple. That paper listed the determination of $#Rh (4, k)$ for all $k$ as an open problem, which @thm-main settles.

An AI-assisted preprint of Knowledge Sense claims $#Rh (h, k) = [h(k - h) + 1, binom(k, h)]$ for all $h >= 2$ and $k >= (2h)^80$ @knowledgesense2026[Theorem 1.1], so for $h = 4$ in the range $k >= 8^80$. Its repository also contains a Lean development of that theorem, whose source we inspected but did not rebuild. The method follows Rajagopal's strategy for ordinary sumsets @rajagopal2026[§4]: a dense interval is combined with sparse components that create a prescribed number of coincidences among sums. Several ingredients of the present proof already appear there: the multiplicativity of the generating polynomials $sum_j abs(S_j) z^j$ under separated unions (@lem-separated, cf. @knowledgesense2026[Lemma 2.3]), an interval with one moving point (@lem-moving, cf. @knowledgesense2026[Lemma 4.5]), and sets whose only coincidences occur among sums of a fixed number of elements, built from linear relations @knowledgesense2026[Definition 4.1 and Lemma 4.2]. Its witnesses also contain long blocks of consecutive integers. The additions here are sets with every pure deficit up to $binom(q + 1, 2)$ on $q$ points (@sec-deficits), an exact induction over the length of a prescribed block at a fixed total size, and finite certificates for the small cases. Together they make the argument work for every $k >= 4$ and give the exact range for every prescribed block length.

Ordinary sumsets behave differently. For the $h$-fold sumset $h A$, whose elements are sums of $h$ not necessarily distinct elements of $A$, the set of possible sizes is never an interval once $h, k >= 3$ @nathanson2025problems[Theorem 7]. Rajagopal described this set for each fixed $h$ and all large $k$ @rajagopal2026[Theorem 1.4], proved the description for $h = 3$ and all $k$ @rajagopal2026[Theorem 1.7], and asked for analogous results for restricted sums @rajagopal2026[§5.3]. For restricted sums with $h = 3$ @ng2026triple and $h = 4$ (@thm-main), no value between the bounds is missing.

Sets consisting of an interval and one more point have been studied before. Bhanja and Pandey @bhanjapandey2017 counted the sums of $h$ elements of $A$ in which each element may be repeated a bounded number of times, for sets $A$ consisting of an arithmetic progression and one additional point; restricted sums are the case without repetition. In the sharpness example for Wang's lower bound @wang2026[Theorem 1.8], the sets $[0, k - 2] union \{L\}$ with $k - 1 <= L <= 4k - 16$ realize every size from $4k - 15$ to $7k - 30$ for $h = 4$ and $k >= 9$, and a direct computation shows that they do so also for $5 <= k <= 8$. Since $U_1 (k - 1) = 7k - 30$, this example gives the existence part of the case $r = 1$ of @thm-block below for every $k >= 5$. Inverse theorems describing the sets $A$ for which $abs(S_h (A))$ is close to $h(k - h) + 1$ are due to Mohan and Pandey @mohanpandey2024 and to Manna, Mohan and Pandey @mannamohanpandey2025.

== Sets that contain a block of consecutive integers

Most of the paper proves a sharper statement. Let $I_m = [0, m - 1]$, and suppose that $A$ consists of $I_m$ and $r$ further points. A four-element subset of $A$ uses some set $J$ of $i <= 4$ of the further points and $4 - i$ points of $I_m$. Its sum lies in $sigma(J) + S_(4-i) (I_m)$, where $sigma(J)$ is the sum of $J$. When $4 - i <= m$ this set has $(4 - i)(m - 4 + i) + 1$ elements (@lem-interval); otherwise it is empty. Adding these sizes over all $J$ gives $abs(S_4 (A)) <= U_r (m)$, where
$ U_r (m) = sum_(j=0)^(min(4, m)) binom(r, 4 - j) (j(m - j) + 1). $
The second main result says that every size between the lower bound and this cap occurs.

#theorem(name: [prescribed block])[
  Let $m >= 1$ and $r >= 0$ be integers with $k = m + r >= 4$, and let $a in ZZ$. The sizes $abs(S_4 (A))$ of the $k$-element sets $A subset ZZ$ that contain $[a, a + m - 1]$ are exactly the integers in $[4k - 15, U_r (m)]$.
] <thm-block>

If $m <= 3$, the $j$-element subsets of $I_m$ have distinct sums, so $j(m - j) + 1 = binom(m, j)$ for $0 <= j <= m$ and Vandermonde's identity gives $U_r (m) = binom(k, 4)$. The case $m = 3$ of @thm-block therefore contains @thm-main and shows that every size is attained by a set containing $\{0, 1, 2\}$. For $m >= 4$ the cap is the polynomial
$ U_r (m) = (4m - 15) + r(3m - 8) + binom(r, 2)(2m - 3) + binom(r, 3) m + binom(r, 4). $
For fixed $k$ these caps do not increase as the block gets longer. @tab-eleven lists them for $k = 11$. The last two columns refer to the proof and are explained in @sec-outline.

#figure(
  table(
    columns: 5,
    align: (center, center, right, center, left),
    stroke: none,
    inset: (x: 7pt, y: 3pt),
    table.hline(),
    table.header([$m$], [$r$], [$U_r (m)$], [new band $N_r (m)$], [band filled by]),
    table.hline(stroke: 0.5pt),
    [$11$], [$0$], [$29$], [--], [the block $I_(11)$ itself],
    [$10$], [$1$], [$47$], [$[30, 47]$], [moving point (@prop-bridge)],
    [$9$], [$2$], [$74$], [$[48, 74]$], [one tuned point (@lem-one)],
    [$8$], [$3$], [$112$], [$[75, 112]$], [one tuned point (@lem-one)],
    [$7$], [$4$], [$160$], [$[113, 160]$], [three tuned points (@lem-three)],
    [$6$], [$5$], [$214$], [$[161, 214]$], [finite certificate (@prop-layers)],
    [$5$], [$6$], [$267$], [$[215, 267]$], [finite certificate],
    [$4$], [$7$], [$309$], [$[268, 309]$], [finite certificate],
    [$3$], [$8$], [$330$], [$[310, 330]$], [finite certificate],
    [$2$, $1$], [$9$, $10$], [$330$], [empty], [--],
    table.hline(),
  ),
  caption: [Eleven-element sets containing $I_m = [0, m - 1]$. By @thm-block their four-fold sumsets have exactly the sizes in $[29, U_r (m)]$.],
) <tab-eleven>

So an eleven-element set with $abs(S_4 (A)) in [161, 214]$ contains at most six consecutive integers, and some such sets contain six. In general, the caps decide how long a run of consecutive integers a set with a given number of four-fold sums can contain.

#corollary(name: [longest runs])[
  Let $k >= 4$ and $4k - 15 <= t <= binom(k, 4)$. The largest $m$ such that some $k$-element set $A subset ZZ$ with $abs(S_4 (A)) = t$ contains $m$ consecutive integers is the largest $m in [1, k]$ with $t <= U_(k - m) (m)$. In particular, for $k >= 6$ the sets with $abs(S_4 (A)) = binom(k, 4)$ contain at most three consecutive integers, and three are possible.
] <cor-runs>

== Consequences

Complementation and a transfer to abelian groups (@sec-corollaries) extend @thm-main.

#corollary(name: [complements and other groups])[
  Let $k >= 4$, let $h in \{4, k - 4\}$ and let $G$ be an abelian group.
  + $#Rh (h, k) = [4k - 15, binom(k, 4)]$.
  + If $G$ is nontrivial and torsion-free, then the sizes $abs(S_h (A))$ of the $k$-element sets $A subset.eq G$ are exactly the integers in $[4k - 15, binom(k, 4)]$.
  + If $G$ has unbounded exponent, then every $t in [4k - 15, binom(k, 4)]$ equals $abs(S_h (A))$ for some $k$-element set $A subset.eq G$.
] <cor-groups>

Nontrivial ordered abelian groups are torsion-free. So in every nontrivial ordered abelian group and every group of unbounded exponent, @cor-groups answers the existence question of Problem 5 affirmatively for $h = 4$ and every $k >= 4$, and for $h = k - 4$ and every $k >= 7$. For these $h$ the decision problem in Problem 5 therefore has the answer "yes" for every admissible $t$. Its complexity for general $h$ remains open. Combined with the earlier results for $h <= 3$, it also determines $#Rh (h, k)$ for small $h$ and for small $k$.

#corollary(name: [small orders])[
  $#Rh (h, k) = [h(k - h) + 1, binom(k, h)]$ for all integers $0 <= h <= k$ with $min(h, k - h) <= 4$, and for all $0 <= h <= k <= 10$.
] <cor-small>

The first pairs not covered are $(h, k) = (5, 11)$ and $(6, 11)$, which are equivalent by @lem-complement.

== Outline of the proof <sec-outline>

Fix $k$ and write $k = m + r$. Let $cal(B)_r (m)$ be the set of sizes $abs(S_4 (A))$ of $k$-element sets $A supset.eq I_m$, so that @thm-block asserts $cal(B)_r (m) = [4k - 15, U_r (m)]$. Two observations organize the proof.

*Induction at fixed $k$.* A set that contains $I_(m+1)$ contains $I_m$. Hence $cal(B)_(r-1) (m + 1) subset.eq cal(B)_r (m)$, and by induction on $r$ it suffices to realize the _new band_
$ N_r (m) = [U_(r-1) (m + 1) + 1, thick U_r (m)] $
of sizes above the cap for the next longer block. In @tab-eleven these bands are the gaps between consecutive caps.

*Moving one point, then correcting.* Let $B_v = I_m union \{v\}$. If $r - 1$ padding points are added as in @lem-pad, the count $abs(S_4)$ equals a weighted count $T_(r-1) (v)$. For $m >= 4$, as $v$ moves from $m$ to $4m - 9$, this count climbs from $U_(r-1) (m + 1)$ to $U_r (m)$ in steps of at most $1 + binom(r, 2)$ (@sec-moving). So every target $t$ in the band has the form $T_(r-1) (v) - d$ with $0 <= d <= binom(r, 2)$. The $r - 1$ added points must therefore produce exactly $d$ fewer four-fold sums than padding points. We choose them so that they create no new coincidences among sums of fewer than four elements: if $p$ padding points are added afterwards, each such coincidence among sums of $j$ elements would cost $binom(p, 4 - j)$ further four-fold sums. We obtain such points in three ways.

- For $r >= 18$ we add a separated copy of a set with _pure deficit_ $d$ (@sec-separated). Such sets exist for every $q >= 17$ points and every $d <= binom(q + 1, 2)$ (@thm-deficit). The main construction is a family of $2 ell$-element sets in which coincidences correspond to quadruples $b_1 < b_2 < b_3 < b_4$ with $b_1 + b_4 = b_2 + b_3$ (@prop-rows).
- For $r <= 17$ and a long block we tune one or three of the added points explicitly (@sec-tuned).
- The remaining $856$ pairs $(m, r)$, all with $r <= 17$, are handled by finite certificates (@prop-layers). Of these, $822$ have nonempty bands.

@tab-regimes in @sec-proof lists which device fills which band.

== Formal verification

Theorems @thm-main[] and @thm-block[] are formalized in Lean 4 @demoura2021lean4 with Mathlib @mathlib2020, including all finite certificates, which are checked by evaluation in the Lean kernel. The development follows the layout of the Palomar registry @palomar2026 and is described in @sec-formal. The corollaries are proved on paper.

*Organization.* @sec-tools collects counting tools and @sec-separated introduces separated unions and pure deficits. @sec-deficits constructs sets with a prescribed pure deficit. @sec-moving studies the moving point and @sec-tuned the tuned points. @sec-proof completes the proofs of the theorems, and @sec-corollaries proves the corollaries. @sec-remarks contains remarks and open problems, and @sec-formal describes the formalization.

= Counting tools <sec-tools>

All sets in this paper are finite sets of integers. For a set $U$ we write $sigma(U) = sum_(u in U) u$, and for $x in ZZ$ and $X subset ZZ$ we write $x + X = \{x + y : y in X\}$. Let $I_m = [0, m - 1]$ for $m >= 0$.

Adding points to a set $B$ produces new four-fold sums from the sums of $0, 1, 2, 3$ and $4$ elements of $B$. We therefore record these five sizes. The _profile_ of $A$ is the polynomial
$ F_A (z) = sum_(j=0)^4 abs(S_j (A)) z^j. $
For polynomials $P$ and $Q$ we write $P equiv Q$ if they have the same coefficients of $1, z, dots, z^4$, and $[z^j] P$ for the coefficient of $z^j$ in $P$. An $n$-element set has $abs(S_j (A)) <= binom(n, j)$, so its profile is bounded coefficientwise by $(1 + z)^n$.

#lemma(name: [insertion])[
  If $t in.not A$ and $j >= 0$, then $S_(j+1) (A union \{t\}) = S_(j+1) (A) union (t + S_j (A))$.
] <lem-insert>

#proof[
  A $(j+1)$-element subset of $A union \{t\}$ either lies in $A$ or has the form $U union \{t\}$ with $U subset.eq A$ and $abs(U) = j$. In the second case its sum is $t + sigma(U)$.
]

#lemma(name: [sums of an interval])[
  Let $0 <= j <= m$. Then $S_j (I_m) = [binom(j, 2), j m - binom(j + 1, 2)]$, and so $abs(S_j (I_m)) = j(m - j) + 1$.
] <lem-interval>

#proof[
  The least and the greatest sum of $j$ distinct elements of $I_m$ are $0 + 1 + dots.c + (j - 1) = binom(j, 2)$ and $(m - j) + dots.c + (m - 1) = j m - binom(j + 1, 2)$. Let $U subset.eq I_m$ be a $j$-element set other than $\{m - j, dots, m - 1\}$. Then some $y in I_m without U$ exceeds some element of $U$, since otherwise $U$ would consist of the $j$ largest elements of $I_m$. If $u$ is the largest element of $U$ below $y$, then $u + 1 in.not U$ and $u + 1 <= y$. Replacing $u$ by $u + 1$ gives a $j$-element subset of $I_m$ whose sum is $sigma(U) + 1$. Starting from $\{0, dots, j - 1\}$ and repeating this step, the sum runs through consecutive integers until the set $\{m - j, dots, m - 1\}$ is reached. Hence every integer between the two extremes is a sum. The count is $j m - binom(j + 1, 2) - binom(j, 2) + 1 = j(m - j) + 1$.
]

#lemma(name: [lower bound])[
  If $abs(A) = k >= 4$, then $abs(S_4 (A)) >= 4k - 15$, with equality for $A = I_k$.
] <lem-lower>

#proof[
  We induct on $k$. For $k = 4$ the set $S_4 (A)$ has one element. Let $k >= 5$, let $t = max A$ and put $A' = A without \{t\}$. Choose a four-element set $U subset.eq A'$ with $sigma(U) = max S_4 (A')$. For $u in U$, the four sums $sigma(U) - u + t$ are distinct elements of $S_4 (A)$, and each exceeds $max S_4 (A')$ since $t > u$. Hence $abs(S_4 (A)) >= abs(S_4 (A')) + 4 >= 4k - 15$. Equality for $I_k$ is the case $j = 4$ of @lem-interval.
]

#definition(name: [weighted count])[
  For a set $B$ and an integer $q >= 0$ put
  $ W_q (B) = [z^4] F_B (z) (1 + z)^q = sum_(j=0)^4 binom(q, 4 - j) abs(S_j (B)). $
]

#lemma(name: [adding points])[
  If $T$ is a $q$-element set disjoint from $B$, then $abs(S_4 (B union T)) <= W_q (B)$.
] <lem-add>

#proof[
  A four-element subset of $B union T$ is $J union V$ with $J subset.eq T$, $V subset.eq B$ and $abs(J) + abs(V) = 4$. Its sum lies in $sigma(J) + S_(4 - abs(J)) (B)$. So $S_4 (B union T)$ is the union of these sets over all $J subset.eq T$ with $abs(J) <= 4$, and its size is at most $sum_(i=0)^4 binom(q, i) abs(S_(4-i) (B)) = W_q (B)$.
]

We call the sets $sigma(J) + S_(4 - abs(J)) (B)$ in this proof the _rows_ of $S_4 (B union T)$. All constructions below control how the rows overlap. If the points of $T$ are chosen as in @lem-pad, the rows are pairwise disjoint and equality holds. Large gaps between the points do not suffice by themselves: for $T = \{L, 2L, 3L, 4L\}$ the sets $\{L, 4L\}$ and $\{2L, 3L\}$ give the same row.

#corollary(name: [cap])[
  Let $m >= 1$, $r >= 0$ and $a in ZZ$. If $abs(A) = m + r$ and $[a, a + m - 1] subset.eq A$, then $abs(S_4 (A)) <= W_r (I_m) = U_r (m)$.
] <cor-cap>

#proof[
  The translate $A - a$ contains $I_m$ and $S_4 (A - a) = S_4 (A) - 4a$. Apply @lem-add with $B = I_m$ and $T = (A - a) without I_m$. By @lem-interval, $abs(S_j (I_m)) = j(m - j) + 1$ for $j <= m$, and $S_j (I_m)$ is empty for $j > m$, so $W_r (I_m) = U_r (m)$.
]

= Separated unions and pure deficits <sec-separated>

The next lemma is the basic tool for combining sets. It is the integer form of the tagged unions of @knowledgesense2026[Lemma 2.3].

#lemma(name: [separated union])[
  Let $A$ and $B$ be sets and let $M$ and $N$ be integers with $M > sum_(a in A) abs(a)$ and $N > sum_(b in B) abs(b)$. Put $B^* = \{M(b + N) : b in B\}$. Then $B^*$ is disjoint from $A$, $abs(B^*) = abs(B)$, and for every $j >= 0$
  $ abs(S_j (A union B^*)) = sum_(i=0)^j abs(S_(j - i) (A)) dot abs(S_i (B)). $
  In particular $F_(A union B^*) equiv F_A F_B$.
] <lem-separated>

#proof[
  Since $b + N >= 1$ for $b in B$, every element of $B^*$ is at least $M$, whereas every element of $A$ has absolute value less than $M$. A $j$-element subset of $A union B^*$ has the form $U union V^*$ with $U subset.eq A$, $V subset.eq B$ and $abs(U) + abs(V) = j$, where $V^* = \{M(b + N) : b in V\}$. Its sum is $sigma(U) + M(N abs(V) + sigma(V))$. Suppose that the pairs $(U, V)$ and $(U', V')$ give the same sum. Then $M$ divides $sigma(U) - sigma(U')$. This difference is a signed sum of distinct elements of $A$, so its absolute value is less than $M$, and $sigma(U) = sigma(U')$. Next, $N(abs(V) - abs(V'))= sigma(V') - sigma(V)$, and the right side has absolute value less than $N$. So $abs(V) = abs(V')$ and $sigma(V) = sigma(V')$. Conversely, equal values of $abs(V)$, $sigma(U)$ and $sigma(V)$ give equal sums. Thus the $j$-fold sums of $A union B^*$ correspond bijectively to the triples $(i, x, y)$ with $x in S_(j-i) (A)$ and $y in S_i (B)$.
]

#lemma(name: [padding])[
  For every set $A$ and every $q >= 0$ there is a $q$-element set $T$ disjoint from $A$ with $F_(A union T) equiv F_A (1 + z)^q$. In particular $abs(S_4 (A union T)) = W_q (A)$.
] <lem-pad>

#proof[
  The subsets of $B = \{1, 2, 4, dots, 2^(q-1)\}$ have distinct sums, so $F_B equiv (1 + z)^q$. Apply @lem-separated and take $T = B^*$.
]

We call the points of $T$ _padding points_. To lower the count below $W_q (A)$ by a prescribed amount we replace them by sets of the following kind.

#definition(name: [pure deficit])[
  An $n$-element set $G$ has _pure deficit_ $d$ if $abs(S_j (G)) = binom(n, j)$ for $0 <= j <= 3$ and $abs(S_4 (G)) = binom(n, 4) - d$, that is, if $F_G equiv (1 + z)^n - d z^4$.
]

Every set whose subsets have distinct sums has pure deficit $0$. Suppose that $G$ has pure deficit $d >= 1$, and let $X != Y$ be four-element subsets of $G$ with the same sum. Then $X without Y$ and $Y without X$ have the same size and the same sum. If $X$ and $Y$ met, these would be distinct sets of at most three elements with equal sums, which is impossible. So every coincidence among the four-fold sums of $G$ is a relation $x_1 + x_2 + x_3 + x_4 = y_1 + y_2 + y_3 + y_4$ between eight distinct elements, and $abs(G) >= 8$.

#example[
  The set $G = \{0, 26, 200, 380, 816, 862, 989, 1097\}$ has profile $1 + 8z + 28z^2 + 56z^3 + 69z^4$, so it has pure deficit $1$. Its only coincidence is $0 + 380 + 816 + 989 = 26 + 200 + 862 + 1097 = 2185$. It is the first entry of the list of certificates in @sec-finite-deficits. The linear blocks of Knowledge Sense give further examples: by @knowledgesense2026[Lemma 4.2], integer images of $r$ disjoint linear blocks of order four form $8r$-element sets with pure deficit $r$.
] <ex-eight>

#corollary(name: [combining deficits])[
  + If an $n_1$-element set and an $n_2$-element set have pure deficits $d_1$ and $d_2$, then some $(n_1 + n_2)$-element set has pure deficit $d_1 + d_2$.
  + If some $q$-element set has pure deficit $d$, then so does some $(q + 1)$-element set.
  + Let $G$ be a $q$-element set with pure deficit $d$, and let $B$ be a set. Then there is a $q$-element set $G^*$ disjoint from $B$ with $F_(B union G^*) equiv F_B dot ((1 + z)^q - d z^4)$. In particular $abs(S_4 (B union G^*)) = W_q (B) - d$.
] <cor-combine>

#proof[
  By @lem-separated, profiles of separated unions multiply. Since $z^4 (1 + z)^n equiv z^4$ and $z^8 equiv 0$,
  $ ((1 + z)^(n_1) - d_1 z^4)((1 + z)^(n_2) - d_2 z^4) equiv (1 + z)^(n_1 + n_2) - (d_1 + d_2) z^4, $
  which proves (1). Part (2) is (1) with a one-element set, which has pure deficit $0$. For (3), take $G^*$ as in @lem-separated; then $[z^4] F_B dot ((1 + z)^q - d z^4) = W_q (B) - d abs(S_0 (B)) = W_q (B) - d$.
]

= Sets with a prescribed pure deficit <sec-deficits>

#theorem(name: [deficit theorem])[
  For all integers $q >= 17$ and $0 <= d <= binom(q + 1, 2)$ there is a $q$-element set $G subset ZZ$ with pure deficit $d$.
] <thm-deficit>

The bound $binom(q + 1, 2)$ is what the moving point of @sec-moving requires. The proof has three parts: an explicit family whose deficits grow cubically (@sec-rows), a finite certificate for $17 <= q <= 2047$ (@sec-finite-deficits), and an induction on $q$ that combines the two (@sec-large-deficits).

== Paired rows <sec-rows>

A quadruple $(b_1, b_2, b_3, b_4)$ of integers with $0 <= b_1 < b_2 < b_3 < b_4 < ell$ is _balanced_ if $b_1 + b_4 = b_2 + b_3$. Let $E(ell)$ be the number of balanced quadruples in $[0, ell - 1]$. For example $E(4) = 1$, from $(0, 1, 2, 3)$, and the values $E(1), dots, E(10)$ are $0, 0, 0, 1, 3, 7, 13, 22, 34, 50$.

#proposition(name: [paired rows])[
  For every $ell >= 1$ there is a $2 ell$-element set of integers with pure deficit $E(ell)$.
] <prop-rows>

#proof[
  We work first in $ZZ^(ell+2)$, with standard basis vectors $e_0, dots, e_(ell-1), w, eta$. Let $P_ell$ consist of the $2 ell$ vectors
  $ e_i quad "and" quad e_i + w + i eta quad (0 <= i < ell). $
  We call $e_i$ the _plain_ point and $e_i + w + i eta$ the _shifted_ point of row $i$. For $U subset.eq P_ell$ let $c_i in \{0, 1, 2\}$ be the number of points of $U$ in row $i$. Let $D$ be the set of rows with $c_i = 2$ and $Q$ the set of rows with $c_i = 1$, and let $T subset.eq Q$ be the set of rows in $Q$ whose shifted point lies in $U$. Then
  $ sigma(U) = sum_i c_i e_i + (abs(T) + abs(D)) w + (sigma(T) + sigma(D)) eta. $
  The coordinates of $sigma(U)$ determine the vector $c$, hence $Q$ and $D$, and then $abs(T)$ and $sigma(T)$. Conversely $c$ and $T$ determine $U$. So two different sets $U, U' subset.eq P_ell$ have the same sum exactly when they have the same vector $c$ and their sets $T != T'$ satisfy $abs(T) = abs(T')$ and $sigma(T) = sigma(T')$.

  Suppose that this happens with $abs(U) <= 4$. Equal sizes and equal sums force $abs(T without T') = abs(T' without T) >= 2$, so $abs(Q) >= 4$. Since $abs(U) = sum_i c_i >= abs(Q)$, we get $abs(U) = 4$, $D = emptyset$ and $Q = \{b_1 < b_2 < b_3 < b_4\}$. Distinct one-element subsets of $Q$ have distinct sums, and so do distinct three-element subsets, which are complements of one-element subsets. Among the two-element subsets,
  $ b_1 + b_2 < b_1 + b_3 < min(b_1 + b_4, b_2 + b_3) quad "and" quad max(b_1 + b_4, b_2 + b_3) < b_2 + b_4 < b_3 + b_4, $
  so the only possible equality is $b_1 + b_4 = b_2 + b_3$, with $\{T, T'\} = \{\{b_1, b_4\}, \{b_2, b_3\}\}$. Consequently sums of at most three points of $P_ell$ are distinct, and the four-element subsets with a common sum come in pairs, one pair for each balanced quadruple. Hence $abs(S_j (P_ell)) = binom(2 ell, j)$ for $j <= 3$ and $abs(S_4 (P_ell)) = binom(2 ell, 4) - E(ell)$.

  To pass to the integers, let $R > 4 ell$ and map $x in ZZ^(ell+2)$ to $phi(x) = sum_t x_t R^t$, where $t$ runs over the $ell + 2$ coordinates. A sum of at most four points of $P_ell$ has all coordinates in $[0, R - 1]$: the plain coordinates are at most $2$, the $w$-coordinate is at most $4$ and the $eta$-coordinate is at most $4(ell - 1)$. The additive map $phi$ is injective on $[0, R - 1]^(ell+2)$, so $phi(P_ell)$ has $2 ell$ elements and the same profile as $P_ell$.
]

#example[
  For $ell = 4$ and $R = 17$ the construction gives
  $ \{1, 17, 289, 4913, 83522, 1503395, 2923524, 4348005\}, $
  with pure deficit $E(4) = 1$. The coincidence comes from the balanced quadruple $(0, 1, 2, 3)$: the plain points of rows $1, 2$ with the shifted points of rows $0, 3$ give $17 + 289 + 83522 + 4348005 = 4431833$, and the plain points of rows $0, 3$ with the shifted points of rows $1, 2$ give $1 + 4913 + 1503395 + 2923524 = 4431833$.
]

#lemma(name: [growth of $E$])[
  + $E(1) = 0$, and $0 <= E(ell + 1) - E(ell) <= binom(ell, 2)$ for every $ell >= 1$.
  + $E(4n) >= n^3$ for every $n >= 0$.
] <lem-E>

#proof[
  (1) The quadruples counted by $E(ell + 1)$ but not by $E(ell)$ are those with $b_4 = ell$. Such a quadruple is determined by $b_2 < b_3 < ell$, since $b_1 = b_2 + b_3 - ell$.
  (2) For $a, j, l in [0, n - 1]$ the quadruple $(a, thick a + j + 1, thick a + j + l + 2, thick a + 2j + l + 3)$ is increasing, balanced and contained in $[0, 4n - 1]$, and $(a, j, l)$ can be read off from it.
]

== Budgets below 2048 <sec-finite-deficits>

#proposition(name: [finite budgets])[
  For all integers $17 <= q <= 2047$ and $0 <= d <= binom(q + 1, 2)$ there is a $q$-element set with pure deficit $d$.
] <prop-finite-deficits>

#proof[
  The proof is a finite computation. Let $D_q$ be the set of $d$ for which some $q$-element set has pure deficit $d$. By @cor-combine,
  $ 0 in D_q, quad D_(q-1) subset.eq D_q, quad "and" quad d + D_(q-n) subset.eq D_q $
  whenever some $n$-element set with $n <= q$ has pure deficit $d$. We use a list of $483$ explicit sets: $481$ sets with 8 to 37 elements and deficits up to $13 thin 630$, and two sets with 37 and 53 elements and deficits $13 thin 857$ and $89 thin 658$. For each of them the five sizes $abs(S_0), dots, abs(S_4)$ are recomputed exactly, which certifies its deficit. Applying the three rules above to these sets gives, for every $q$, an explicitly known subset of $D_q$, and the computation checks that it contains $[0, binom(q + 1, 2)]$ for each $q$ in the range.

  For $q <= 60$ the computation uses only the first $481$ sets and records the resulting subsets of $D_q$ as bit masks. At $q = 60$ the certified subset contains $[0, 13 thin 856]$. For larger $q$ it suffices to follow an initial interval $[0, P_q] subset.eq D_q$: if a listed $n$-element set has deficit $d <= P_(q-n) + 1$, then $[0, d + P_(q-n)] subset.eq D_q$. The deficit $13 thin 857$ of the 37-element set just exceeds $13 thin 856$, so each further copy of it extends the interval by $13 thin 857$. Together with copies of the 53-element set, this keeps the interval beyond $binom(q + 1, 2)$ for every $q <= 2047$.
]

The listed sets were found by a computer search among subsets of affine images of Bose--Chowla sets @bosechowla1962, in which all sums of a fixed number of elements are distinct. The verification uses only the listed integers. @ex-eight is the first set in the list.

== Large budgets <sec-large-deficits>

#proof(of: <thm-deficit>)[
  By @prop-finite-deficits we may assume $q >= 2048$ and, by strong induction, that the theorem holds for every budget in $[17, q - 1]$. Let $n = floor(q \/ 12)$. Then $n >= 170$ and $12 n <= q < 13 n$, so by @lem-E
  $ binom(q + 1, 2) <= (13 n)^2 / 2 < n^3 <= E(4n). $
  Let $0 <= d <= binom(q + 1, 2)$ and let $i in [1, 4n]$ be the largest integer with $E(i) <= d$. It exists because $E(1) = 0$, and $i < 4n$ because $d < E(4n)$. By the choice of $i$ and @lem-E, the remainder $e = d - E(i)$ satisfies
  $ 0 <= e < E(i + 1) - E(i) <= binom(i, 2). $
  The remaining budget $q' = q - 2i$ satisfies $q' >= q - 8n >= q \/ 3 > 17$ and $q' >= 4n >= i$, so $e <= binom(q' + 1, 2)$. Since $q' < q$, the induction hypothesis gives a $q'$-element set with pure deficit $e$. Combining it with the $2i$-element set of @prop-rows, which has pure deficit $E(i)$, @cor-combine gives a $q$-element set with pure deficit $E(i) + e = d$.
]

= Moving one point <sec-moving>

Let $m >= 4$. For $v >= m$ put $B_v = I_m union \{v\}$ and, for $q >= 0$,
$ T_q (v) = W_q (B_v) = abs(S_4 (B_v)) + q abs(S_3 (B_v)) + binom(q, 2) abs(S_2 (B_v)) + binom(q, 3) (m + 1) + binom(q, 4). $
By @lem-pad, $T_q (v)$ is the number of four-fold sums of $B_v$ together with $q$ padding points. By @cor-combine, replacing the padding points by a set with pure deficit $d$ gives $T_q (v) - d$.

Parts (2) and (3) of the next lemma are the case $h = 4$ of @knowledgesense2026[Lemma 4.5], where the moving point ends at $4m - 3$ instead of $4m - 9$.

#lemma(name: [moving point])[
  Let $m >= 4$ and $q >= 0$.
  + $T_q (m) = U_q (m + 1)$.
  + $T_q (4m - 9) = U_(q+1) (m)$.
  + $0 <= T_q (v + 1) - T_q (v) <= 1 + binom(q + 1, 2)$ for every $v >= m$.
] <lem-moving>

#proof[
  By @lem-insert, $S_j (B_v) = S_j (I_m) union (v + S_(j-1) (I_m))$ for $1 <= j <= 4$. By @lem-interval both parts are intervals,
  $ X_j = [binom(j, 2), j m - binom(j + 1, 2)] quad "and" quad v + X_(j-1) = [v + binom(j - 1, 2), v + (j - 1) m - binom(j, 2)]. $

  (1) For $v = m$, $B_m = I_(m+1)$ and so $T_q (m) = W_q (I_(m+1)) = U_q (m + 1)$.

  (2) For $v = 4m - 9$ and $1 <= j <= 4$ we have $max X_j < min(v + X_(j-1))$: the four inequalities are $m - 1 < 4m - 9$, $2m - 3 < 4m - 9$, $3m - 6 < 4m - 8$ and $4m - 10 < 4m - 6$, all valid for $m >= 4$. So the two parts are disjoint, $abs(S_j (B_v)) = abs(S_j (I_m)) + abs(S_(j-1) (I_m))$ for $1 <= j <= 4$, and $F_(B_v) equiv (1 + z) F_(I_m)$. Hence $T_q (v) = [z^4] F_(I_m) (1 + z)^(q+1) = U_(q+1) (m)$.

  (3) The sizes $abs(S_0 (B_v)) = 1$ and $abs(S_1 (B_v)) = m + 1$ do not depend on $v$. Let $2 <= j <= 4$. The left end of $v + X_(j-1)$ is at least $m + binom(j - 1, 2) > binom(j, 2)$, the left end of $X_j$. When $v$ increases by one, the interval $v + X_(j-1)$ moves one step to the right while $X_j$ stays fixed. Their union has size $abs(X_j) + abs(X_(j-1))$ minus the size of their overlap, and since the moving interval starts to the right of the left end of $X_j$, the overlap decreases by $0$ or $1$. So $abs(S_j (B_(v+1))) - abs(S_j (B_v)) in \{0, 1\}$ for $j = 2, 3, 4$, and the step of $T_q$ lies between $0$ and $1 + q + binom(q, 2) = 1 + binom(q + 1, 2)$.
]

#proposition(name: [bridge])[
  Let $m >= 4$, $q >= 0$ and $U_q (m + 1) < t <= U_(q+1) (m)$. Then there are $v in [m + 1, 4m - 9]$ and $d in [0, binom(q + 1, 2)]$ with $T_q (v) - d = t$.
] <prop-bridge>

#proof[
  By @lem-moving, $T_q (m) < t <= T_q (4m - 9)$. Let $v$ be the least integer in $[m, 4m - 9]$ with $T_q (v) >= t$. Then $v >= m + 1$ and $T_q (v - 1) < t$, so $d = T_q (v) - t$ satisfies $0 <= d < T_q (v) - T_q (v - 1) <= 1 + binom(q + 1, 2)$.
]

#figure(
  table(
    columns: 11,
    align: center,
    stroke: none,
    inset: (x: 5pt, y: 3pt),
    table.hline(),
    [$v$], [$7$], [$8$], [$9$], [$10$], [$11$], [$12$], [$13$], [$14$], [$15$], [$16$],
    table.hline(stroke: 0.5pt),
    [$abs(S_2 (B_v))$], [$13$], [$14$], [$15$], [$16$], [$17$], [$18$], [$18$], [$18$], [$18$], [$18$],
    [$abs(S_3 (B_v))$], [$16$], [$17$], [$18$], [$19$], [$20$], [$21$], [$22$], [$23$], [$24$], [$24$],
    [$abs(S_4 (B_v))$], [$17$], [$18$], [$19$], [$20$], [$21$], [$22$], [$23$], [$24$], [$25$], [$26$],
    [$T_3 (v)$], [$112$], [$119$], [$126$], [$133$], [$140$], [$147$], [$151$], [$155$], [$159$], [$160$],
    table.hline(),
  ),
  caption: [The moving point for $m = 7$ and $q = 3$. The count rises from $U_3 (8) = 112$ to $U_4 (7) = 160$ in steps of at most $1 + binom(4, 2) = 7$ and stays at $160$ for $16 <= v <= 19 = 4m - 9$.],
) <tab-moving>

@tab-moving shows the case $m = 7$, $q = 3$, which belongs to the row $m = 7$ of @tab-eleven. For example, the target $t = 150$ is reached at $v = 13$ with $d = 1$, and $t = 113$ at $v = 8$ with $d = 6$.

= Tuned points <sec-tuned>

By @prop-bridge, a target $t$ in a new band has the form $T_q (v) - d$. It remains to add $q$ points to $B_v$ that lower the count $T_q (v)$ by exactly $d$. When $q >= 17$, @thm-deficit and @cor-combine do this. When $q$ is small but the block is long, a few explicit points suffice.

#lemma(name: [three tuned points])[
  Let $m >= 7$, $m <= v <= 4m - 9$, $q >= 3$ and $d >= 0$. Suppose that $d <= m - 3$, or that $q = 3$ and $d <= 7$. Then there is a set $A supset.eq B_v$ with $abs(A) = m + 1 + q$ and $abs(S_4 (A)) = T_q (v) - d$.
] <lem-three>

#proof[
  Let $H = v + m - 1 = max S_2 (B_v)$ and $s = H - 2 - d$. Under either hypothesis $s > 0$. Let $x = 100 m$ and $A_0 = B_v union \{x, 3x, 4x + s\}$. For $j <= 4$, a $j$-element subset of $A_0$ uses some set $J$ of the three new points, and its sum lies in the row $sigma(J) + S_(j - abs(J)) (B_v)$. @tab-rows lists the offsets $sigma(J)$.

  #figure(
    table(
      columns: 8,
      align: center,
      stroke: none,
      inset: (x: 6pt, y: 3pt),
      table.hline(),
      [$J$], [$emptyset$], [$\{x\}$], [$\{3x\}$], [$\{x, 3x\}$], [$\{4x + s\}$], [$\{x, 4x + s\}$], [$\{3x, 4x + s\}$],
      table.hline(stroke: 0.5pt),
      [$sigma(J)$], [$0$], [$x$], [$3x$], [$4x$], [$4x + s$], [$5x + s$], [$7x + s$],
      table.hline(),
    ),
    caption: [Offsets of the rows in @lem-three. The full set $J = \{x, 3x, 4x + s\}$ has offset $8x + s$.],
  ) <tab-rows>

  The elements of $S_i (B_v)$ with $i <= 4$ lie in $[0, 4v] subset.eq [0, 16 m]$, and $0 < s <= 5m$. Hence each row lies in $[c x, c x + 21 m]$ for the multiple $c x$ of $x$ in its offset. Since $x > 21 m$, rows with different multiples of $x$ are disjoint. The only two subsets with the same multiple are $\{x, 3x\}$ and $\{4x + s\}$. Thus, for every $j <= 4$,
  $ abs(S_j (A_0)) = [z^j] F_(B_v) (1 + z)^3 - O_j, quad O_j = abs(S_(j-2) (B_v) inter (s + S_(j-1) (B_v))), $
  where $O_j = 0$ for $j <= 1$.

  _Order four._ Every element $y$ of $S_2 (B_v) inter (s + S_3 (B_v))$ satisfies $y <= max S_2 (B_v) = H$ and $y >= s + min S_3 (B_v) = s + 3$, so $y in [H - d + 1, H]$. Conversely, $[v, H] = v + I_m subset.eq S_2 (B_v)$ contains $[H - d + 1, H]$ when $d <= m$, and $[3, d + 2] subset.eq S_3 (I_m) = [3, 3m - 6]$ when $d <= 3m - 8$. Both conditions hold under either hypothesis, since $m >= 7$. So $O_4 = d$.

  _Orders three and two._ If $d <= m - 3$, then $s = v + m - 3 - d >= v$. So $min(s + S_2 (B_v)) = s + 1 > v = max B_v$ and $O_3 = 0$. Also $O_2 = abs(\{0\} inter (s + B_v)) = 0$ because $s > 0$.

  If $q = 3$, take $A = A_0$. Then $abs(S_4 (A)) = T_3 (v) - d$, using only $O_4 = d$. If $q >= 4$, then $d <= m - 3$, and the computation shows $F_(A_0) equiv F_(B_v) (1 + z)^3 - d z^4$. Adding $q - 3$ padding points (@lem-pad) gives a set $A$ with $abs(S_4 (A)) = [z^4] (F_(B_v) (1 + z)^3 - d z^4)(1 + z)^(q-3) = T_q (v) - d$.
]

#lemma(name: [one tuned point])[
  Let $m >= 8$, $m <= v <= 4m - 9$, $q >= 1$ and $0 <= d <= m - 5$. Then there is a set $A supset.eq B_v$ with $abs(A) = m + 1 + q$ and $abs(S_4 (A)) = T_q (v) - d$.
] <lem-one>

#proof[
  Let $w = v + 3m - 8 - d$, so $w > v$, and $A_0 = B_v union \{w\}$. By @lem-insert, $S_j (A_0) = S_j (B_v) union (w + S_(j-1) (B_v))$. We compare the two parts using $max S_j (B_v) = v + (m - 1) + dots.c + (m - j + 1)$ and $min S_(j-1) (B_v) = binom(j - 1, 2)$.

  _Order four._ Here $max S_4 (B_v) = v + 3m - 6$ and $min(w + S_3 (B_v)) = w + 3 = v + 3m - 5 - d$, so the overlap lies in $[v + 3m - 5 - d, v + 3m - 6]$, an interval with $d$ elements. This interval lies in $v + S_3 (I_m) = [v + 3, v + 3m - 6] subset.eq S_4 (B_v)$, and its translate by $-w$ is $[3, d + 2] subset.eq S_3 (B_v)$. So the overlap has exactly $d$ elements.

  _Orders three, two and one._ We have $max S_3 (B_v) = v + 2m - 3 < v + 3m - 7 - d = w + 1$ because $d <= m - 5$, and $max S_2 (B_v) = v + m - 1 < w$. Finally $w in.not B_v$.

  So $F_(A_0) equiv F_(B_v) (1 + z) - d z^4$, and adding $q - 1$ padding points gives the required set.
]

= Proof of the main theorems <sec-proof>

Fix $k >= 4$. For $m >= 1$ and $r >= 0$ with $m + r = k$, let
$ cal(B)_r (m) = lr(\{ abs(S_4 (A)) mid(|) A subset ZZ, thick abs(A) = k, thick I_m subset.eq A \}). $
By @lem-lower and @cor-cap, $cal(B)_r (m) subset.eq [4k - 15, U_r (m)]$. For $r >= 1$ let
$ N_r (m) = [U_(r-1) (m + 1) + 1, thick U_r (m)] $
be the new band.

== Reduction to the new bands

#lemma(name: [reduction])[
  Suppose that $N_r (m) subset.eq cal(B)_r (m)$ for all $m, r >= 1$ with $m + r = k$. Then $cal(B)_r (m) = [4k - 15, U_r (m)]$ for all $m >= 1$ and $r >= 0$ with $m + r = k$.
] <lem-reduction>

#proof[
  We induct on $r$. For $r = 0$ we have $m = k$, and $U_0 (k) = abs(S_4 (I_k)) = 4k - 15$ is attained by $I_k$. Let $r >= 1$. A set that contains $I_(m+1)$ contains $I_m$, so $cal(B)_(r-1) (m + 1) subset.eq cal(B)_r (m)$. By the induction hypothesis the left side is $[4k - 15, U_(r-1) (m + 1)]$, and together with $N_r (m)$ it covers $[4k - 15, U_r (m)]$.
]

== Filling the bands

Let $c(r) = 8$ for $1 <= r <= 3$, $c(4) = 7$, and $c(r) = binom(r, 2) + 3$ for $5 <= r <= 17$. @tab-regimes summarizes how the bands are filled.

#figure(
  table(
    columns: 4,
    align: (left, left, left, left),
    stroke: none,
    inset: (x: 6pt, y: 3pt),
    table.hline(),
    table.header([$r$], [block length], [the band $N_r (m)$ is filled by], [reference]),
    table.hline(stroke: 0.5pt),
    [any], [$m <= 2$], [nothing, since the band is empty], [@prop-bands],
    [$1$], [$m >= 8$], [$B_v$ alone ($d = 0$)], [@prop-bridge],
    [$2, 3$], [$m >= 8$], [$B_v$ and one tuned point], [@lem-one],
    [$4$], [$m >= 7$], [$B_v$ and three tuned points], [@lem-three],
    [$5, dots, 17$], [$m >= binom(r, 2) + 3$], [$B_v$, three tuned points and padding], [@lem-three],
    [$>= 18$], [$m = 3$], [$\{0, 1, 2, 4\}$ and a set with pure deficit], [@thm-deficit],
    [$>= 18$], [$m >= 4$], [$B_v$ and a set with pure deficit], [@thm-deficit],
    [$1, dots, 17$], [$m < c(r)$], [finite certificates ($856$ pairs)], [@prop-layers],
    table.hline(),
  ),
  caption: [How the new bands $N_r (m)$ are filled.],
) <tab-regimes>

#proposition(name: [bands])[
  Let $m, r >= 1$ with $m + r = k$. If $m <= 2$, or $r >= 18$, or $r <= 17$ and $m >= c(r)$, then $N_r (m) subset.eq cal(B)_r (m)$.
] <prop-bands>

#proof[
  Let $t in N_r (m)$ and $q = r - 1$. In each case below we construct a $k$-element set that contains $I_m$ and has $t$ four-fold sums.

  _Case $m <= 2$._ Both $m$ and $m + 1$ are at most $3$, so $U_r (m) = binom(k, 4) = U_(r-1) (m + 1)$ and the band is empty.

  _Case $m = 3$ and $r >= 18$._ The set $B = \{0, 1, 2, 4\}$ contains $I_3$, and its subsets of equal size have distinct sums, so $W_q (B) = binom(q + 4, 4) = binom(k, 4)$. The only coincidence between sums of equally many elements of $I_4$ is $0 + 3 = 1 + 2$, so $F_(I_4) equiv (1 + z)^4 - z^2$ and $U_q (4) = binom(k, 4) - binom(q, 2)$. Hence $t = binom(k, 4) - d$ with $0 <= d < binom(q, 2)$. Since $q >= 17$, @thm-deficit gives a $q$-element set with pure deficit $d$, and @cor-combine gives $G^*$ with $abs(S_4 (B union G^*)) = W_q (B) - d = t$.

  _Case $m >= 4$ and $r >= 18$._ By @prop-bridge, $t = T_q (v) - d$ with $v in [m + 1, 4m - 9]$ and $0 <= d <= binom(r, 2)$. As before, @thm-deficit and @cor-combine give $G^*$ with $abs(S_4 (B_v union G^*)) = T_q (v) - d = t$.

  _Case $r = 1$ and $m >= 8$._ @prop-bridge with $q = 0$ forces $d = 0$, so $t = abs(S_4 (B_v))$, and $B_v$ has $m + 1 = k$ elements.

  _Case $r in \{2, 3\}$ and $m >= 8$._ @prop-bridge gives $d <= binom(r, 2) <= 3 <= m - 5$, and @lem-one with $q = r - 1$ applies.

  _Case $r = 4$ and $m >= 7$._ @prop-bridge gives $d <= 6$, and @lem-three with $q = 3$ applies.

  _Case $5 <= r <= 17$ and $m >= binom(r, 2) + 3$._ @prop-bridge gives $d <= binom(r, 2) <= m - 3$, and @lem-three with $q = r - 1 >= 4$ applies.
]

== The finite layers <sec-layers>

#proposition(name: [finite layers])[
  For each of the $856$ pairs $(m, r)$ with $1 <= r <= 17$, $1 <= m < c(r)$ and $m + r >= 4$, we have $N_r (m) subset.eq cal(B)_r (m)$.
] <prop-layers>

#proof[
  The proof is a finite computation, organized as follows. For each pair, a certificate lists a few _parents_. A parent is a set $C = I_m union E$, where $E$ consists of $e < r$ distinct integers that are at least $m$, together with ranges for a _moving point_ $u > max C$. Let $p = r - 1 - e$. Adding $u$ and then $p$ padding points to $C$ gives, by @lem-pad, a $k$-element set containing $I_m$ whose four-fold sumset has
  $ W_p (C union \{u\}) = W_(p+1) (C) - O_4 (u) - p thin O_3 (u) - binom(p, 2) O_2 (u) $
  elements, where $O_j (u) = abs(S_j (C) inter (u + S_(j-1) (C)))$. This identity follows from @lem-insert, which gives $abs(S_j (C union \{u\})) = abs(S_j (C)) + abs(S_(j-1) (C)) - O_j (u)$, and Pascal's rule $binom(p, 4 - j) + binom(p, 3 - j) = binom(p + 1, 4 - j)$. The term with $O_1 (u) = abs(C inter \{u\}) = 0$ vanishes.

  The checker stores each $S_j (C)$ as a bit mask, computes $O_j (u)$ with a shift, a conjunction and a count of set bits, and collects the resulting sizes in a further bit mask. It accepts the pair $(m, r)$ if this mask contains $N_r (m)$. A whole range of $u$ can be processed at once: the checker verifies from the masks that each $O_j$ with a nonzero coefficient in the formula above changes by the same amount at every step of the range, so that the sizes on the range form an arithmetic progression determined by its first two terms.

  The certificates for all $856$ pairs are checked by evaluation in the Lean kernel, and the soundness of the checker is proved in Lean (@sec-formal). As an independent cross-check, a separate Python program verifies every target for $505$ pairs $(m, r)$ with $0 <= r <= 17$ by direct computation, without the shortcut for ranges. Its parents come from the same family, in which the extra points are $m + i + floor(2^i s \/ delta)$ for integers $s >= 0$ and $delta >= 1$. These pairs include all pairs above with $r <= 7$, and the pairs with $8 <= r <= 17$ and $m < 3r + 6$.
]

For $m <= 2$ the band is empty, and so are the bands for $(m, r) = (3, 1)$, $(4, 1)$ and $(3, 2)$. Witnesses are needed for the remaining $822$ pairs. @tab-eleven shows the four pairs needed for $k = 11$.

== Proofs of the theorems

#proof(of: <thm-block>)[
  Let $m' , r' >= 1$ with $m' + r' = k$. If $m' <= 2$, or $r' >= 18$, or $r' <= 17$ and $m' >= c(r')$, then @prop-bands gives $N_(r') (m') subset.eq cal(B)_(r') (m')$. Otherwise $r' <= 17$ and $m' < c(r')$, and @prop-layers gives the same inclusion. By @lem-reduction, $cal(B)_r (m) = [4k - 15, U_r (m)]$. For a block $[a, a + m - 1]$, the translation $A |-> A + a$ maps the sets containing $I_m$ to the sets containing $[a, a + m - 1]$ and preserves $abs(S_4 (A))$.
]

#proof(of: <thm-main>)[
  By @lem-lower and the trivial upper bound, $#Rh (4, k) subset.eq [4k - 15, binom(k, 4)]$. Conversely, @thm-block with $m = 3$ and $r = k - 3$ realizes every value, since $U_(k-3) (3) = binom(k, 4)$.
]

#proof(of: <cor-runs>)[
  Put $c_m = U_(k-m) (m)$. If a set $A$ with $abs(S_4 (A)) = t$ contains $[a, a + m - 1]$, then $t <= c_m$ by @cor-cap. Conversely, if $m$ is the largest integer in $[1, k]$ with $t <= c_m$, then @thm-block gives a witness containing $I_m$. For the second statement, note that $c_m$ is nonincreasing in $m$: $c_1 = c_2 = c_3 = binom(k, 4)$, and for $m >= 4$ @lem-moving gives $c_(m+1) = T_(k-m-1) (m) <= T_(k-m-1) (4m - 9) = c_m$. As in the proof of @prop-bands, $c_4 = binom(k, 4) - binom(k - 4, 2) < binom(k, 4)$ for $k >= 6$. So the largest $m$ with $binom(k, 4) <= c_m$ is $3$.
]

= Proofs of the corollaries <sec-corollaries>

#lemma(name: [complements])[
  Let $A$ be a $k$-element subset of an abelian group, let $sigma$ be the sum of its elements, and let $0 <= h <= k$. Then $S_(k-h) (A) = sigma - S_h (A)$. In particular $abs(S_(k-h) (A)) = abs(S_h (A))$.
] <lem-complement>

#proof[
  The map $U |-> A without U$ is a bijection from the $h$-element subsets of $A$ onto the $(k-h)$-element subsets, and $sigma(A without U) = sigma - sigma(U)$.
]

#proof(of: <cor-groups>)[
  By @lem-complement it suffices to treat $h = 4$, and part (1) is @thm-main.

  (2) Let $g in G$ be nonzero. Then $g$ has infinite order and $n |-> n g$ is an injective homomorphism $ZZ -> G$. For $A subset ZZ$ the set $g A = \{a g : a in A\}$ satisfies $abs(g A) = abs(A)$ and $S_4 (g A) = g S_4 (A)$, so every value in $#Rh (4, k)$ occurs in $G$. Conversely, let $A subset.eq G$ with $abs(A) = k$. The subgroup generated by $A$ is finitely generated and torsion-free, hence isomorphic to $ZZ^n$ for some $n$. Nathanson proved that for all positive integers $h$, $k$ and $n$, the $k$-element sets $B subset.eq ZZ^n$ have exactly the same sizes $abs(S_h (B))$ as the $k$-element sets $B subset ZZ$ @nathanson2026lattice[Theorem 1]. For completeness we give the short argument for $h = 4$. The set $D = A union S_4 (A)$ is finite, so there is $c in ZZ^n$ with $c dot y != 0$ for every nonzero difference $y$ of two elements of $D$, because finitely many hyperplanes do not cover $ZZ^n$. The homomorphism $phi(x) = c dot x$ is injective on $D$. So $phi(A) subset ZZ$ has $k$ elements and $S_4 (phi(A)) = phi(S_4 (A))$ has $abs(S_4 (A))$ elements, and @thm-main gives $abs(S_4 (A)) in [4k - 15, binom(k, 4)]$.

  (3) Let $t in [4k - 15, binom(k, 4)]$. By @thm-main and a translation there is a $k$-element set $A subset.eq [0, N]$ with $abs(S_4 (A)) = t$. Since $G$ has unbounded exponent, it contains an element $g$ whose order is infinite or exceeds $4N$. The map $n |-> n g$ is injective on $[0, 4N]$, which contains $A$ and $S_4 (A)$, so $g A$ has $k$ elements and $abs(S_4 (g A)) = t$. This is the argument of @nathanson2025problems[Theorem 3].
]

#proof(of: <cor-small>)[
  By @lem-complement we may assume $h = min(h, k - h)$. The cases $h <= 1$ are trivial, $h = 2$ is @nathanson2025problems[Theorem 6], $h = 3$ is the main theorem of @ng2026triple, and $h = 4$ is @thm-main. If $k <= 10$ and $h >= 5$, then $(h, k) = (5, 10)$, and this case is certified by explicit witnesses in @ng2026triple.
]

= Remarks and open problems <sec-remarks>

== Four points outside a block

For $r = 4$ and $m = k - 4 >= 4$ the cap is $U_4 (m) = 32m - 64$. So @thm-block says that, for every $k >= 8$, the $k$-element sets containing $k - 4$ consecutive integers have exactly the sizes in $[4k - 15, 32k - 192]$. At $k = 11$ this is $[29, 160]$: requiring seven consecutive integers excludes the sizes $161, dots, 330$, which occur in @thm-main.

== The exact value of $E(ell)$

The quadruples in the proof of @lem-E can be counted exactly. If $b_4 = ell$ and $g = ell - b_3$, then $b_2 = b_1 + g$ and $0 <= b_1 < ell - 2g$. Hence
$ E(ell + 1) - E(ell) = sum_(g >= 1) max(ell - 2g, 0) = floor((ell - 1)^2 / 4), quad E(ell) = sum_(j=0)^(ell-2) floor(j^2 / 4) tilde ell^3 / 12. $
The cruder bounds of @lem-E suffice for the proof.

== Why paired rows are specific to even orders

For $h >= 2$, say that an $n$-element set $G$ has pure deficit $d$ _of order $h$_ if $abs(S_j (G)) = binom(n, j)$ for $j < h$ and $abs(S_h (G)) = binom(n, h) - d$. The argument after the definition of pure deficits shows that every coincidence between $h$-fold sums of such a set comes from two disjoint $h$-element sets. Now replace $i eta$ by $phi(i) eta$ in @prop-rows, for any function $phi$. Two subsets $U != U'$ with equal sums have the same vector $c$, and $U without U'$ consists of the shifted points of $T without T'$ and the plain points of $T' without T$. So $abs(U without U')$ is even, and paired rows can produce pure deficits only of even order. In addition, for $h = 5$ the moving point would need deficits up to about $binom(q, 3)$ on $q$ points instead of $binom(q + 1, 2)$, since the analogue of @lem-moving has steps up to $1 + q + binom(q, 2) + binom(q, 3)$. A proof for $h = 5$ along the lines of this paper therefore needs a different family of sets with pure deficits.

== Open problems

+ Determine $#Rh (5, k)$ for $k >= 11$. It is known for $k <= 10$ (@cor-small) and claimed for $k >= 10^80$ @knowledgesense2026.
+ Decide whether $#Rh (h, k) = [h(k - h) + 1, binom(k, h)]$ for all $0 <= h <= k$. By @cor-small this holds whenever $min(h, k - h) <= 4$ or $k <= 10$, and it is claimed for $k >= (2h)^80$ @knowledgesense2026.
+ Find small witnesses. Nathanson asks to compute an integer $N$, and the least such integer, such that every value of $#Rh (h, k)$ is attained by a subset of $[0, N]$ @nathanson2025problems[Problem 3]. Problem 2 there asks the same for ordinary sums, and both questions are restated in @nathanson2026lattice[Problems 1 and 2]. Some such $N$ exists trivially, since $#Rh (h, k)$ is finite. The witnesses constructed here are very large, since each separated union multiplies the size of the elements. For $k >= (2h)^80$, Knowledge Sense claims witnesses in $[0, k^c]$ with an explicit exponent $c$ depending only on $h$ @knowledgesense2026[Theorem 1.1].
+ Rajagopal conjectured that his description of the sizes of ordinary $h$-fold sumsets holds for all $k > h$ @rajagopal2026[Conjecture 1.6]. For $h = 4$ it is known for large $k$ @rajagopal2026[Theorem 1.4] and claimed for $k >= 8^80$ @knowledgesense2026[Theorem 1.2]. Can the induction over the block length be adapted to ordinary sums?

= Formal verification <sec-formal>

Theorems @thm-main[] and @thm-block[] are formalized in Lean 4 with Mathlib, both at version `v4.36.0`, in the accompanying repository @ng2026fourfold. Following the layout of the Palomar registry @palomar2026, the file `Challenge.lean` states the results to be audited, with deliberate `sorry` placeholders. Omitting comments, its definitions and two of its three theorems read:

#block(width: 100%, breakable: false, inset: (x: 1em, y: 0.6em), stroke: (left: 1pt + gray), text(size: 8.5pt)[
```lean
namespace Fourfold

def sums (j : ℕ) (A : Finset ℤ) : Finset ℤ :=
  (A.powersetCard j).image (fun U => ∑ u ∈ U, u)

def block (m : ℤ) : Finset ℤ := Icc 0 (m-1)

def weight (q : ℕ) (B : Finset ℤ) : ℤ :=
  ((sums 4 B).card : ℤ) + (q : ℤ) * (sums 3 B).card +
    (q.choose 2 : ℤ) * (sums 2 B).card + (q.choose 3 : ℤ) * B.card + q.choose 4

theorem consecutive_spectrum_exact (m r t : ℕ) (a : ℤ) (hm : 1 ≤ m) (hk : 4 ≤ m+r) :
    (∃ A : Finset ℤ, A.card = m+r ∧ Icc a (a + (m : ℤ) - 1) ⊆ A ∧ (sums 4 A).card = t) ↔
      4*(m+r)-15 ≤ t ∧ (t : ℤ) ≤ weight r (block m) := by
  sorry

theorem fourfold_spectrum_exact (k t : ℕ) (hk : 4 ≤ k) :
    (∃ A : Finset ℤ, A.card = k ∧ (sums 4 A).card = t) ↔
      4*k-15 ≤ t ∧ t ≤ k.choose 4 := by
  sorry
```
])

Here `sums j A` is $S_j (A)$, `block m` is $I_m$ and `weight q B` is $W_q (B)$, so `weight r (block m)` is the cap $U_r (m)$ of @thm-block, stated through the actual sizes of the sumsets of the block. The closed formula for $m >= 4$ is proved separately (`weight_block_of_four`). Since $k >= 4$, truncated subtraction in `4*k-15` plays no role. The third theorem, `fourfold_spectrum_exact_with_three`, adds the condition $\{0, 1, 2\} subset.eq A$ to `fourfold_spectrum_exact`. The module `Fourfold.ExactSpectrum` proves all three. The file `comparator.json` names them together with the permitted axioms `propext`, `Classical.choice` and `Quot.sound`. With it, `lake comparator` checks that the proved theorems have exactly the statements of `Challenge.lean` and depend only on these axioms.

The hand-written development has about $3 thin 900$ lines in $34$ modules. @tab-lean matches the results of this paper with Lean declarations. The checkers and certificates for Propositions @prop-finite-deficits[] and @prop-layers[] occupy $70$ further modules with about $134 thin 000$ lines, almost all of them generated data. Every Boolean check on the certificate data is proved by `decide +kernel`, so the Lean kernel itself evaluates it. A soundness theorem, proved once, turns a successful check into the corresponding existence statement. No `native_decide` is used, so neither compiled code nor additional axioms are trusted. The scripts that generated the certificates are not part of the trusted base. Each module can also be replayed separately with `leanchecker`, and the repository lists the commands.

#figure(
  {
  set par(justify: false)
  set text(size: 8.5pt)
  table(
    columns: 3,
    align: (left, left, left),
    stroke: none,
    inset: (x: 5pt, y: 2.5pt),
    table.hline(),
    table.header([Result], [Lean declarations], [Module]),
    table.hline(stroke: 0.5pt),
    [@lem-interval], [`block_two_of_four`, `block_three_of_four`, `block_four_of_four`], [`Basic`],
    [@lem-lower], [`sums_four_lower_bound`], [`Bounds`],
    [@lem-add, @cor-cap], [`card_union_le_weighted`, `weight_bound_of_block`], [`Padding`, `Cap`],
    [@lem-separated], [`card_sums_separatedUnion`], [`SeparatedUnion`],
    [@lem-pad], [`exists_padded_profile`, `exists_padded`], [`Padding`],
    [@cor-combine], [`exists_separatedUnion_add_deficits`, `exists_separatedUnion_four_deficit`], [`Deficit`],
    [@prop-rows], [`exists_pureFourDeficit_balancedQuadruples`], [`PairDeficits`],
    [@lem-E], [`card_balancedQuadruples_step`, `cube_le_card_balancedQuadruples`], [`BalancedQuadruples`],
    [@prop-finite-deficits], [`pureFourDeficitThreshold_finite`], [`FiniteDeficits`],
    [@thm-deficit], [`pureFourDeficitThreshold_of_bounded`, `pureFourDeficitThreshold`], [`LargeDeficits`, `ExactSpectrum`],
    [@lem-moving, @prop-bridge], [`weight_block_step_of_four`, `weight_block_bridge_of_four`], [`Weighted`],
    [@lem-three], [`exists_tagged_block_profile`, `tuning`, `exists_tagged_extension`], [`TagProfile`, `Tuning`, `Tagged`],
    [@lem-one], [`padded_tuned_block`, `block_spectrum_few_outliers`], [`FewOutliers`],
    [@lem-reduction, @prop-bands], [`block_spectrum_total`, `smallBlockSpectra_of_finite`, `block_spectrum_outliers`], [`Threshold`, `SmallOutlierSpectra`, `Outliers`],
    [@prop-layers], [`smallBlockLayer_certificate`], [`SmallBlockCertificate`],
    [Theorems @thm-main[], @thm-block[]], [`fourfold_spectrum_exact`, `consecutive_spectrum_exact`], [`ExactSpectrum`],
    table.hline(),
  )},
  caption: [Results of the paper and the corresponding Lean declarations. All modules lie in the namespace and directory `Fourfold`. Several declarations state only the special cases used in the proof, or combine a result with its application. The formal interval lemma covers $j <= 4$, the formal padding lemma assumes a set of nonnegative integers, and the formal versions of @lem-three use the point $x = 100(4m + 1)$. The private lemma `padded_tuned_block` is the case $d <= 3$ of @lem-one, and `block_spectrum_few_outliers` derives the bands for $r <= 3$ from it. The reduction of @lem-reduction is split between `smallBlockSpectra_of_finite`, for $r <= 17$, and `block_spectrum_total`, for $r >= 18$.],
) <tab-lean>

The formal proof follows the argument above with one difference in organization. For $r = 4$ and $m >= 7$, the theorem `block_spectrum_outliers` uses a direct proof of the case of four points outside the block (`fourfold_block_spectrum`). It realizes the sizes up to $26m - 37$ by sets with three moving negative points and one further point on the right, and the sizes from $26m - 36$ to $U_4 (m)$ by the moving point and three tuned points (`block_upper_band`). The proof of @prop-bands instead inherits the sizes up to $U_3 (m + 1) = 20m - 28$ from the pair $(m + 1, 3)$ through @lem-reduction. For $m = 7$, the tuned points thus start at $113$ in the paper and at $146$ in Lean. The corollaries and the remarks of @sec-remarks are proved on paper only, with two partial exceptions. The case of four points outside a block is formalized directly for $k >= 11$ (`fourfold_consecutive_spectrum`), and `longest_block_layer` proves @cor-runs for $r = k - m >= 5$, $m >= binom(r, 2) + 3$ and $U_(r-1) (m + 1) < t <= U_r (m)$.

Two Python scripts, which use only the standard library and exact integer arithmetic, provide checks independent of Lean. One recomputes the profiles of the $483$ sets of @prop-finite-deficits and the coverage of all budgets $17 <= q <= 2047$. The other verifies the $505$ pairs mentioned in the proof of @prop-layers.

#heading(numbering: none)[Use of AI tools]

AI tools assisted with developing the proof, searching for the finite certificates, formalizing the proof in Lean, searching the literature, and preparing the verification materials and this manuscript: GPT 6.2 Astra and GPT 6.2 Sol through the Pi coding agent, and Claude Opus 5.5 through Claude Code. @sec-formal describes the formalization.

#bibliography("bibliography.bib", title: "References", style: "ieee")
