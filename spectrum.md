# The four-fold spectrum with four points outside an interval

Let $k\ge11$. Among the $k$-element integer sets containing $k-4$ consecutive integers, the possible numbers of sums of four distinct elements are exactly

$$
[4k-15,32k-192]\cap\mathbb Z.
$$

Write $m=k-4\ge7$. Translation lets us prescribe the interval $I=[0,m-1]$. The goal is to realize $[4m+1,32m-64]$. The three-negative-point construction realizes $[4m+1,26m-37]$. The following second construction realizes $[20m-35,32m-64]$, so the ranges overlap. [Lower construction](families.md#three-negative-points)

## A baseline with steps of at most seven

Take $B_v=I\cup\{v\}$, where $m\le v\le4m-9$, and set

$$
T(v)=|S_4(B_v)|+3|S_3(B_v)|+3|S_2(B_v)|+|B_v|.
$$

For $j=2,3,4$, the two parts of $S_j(B_v)=S_j(I)\cup(v+S_{j-1}(I))$ are intervals. Moving $v$ one place to the right changes just one of the two intervals, adding at most one value to their union. It follows that $T(v+1)\le T(v)+7$. At $v=m$, $B_v$ is the interval $[0,m]$, and the four summands before weighting have sizes $4m-11,3m-5,2m-1,m+1$. Hence $T(m)=20m-28$. At $v=4m-9$ the two intervals for each $j$ are disjoint. Counting gives $T(4m-9)=32m-64$.

## Realizing each deficit from zero to seven

Fix $v$ and $d\in[0,7]$. Write $H=v+m-1=\max S_2(B_v)$ and set $s=H-2-d$. The pair sums contain the top $m$ positions $[v,H]$. The triple sums have minimum $3$ and contain $[3,9]$, by using only $I$. Consequently

$$
S_2(B_v)\cap(s+S_3(B_v))=[H+1-d,H],
$$

with the interval empty at $d=0$. In particular this intersection has size exactly $d$.

To make precisely this intersection affect the four-fold count, take $M=4m$, $x=100(M+1)$, $y=3x$, and $z=x+y+s$. Use the $m+4$ points of $A=B_v\cup\{x,y,z\}$. Group the four-sums according to which of $x,y,z$ are used. Each row is the indicated offset plus its restricted sums in $B_v$.

| Large points used | Offset | Remaining sums |
| --- | ---: | --- |
| none | $0$ | $S_4(B_v)$ |
| $x$ | $x$ | $S_3(B_v)$ |
| $y$ | $3x$ | $S_3(B_v)$ |
| $x,y$ | $4x$ | $S_2(B_v)$ |
| $z$ | $4x+s$ | $S_3(B_v)$ |
| $x,z$ | $5x+s$ | $S_2(B_v)$ |
| $y,z$ | $7x+s$ | $S_2(B_v)$ |
| $x,y,z$ | $8x+s$ | $B_v$ |

All remaining sums lie between $0$ and $4M$. Here $0\le s\le8M$ and $x>12M$, so rows attached to different multiples of $x$ are disjoint. Only the two rows at $4x$ overlap, in exactly $d$ values. This proves $|S_4(A)|=T(v)-d$.

For each $v$ we have therefore realized $[T(v)-7,T(v)]$. A target between $T(m)-7$ and $T(4m-9)$ is reached at the first $v$ for which $T(v)$ is at least that target: at the first index the claim follows from the starting bound, and at subsequent indices the jump is at most seven. This proves the upper band and completes existence.

## Necessity and example

For the upper bound, group all four-element subsets by which of the four points outside $I$ are used. Counting the distinct sums within each group gives at most

$$
|S_4(I)|+4|S_3(I)|+6|S_2(I)|+4|I|+1=32m-64.
$$

For the lower bound on any $k$-element integer set, start with four points and add the others in increasing order. Replacing each member of a maximizing old four-element subset by the new maximum gives four distinct sums greater than the old maximum. This gives at least $1+4(k-4)=4k-15$ sums.

At $k=11$, the exact interval with seven consecutive points is $[29,160]$. Small witnesses for the last fifteen values can also be obtained by appending $14,25,48,t-62$ to $[0,6]$ when $146\le t\le153$, and $16,29,54,t-57$ when $154\le t\le160$. Removing the consecutive-block hypothesis changes the problem: the finite unrestricted eleven-point certificates reach $330$. For general $k$, the structured witnesses prove that the unrestricted spectrum contains $[4k-15,32k-192]$; values above that band require other constructions. [Small Lean witnesses](Fourfold/BlockSeven.lean) · [Unrestricted eleven-point certificates](data/k11_fourfold.txt)
