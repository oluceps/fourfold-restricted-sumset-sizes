# Two families with consecutive right extensions

Throughout, $n=|A|$ is the parent size, $k=n+1$ is the child size, and all intervals contain integers. Write $X=S_4(A)$ and $Y=S_3(A)$. For $u>\max A$ the extension size is

$$
F_A(u)=|X|+|Y|-|X\cap(u+Y)|.
$$

The $j$-element sums of an interval $[a,b]$ fill $[ja+\binom j2,jb-\binom j2]$ for $1\le j\le b-a+1$. Indeed, start with its smallest $j$ points and increment one point at a time, starting with the rightmost, until the largest $j$ points are reached. Every move increases the sum by one.

## Lengthening the observed parent

The translated right-extension winner at $n=10$ has a block $[18,20]$. Lengthen it while keeping the gaps to its right fixed. This gives the $n$-point set

$$
A_n=\{0,2\}\cup I\cup(n+R),\qquad I=[18,n+10],\quad R=\{14,17,19,23,24\}.
$$

**Proposition.** For every $n\ge24$, the set of all $F_{A_n}(u)$ for $u>\max A_n$ equals $[4n+50,7n+84]$.

First compute the sumsets. For triples, the five rows below lie in $S_3(A_n)$; for four-fold sums the five rows lie in $S_4(A_n)$. The notation $S_j(I)$ requires distinct elements of $I$ within a sum.

| Triple sums | Interval | Four-fold sums | Interval |
| --- | --- | --- | --- |
| $2+I$ (use $0,2$) | $[20,n+12]$ | $2+S_2(I)$ (use $0,2$) | $[39,2n+21]$ |
| $0+S_2(I)$ | $[37,2n+19]$ | $0+S_3(I)$ | $[57,3n+27]$ |
| $S_3(I)$ | $[57,3n+27]$ | $S_4(I)$ | $[78,4n+34]$ |
| $(n+23)+S_2(I)$ | $[n+60,3n+42]$ | $(n+17)+(n+23)+S_2(I)$ | $[2n+77,4n+59]$ |
| $(n+23)+(n+24)+I$ | $[2n+65,3n+57]$ | $(n+19)+(n+23)+(n+24)+I$ | $[3n+84,4n+76]$ |

For $n\ge24$ successive intervals in each column overlap or touch. The first lower endpoints are the true minima. A triple using any point outside $n+R$ has sum at most $(n+10)+(n+23)+(n+24)=3n+57$. The corresponding upper bound for four-fold sums is $4n+76$. Listing the subsets of $R$ whose sums exceed those cutoffs gives

$$
Y=[20,3n+57]\cup(3n+\{59,60,61,64,66\}),\qquad
X=[39,4n+76]\cup(4n+\{78,80,83\}).
$$

Hence $|Y|=3n+43$ and $|X|=4n+41$. For $u\ge n+26$, the interval $[u+20,u+3n+57]$ reaches at least $\max X$. The overlap therefore consists of all $x\in X$ with $x\ge u+20$. As $u$ increases by one, this count drops by zero or one until it reaches zero. At $u=n+26$, exactly $n+7$ elements of $X$ are below the cutoff, giving $F_{A_n}(n+26)=|Y|+n+7=4n+50$. The final value is $|X|+|Y|=7n+84$. The only remaining admissible shift is $u=n+25$. Relative to $u=n+26$ its overlap gains $n+45$ and loses $4n+83$, so its cardinality agrees. This proves exactness.

At $n=10$ direct enumeration gives $[87,142]$ and at $n=20$ it gives $[130,206]\cup[208,221]$. The small cases show why the threshold in the interval calculation matters. [Reproduction script](analyze.py)

## Three negative points

**Proposition.** For every $k\ge11$, every integer in $[4k-15,26k-141]$ is the size of the restricted four-fold sumset of a $k$-element integer set. A single parent of size $n=k-1$ in the construction has exact right-extension spectrum $[15n-66,26n-115]$.

We use one observation throughout. Suppose $X$ is an interval and the four largest points of $A$ are $a-3,a-2,a-1,a$. For $u\ge a+1$, every point of $u+Y$ exceeds $\min X$: the fourth smallest point of $A$ is smaller than $u$. Thus $F_A(u)=|X|+|\{y\in Y:y>\max X-u\}|$. At $u=a+1$ the cutoff is $3a-7$. The top four triple sums $3a-6,\ldots,3a-3$ all occur among the top four points. Each unit increase in $u$ adds zero or one to the count until all of $Y$ is included. The exact run is therefore $[|X|+4,|X|+|Y|]$.

Let $m=k-4=n-3\ge7$, $I=[0,m-1]$, and $A=\{-r,-q,-p\}\cup I$, where $0<p<q<r$. Keep $I$ fixed and move the three negative points in the following order. In all three stages $\max X=4m-10$. We check that $X$ stays an interval.

1. Take $p=1,\ldots,m-1$, $q=p+1$, $r=p+2$. Partition the four-sums according to their number of negative points. In order from three negative points to none the intervals are $[-3p-3,m-4-3p]$, $[-2p-2,2m-4-2p]$, $[1-p,3m-6-p]$, and $[6,4m-10]$. Consecutive intervals overlap or touch for the stated range of $p$.
2. Fix $p=m-1$, increase $q$ from $p+1$ to $3m-4$, and put $r=q+1$. For $B_0=\{-p\}\cup I$ the interval formula gives $S_2(B_0)=[-p,2m-3]$, $S_3(B_0)=[1-p,3m-6]$, and $S_4(B_0)=[3-p,4m-10]$. Using both, one, or neither of $-r,-q$ gives the intervals $[-2q-1-p,2m-4-2q]$, $[-q-p,3m-6-q]$, and $[3-p,4m-10]$. They overlap or touch since $q\le3m-4$ and $m\ge7$.
3. Fix $p=m-1$ and $q=3m-4$, and increase $r$ from $q+1$ to $7m-11$. With $B=\{-q\}\cup B_0$, the intervals from the previous step give $S_3(B)=[-p-q,3m-6]$ and $S_4(B)=[1-p-q,4m-10]$. Now $X=(-r+S_3(B))\cup S_4(B)$ is an interval since $3m-6-r\ge-p-q$.

The smallest four-sum is $-p-q-r$. Thus along these stages $|X|$ increases by three, then two, then one per move. Every parent has $|Y|\ge7$ from the triples of $I$ alone. Its right-extension interval $[|X|+4,|X|+|Y|]$ therefore overlaps the next parent's interval. At the start the parent is the interval $[-3,m-1]$, with $|X|=4n-15$. Its first extension has size $4n-11=4k-15$.

At the final parent $p=m-1,q=3m-4,r=7m-11$, we have $X=[16-11m,4m-10]$ and $|X|=15m-25$. To count its triple sums, write $Y=S_3(B)\cup(-r+S_2(B))$. Here

$$
S_2(B)=\{-p-q\}\cup[-q,m-1-q]\cup[-p,2m-3].
$$

These three pieces are disjoint and their translates by $-r$ all lie below $\min S_3(B)$ for $m\ge7$. Their sizes are $1,m,3m-3$ and $|S_3(B)|=7m-10$, giving $|Y|=11m-12$. Hence the final parent's run is $[15m-21,26m-37]=[15n-66,26n-115]$. Joining the runs from all three stages proves the assertion for $k$.

For $m=7$ the final parent is $\{-38,-17,-6,0,1,2,3,4,5,6\}$. Its four-fold sums form $[-61,18]$, and the 65 triple sums give an exact run $[84,145]$ after extension. The whole path starts at 29. The separate finite certificates fill the rest through 330 at $k=11$. [Certificates](data/k11_fourfold.txt)

## How far can four points outside an interval go?

Every child of the three-stage construction contains a block $I$ of $m=k-4$ consecutive integers and four other points. Partition its four-element subsets by the subset of these four other points that is used. This gives the structural upper bound

$$
|S_4|\le\sum_{i=0}^4\binom4i |S_{4-i}(I)|=(4m-15)+4(3m-8)+6(2m-3)+4m+1=32k-192.
$$

To attain the bound, translate $I$ to $[0,m-1]$ and take the other points to be $B,2B,4B,8B$ for $B>4m$. Distinct subsets of the four points give distinct multiples of $B$, and the interval sums added to them lie in $[0,4(m-1)]$. The three-stage construction above reaches $26k-141$. A second construction allows two classes of sums to overlap in any chosen number of values from zero to seven and fills the whole interval through $32k-192$. For $k=11$ it includes all the previously unaccounted targets between 145 and 160. [Full spectrum](spectrum.md) · [Lean proof](Fourfold/Spectrum.lean)
