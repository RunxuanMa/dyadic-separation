# Integer grids along the orbit of parameter two

The full grid at the packing endpoint on this orbit has **half-integral** horizontal width. The grids producing bulk square-root turns have **integral** width. We compare the two arithmetically, for both signs of the mismatch. The classification concerns the indicated grids only. It gives no a priori restriction of all discontinuities to such grids.

## 1. A second norm

Write $s=\sqrt3$, $\alpha=s/2$, $\lambda=2+s$ and
$$
 Z=M+sK=(1+s)\lambda^j,\qquad
 n=(M+1)(K+1)/2,\qquad \ell=MK/\sqrt{M^2+K^2}.
$$
Here $M,K$ are both odd by the recurrence and $sK-M=2/Z$. If $\lambda^j=P_j+sQ_j$ then
$n=(P_j+1)(P_j+2Q_j)$, using $P_j^2-3Q_j^2=1$. For $j=1,2,3,4$ this gives $12,120,1512,20482$. For all sufficiently large $j$ we have $T_n=1/\ell$ by [DiagonalWork](DiagonalWork.md), with
$M/2<\ell<\alpha K$ and $\ell-M/2=O(1/K)$.

Take **integers** $m,r>0$. Put
$$
 g=m-\alpha r,\quad b=1-\alpha n/m^2,\quad
 t_m(E)=1/(m-Eg^2/2),\quad \Delta=4m^2-3r^2=8mg-4g^2 .
$$
The variable $b$ is evaluated at the reciprocal integer, even if the spacing under test is $t_m(E)$. Set
$$
 X=2m-M,\quad Y=r-K,\quad d=X^2-3Y^2,\quad
 w=\frac Z{4m},\qquad u=\frac g{2m}.
$$
Then the following are exact.
$$
 \begin{aligned}
 1-b&=w^2+\chi/m^2,\qquad
 \chi=s(M+K+1)/4-1/(4Z^2)>0,\\
 X+sY&=4m(1-w-u),\qquad X-sY=2g+2/Z,\\
 d&=(1-w-u)(8mg+2/w).                                    \tag{1}
 \end{aligned}
$$
Indeed $Z^2-4sMK=4/Z^2$. The parity of $X$ implies $d\equiv1,2\bmod4$, so $d$ is never zero.

**Theorem 1.** Suppose $j\to\infty$, $b\to0$ through positive values and $g\to0$ through either sign. Then
$$
       mb\to\infty,\qquad bmg=\frac d4(1+o(1)).             \tag{2}
$$
The finite limits of $bmg$ are exactly the numbers $(x^2-3y^2)/4$ for integers $x,y$ with $x$ odd. In particular
$$
 \liminf_{g>0} bmg\ge 1/4,\qquad
 \liminf_{g<0} b|mg|\ge 1/2
$$
along the respective sequences, and both constants are best possible. For $b,g>0$ and $X+sY>0$, one also has $mg\ge 1/[8(1-w)]-1/(4w)$.

*Proof.* We have $m\sim Z/4$, $X>0$ and $X-sY\to0$. Since $d$ is a nonzero integer, $X+sY=2X-o(1)\to+\infty$. Thus $m(1-w)\to\infty$, and $\chi=O(m)$ gives $b\sim2(1-w)$ and $u=o(1-w)$. Now (1) implies $|mg|\to\infty$ and proves (2). In particular for a finite limit the integer $d$ must be eventually constant. The integer $-1$ cannot occur by reduction modulo three. For the finite positive estimate use $d\ge1$ and $1-w-u\le1-w$.

Conversely change both signs so $x+sy>0$ and set
$$
       X+sY=(x+sy)\lambda^{2l},\qquad
       2m=M+X,\qquad r=K+Y .
$$
Here $l\to\infty$ and $j-2l\to\infty$. The even unit powers preserve both parities. We have $X\asymp \lambda^{2l}=o(K)$,
$2g=(x-sy)\lambda^{-2l}-2/Z$, and $b\sim 2X/M>0$. This realizes each limit, including $1/4$ and $-1/2$ by $(x,y)=(1,0),(1,1)$. If $2l=\theta j+O(1)$ with $0<\theta<1$, then
$$
 m-\ell\asymp K^\theta,\quad |g|\asymp K^{-\theta},\quad
 T_n-t_m(E)\asymp K^{-2+\theta},\quad
 t_m(v)-t_m(u_0)\asymp K^{-2-2\theta}
$$
for bounded $E$ and fixed $u_0<v$. These comparisons use only the reciprocal spacings. They do not transfer fixed-hole theorems to shrinking holes. $\square$

The sharp positive case has an explicit converse. A positive element of $\mathbb Z[s]$ of norm one is $\lambda^i$ for some $i\in\mathbb Z$. Indeed multiply it by a unit power to put it in $[1,\lambda)$, then its rational coefficient is an integer in $[1,2)$. Modulo two multiplication by $\lambda$ interchanges coefficients. Thus when $bmg\to1/4$ under Theorem 1 we must eventually have $X+sY=\lambda^{2l}$ as above, since $X$ is odd, $X\to\infty$ and $X=o(K)$.

## 2. All grids at bounded mismatch cost

For $\beta=A+sB$ write $\bar\beta=A-sB$. At fixed positive hole fraction the appropriate label is
$$
                 \beta=(2m+sr)\lambda^{-j} .
$$
It is a pair of integers in the basis $(1,s)$. The Pell step gives the exact identities
$$
 4m=\beta\lambda^j+\bar\beta\lambda^{-j},\quad
 2g=\bar\beta\lambda^{-j},\quad
 \Delta=\beta\bar\beta,\quad d=(\beta-1-s)(\bar\beta-1+s).     \tag{3}
$$

**Theorem 2.** Fix $H,E_0>0$. If a genuine jump occurs at $t_m(E)$ with $|E|\le E_0$, $|mg|\le H$ and $m\to\infty$ along the orbit, only finitely many labels are possible. For all sufficiently large indices under these conditions they satisfy
$$
   1+s<\beta\le(1+s)/\sqrt{a_*},\qquad
   0<|\Delta|\le8H,\qquad
   \begin{cases}
    A\text{ even}&(j\text{ even}),\\
    B\text{ even}&(j\text{ odd}).
   \end{cases}                                             \tag{4}
$$
Here $a_*$ is the [midpoint threshold](../square/MidpointTransition.md). The sign of $g$ is that of $\Delta$. Conversely every fixed label satisfying the range and parity conditions in (4) gives integer grids with interior spacings at all sufficiently large allowed indices, with
$$
             b\longrightarrow b_\beta=1-(1+s)^2/\beta^2,
                 \qquad mg\longrightarrow\Delta/8 .           \tag{5}
$$
This converse concerns grid existence only. When $|\Delta|=8H$, the exact finite cutoff on $|mg|$ should be tested by $8mg=\Delta+4g^2$.

*Proof.* Interiority and the midpoint theorem imply
$$
 \ell<m-Eg^2/2,\qquad
 \alpha n/(m-Eg^2/2)^2>a_*-O(n^{-1/2}\log n).
$$
Thus $m\asymp K$ and both $\beta,\bar\beta$ are bounded by (3). The inverse change of basis gives a finite set of integer pairs. On a constant-label subsequence (5) holds, and the two bounds on $\beta$ follow, initially with a weak lower bound. Equality there would give $2m=M$, impossible by parity. The norm bound follows by discreteness, and $\lambda$ interchanges the coefficients modulo two. For the converse expand $\beta\lambda^j$ and use the strict lower bound in (4). $\square$

**Corollary 3.** For every fixed $H<1$ and bounded $|E|$, at most **one width per index** can support a jump in this test. The only candidates are as follows, with either row omitted if $|\Delta|>8H$.

| index | $2m+sr$ | $\Delta$ | limit of $\alpha n t_m(E)^2$ |
|---|---|---:|---:|
| even $j$ | $\lambda^{j+1}$ | $1$ | $2/\lambda$ |
| odd $j$ | $s\lambda^{j+1}$ | $-3$ | $2/(3\lambda)$ |

In particular, for **positive** $g$ and $mg\le .51$ all the indicated interior spacings on odd indices are jump-free for sufficiently large $j$. On even indices the only surviving width has $b\to2s-3>.46$. This rules out an application of the small positive cost test in [RowRepair, §1](https://github.com/RunxuanMa/dyadic-separation/blob/4f1e92c/papers/bulk-jumps/proofs/RowRepair.md) in the small-hole region on this orbit, even allowing different $m,r$ at each index.

*Proof.* By (4), $|\Delta|<8$. Reduction modulo four and three leaves only $1,4,-3$. Norm $1$ gives $\lambda^i$ with $i$ odd. Norm $4$ requires $r$ even, and gives $2\lambda^i$. Norm $-3$ requires $3\mid 2m$, and division by $s$ gives a positive unit, hence $s\lambda^i$ with $i$ even. Of the numbers $\lambda^d,2\lambda^d,s\lambda^d$ with integer $d$ in the range (4), only $\lambda$ and $s\lambda$ qualify. Indeed $1+s<\lambda<s\lambda<(1+s)/\sqrt{a_*}<2\lambda$ by $.13929<a_*<.13986$ and $(1+s)^2/(2\lambda)^2=1/(2\lambda)<.134$. This proves the table. Bounded $m$ cannot support any interior spacings at bounded $E$ as $j\to\infty$, since $|mg|\le H$ bounds $r$ as well. $\square$

For the purely arithmetic exclusion without the midpoint theorem, on odd indices and $0<mg\le.51$ the smallest limiting $b\ge0$ is $1-1/(2\lambda)=s/2$, from $2\lambda^{j+1}$. On even indices it is $2s-3$, from $\lambda^{j+1}$. Indeed any smaller limit would keep $m/K$ bounded above and bounded away from zero. The same finite-label argument then applies, omitting the upper bound on $\beta$ from the midpoint theorem.

## 3. Dense fixed grids and varying widths

Fix either parity of $j$. The limits $b_\beta$ for labels with $\beta>1+s$ and $\bar\beta>0$ are dense in $(0,1)$, even requiring both integer coefficients to be even. Indeed take $\beta=2(a-sq)$ with positive integers $q\to\infty$, choosing $a$ by the density of the fractional parts of $sq$. The conjugate then tends to infinity. This gives infinitely many different labels in any prescribed positive open band. Each label works for every sufficiently large allowed index, with its own fixed cost bound. The two coefficients may also be prescribed modulo two subject to the necessary parity in (4), by translating the dense set.

Thus for any fixed number of distinct such labels in the small-hole regime of [Paper VII](../turns/README.md), all the corresponding reciprocal integers are simultaneous global continuous square-root turns, each with a jump-free window of width comparable to $n^{-2}$. Indeed $mg$ for this finite list is bounded above and away from zero. By (5) the limits of $t_m(E)\sqrt n$ differ between labels. For a fixed interval as in [NineBands, Theorem 1](https://github.com/RunxuanMa/dyadic-separation/blob/4f1e92c/papers/bulk-jumps/proofs/NineBands.md), the same choice in its interior satisfies $0<g\le m^{-\epsilon}$ for any fixed $0<\epsilon<1$. Applying that branch result gives **nine more disjoint open windows per grid**, at the energies tabulated there, each with a genuine jump or a continuous downward turn. The initial jump-free window may be shortened to avoid all nine. These statements use the cited results with a fixed finite list, without interchanging the large-grid and small-hole limits.

For comparison one can count the available grids in much thinner bands. The following count is independent of results on optimal configurations.

**Proposition 4.** Uniformly for $U\ge2$, $0<G\le1/4$, the number of grids with $U\le2m-M<2U$ and $0<g\le G$ is
$$
                  \frac{UG}{s}+O\big(\log(2+UG)\big).           \tag{6}
$$
The same estimate holds for $-G\le g<0$. When $U\to\infty$, $U=o(K)$, all such grids have $b\asymp U/K$. In this regime there are none for $UG$ sufficiently small, and the order of magnitude is $UG$ for $UG$ sufficiently large.

*Proof.* There are $N=U/2+O(1)$ consecutive widths. Test $\{2m/s\}$ in an arc of length $h=2G/s$ at zero on the respective side. This fixes $r$ uniquely. The rotation by $2/s$ has bounded continued-fraction coefficients. A block of a convergent denominator $q_i$ has count $q_i h+O(1)$ uniformly in its start, by replacing the rotation by its convergent and moving the equally spaced points by at most $1/q_i$. Greedily take blocks of the largest denominator fitting the remainder until fewer than $1/h$ terms remain. Each denominator occurs $O(1)$ times, and all used denominators are between $c/h$ and $N$. Since $q_{i+2}\ge2q_i$, this costs $O(\log(2+Nh))$ errors. In the last block the distance between two orbit points is at least $c'h$ by bad approximability, so its contribution and its prediction are both $O(1)$. This proves (6).

In the stated thinner bands $b\sim2X/M$ uniformly. If $UG\to0$, then $X+sY=O(U)$ while $X-sY=2g+2/Z=o(1/U)$, contradicting the nonzero integer norm. The large-product assertion follows from (6). $\square$

The [integer checks](../../scripts/peak_paths/two_mesh.py) test the identities, the narrowest cost list and the thin-band examples. No spacing outside the tested grid families is excluded by the list. Even inside one surviving window it gives no bound on the number of discontinuities.
