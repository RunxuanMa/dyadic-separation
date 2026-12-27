# Counting complete square grids without a coprimality restriction

We now allow **all** positive values of $3k^2-M^2$ and all common divisors. The distribution is a statement about sequences, counted by a norm bound. It also gives jump-free intervals for real finite packings on a positive fraction of these sequences. It does not assert that the same fraction of integers $n$ have $J(n)=0$.

Use [CycleGrids (1)](CycleGrids.md). An orbit consists of all positive multiples by powers of $\lambda=2+s$, $s=\sqrt3$, of a seed $g(x+s y)$, where $y>0$, $d=3y^2-x^2>0$, $\gcd(x,y)=1$, $g\ge1$. Its norm parameter is $D=g^2d$. Take the grid limit first on each orbit. A **limiting drop** is an interior level $m$ where $R_g(m)>R_g(m+)$. It gives two different iterated limits of actual optimal scores. Whether it forces a genuine jump at some finite spacing requires additional information.

## 1. An exact list for the limit

On the primitive part of the seed let $a$ be the integer with $z=(s-a)/d\in(0,1)$ as in [AllLevels](AllLevels.md). Use the steps of [WindowOrder §1](WindowOrder.md) for this $z$. A level of order $h$ uses $p=\lfloor hz\rfloor$, $\delta=hz-p$, $K=1/\delta$ and
$$
        \theta=gd/(4s),\qquad m_h=\theta(gK-1)-ghK .
$$

**Theorem 1.** Apart from the lists below, an orbit has a limiting drop precisely when one of its representatives $B+s H$ satisfies
$$
                  B>H,\qquad 3-s<sH-B<6-2s .                      \tag{1}
$$
Such a representative contributes a drop of order $h=H/g$ at $m_h$. It is unique when it exists. For $g=1$ add all the exceptional entries of AllLevels Theorem 2. For $g\ge2$ add exactly the following entries.
$$
 \begin{array}{c|c|c|c|c}
  g&(x,y)&D&h\text{ from (1)}&\text{additional }h\\ \hline
  2&(0,1)&12&-&1\\
  2&(-1,2)&44&3&2\\
  3&(1,1)&18&-&1\\
  3&(0,1)&27&2&1\\
  4&(1,1)&32&-&1\\
  5&(1,1)&50&-&1\\
  5&(0,1)&75&2&1
 \end{array}                                                       \tag{2}
$$
In particular there are at most four signed interior drops on any orbit. For $D>75$ there is at most one.

### The steps after the first

Let $A$ denote the preceding inverse length in a step, $L=c-qz$ its upper error and $w=\theta L$. On every step with $h\ge2$ the exact formula of CycleWindows gives
$$
 \begin{aligned}
 r&=g(hK-AK+\tau AK),\quad 0\le\tau\le1,\\
 \mathcal M_g(r)&=m_h+gAK(w\tau^2-\tau+1-w).
 \end{aligned}                                                      \tag{3}
$$
The same applies to $h=1$ when $g$ is odd. The $w$ values are nonincreasing and avoid $1/2,1$ by irrationality. By the two roots at $m_h$ and the subsequent endpoint values, the exact test and size for these steps are
$$
         \tfrac12<w<1,\qquad R_g(m_h)-R_g(m_h+)=gAK(2-1/w).        \tag{4}
$$
Indeed when $w<1$ the preceding endpoint is higher and no later step exceeds $m_h$. When $w>1$ either the next step reaches a higher level, or $m_h$ is the maximum of the profile. For this last point the first step even with $g$ even has upper bound (5) of CycleWindows. It cannot hide a higher level if the step of order two or higher has $w>1$.

For $h\ge2$ use the arithmetic proof of AllLevels with $d$ in place of its $D$. Set
$$
 b=dp+ha,\quad v=dc+qa,\quad E=sh-b=d\delta,\quad \epsilon=v-sq=dL .
$$
The identities give integers
$$
 d_*=(v^2-3q^2)/d\ge2,\quad C=(vb-3qh)/d\le1,\quad
 d_*h=Cq+v,\quad d_*b=Cv+3q,\quad d_*\mid C^2-3 .
$$
At $(d_*,C)=(2,1)$ we have $q=b-h$, $v=3h-b$, $\epsilon=(1+s)E$ and $(b,h)$ is a representative of the primitive orbit. Test (4) is (1) for $B=gb,H=gh$. Conversely a representative with (1) gives these $q,v$, integral $p,c$ by the lattice congruences and $hc-qp=1$, $\delta=1/(b+sh)$. It gives a recorded step by the determinant-one bracketing argument of [RegularLevels §4](RegularLevels.md). Uniqueness follows since successive positive values of $sH-B$ differ by a factor $\lambda>2$.

Otherwise $q(d_*-C-s)<\epsilon<4s/g$ gives $gq\le25$, $d_*\le9$, $C\ge-6$. For $g\ge2$ repeat the finite test of AllLevels with $2s<g(v-sq)<4s$. The only tuple $(g,q,v,d_*,C,d,h,a)$ is
$$
                         (2,1,5,2,-1,11,2,-6).
$$
This gives the second row of (2). The integer enumeration is given in [cycle_counts.py](../../scripts/peak_paths/cycle_counts.py).

### The first step and the even correction

For $g\ge2$ put $w_0=\theta(1-z)$. If $w_0>1$, then throughout $r<g/z$ the upper bound (5) of CycleWindows gives a strictly smaller parameter than the attainable right endpoint. Thus this part cannot contribute a drop. To have $w_0<1$ requires
$$
           s<v_0=d+a<s+4s/g,\qquad d\mid v_0^2-3,\qquad d>v_0-s .
$$
Since $d\ge2$, $v_0=2$ is impossible, so $g\le5$. The possible primitive norms and $v_0$ are $(2,3),(3,3)$ for $2\le g\le5$ and $(11,5)$ for $g=2$. Indeed $v_0\le5$ and $6,13,22$ cannot be primitive norms, by reduction modulo nine or three. These give respectively the primitive seeds $(1,1),(0,1),(-1,2)$, uniquely by AllLevels §2. Odd $g=3,5$ now gives the entries of (2) by (4).

For even $g=2l$ let $u=z/2$. On $0\le r=lR\le g/z$ we must use
$$
                  \mathcal M_g(r)=\theta(l-1)+l(\theta\mathcal D_u(R)-R)
$$
with (3)–(4) of [CycleWindows](CycleWindows.md). The first segment is a single strictly convex quadratic if $u>1/4$. If $u<1/4$, the only possible extra maximum before $1/u$ away from zero is the join at $1/(u+1/2)$. The other interior join is the maximum of the two adjacent quadratic formulas near it, so cannot be a local maximum. The left derivative of $\theta\mathcal D_u(R)-R$ at $1/(u+1/2)$ is $\theta(1-2u)-1=w_0-1<0$. Thus the only possible drop on this part is at $1/u$. The left derivative there is $2\theta(1-u)-1$ and the endpoint value minus the value at zero is $l(\theta(1-u)-1)/u$. As all later endpoint values are strictly decreasing, the test is exactly
$$
                              1/2<\theta(1-u)<1 .
$$
For the five even cases with $w_0<1$, this keeps $g=2,d=3$ and $g=4,d=2$ only. It adds order one at $D=12$ and removes order one at $D=44,48$ compared with applying the uncorrected rule (4). All retained drops have the asserted order and the mass $ghK$ there. This proves Theorem 1. $\square$

## 2. Exclusion for finite grids

**Theorem 2.** For $D>75$ there is at most one interior parameter at which actual jumps can accumulate in the range
$$
                     \ell t\ge1-c/N                               \tag{5}
$$
for some $c>0$ depending on the orbit. More precisely, any sequence of jumps in (5) with $j\to\infty$ has bounded parameters. Each limit is either the positive limiting packing endpoint $m_*$ or $m_h$ from a representative $B+sH$ of the orbit with
$$
      B>H,\qquad 1<E'=sH-B<6-2s,\qquad D>2sH+E' .                  \tag{6}
$$
Here again $h=H/g$. The necessary candidate has negative parameter precisely when $D<4sH+E'$. If there is no negative candidate, there are no genuine jumps in $(0,T_n)\cap[(1-c/N)/\ell,1/\ell]$ for all sufficiently large terms.

**Proof.** For $g=1$ this follows from RegularLevels §4. For $g\ge2$ the first step has $w_0>1$ by the preceding list. Thus $m_*>0$, attained at mass at least $g/z$. Apply CycleGrids Theorem 2. All possible interior limits must have $w<1$, $h\ge2$ and
$$
                     gd>2sh+E,
$$
since equality in (4) of CycleGrids would give an integer equal to $3sh$. Equality $m_h=0$ would require an integer equal to $5sh$. For $2w>1$ Theorem 1 gives (6). In fact in the ordinary case $\delta=E/d$ and $D=2sH E'-(E')^2$, so the last inequality implies $E'>1$.

For $2w<1$ the same arithmetic as before gives $0<g\epsilon<2s$. Outside $(d_*,C)=(2,1)$ we have $gq\le12$ and
$$
   d_*=\frac{\epsilon(2sq+\epsilon)}{d}
          <\frac{2s(q+1/g)}h\le2s ,
$$
so $d_*=2,3$. Also $C\ge-3$. There is no admissible tuple. The test in cycle_counts uses just the integer identities, the bounds on $g,q,d_*,C$, the opposite signs of the two approximants and $gd>2sh+E$. At $(2,1)$ we have $E'=gE<3-s$, giving (6). The ratio of the ends of the open strip in (6) is less than $\lambda$, so it contains at most one representative. The asserted sign and the interval exclusion follow. $\square$

## 3. Distribution and congruences

Count all orbits with $0<D\le Y$, one per orbit. Write $\mathcal N(Y)$ for their number. Then
$$
             \mathcal N(Y)=\frac{\log\lambda}{2s}Y+O(\sqrt Y+1).
$$
The proof is the area calculation of AllLevels Theorem 3 on a fundamental region, now without a common divisor sieve. The proportions with a limiting drop, a positive limiting drop, an interior candidate in (6), and a negative candidate in (6), respectively, are
$$
 \begin{array}{c|c|c}
 \text{event}&\text{limiting interval of }E'&\text{limiting proportion}\\ \hline
 \text{drop}&(3-s,6-2s)&\log2/\log\lambda\\
 \text{positive drop}&(2,6-2s)&\log(3-s)/\log\lambda\\
 \text{candidate}&(1,6-2s)&\log(6-2s)/\log\lambda\\
 \text{negative candidate}&(1,2)&\log2/\log\lambda
 \end{array}                                                       \tag{7}
$$
Thus a proportion tending to $1-\log 2/\log\lambda=.473675\ldots$ is certified free of **finite** jumps throughout the interval below the reference in Theorem 2. This counts the guarantee, leaving open what happens on the orbits where the necessary test passes.

Here are additional details on the distribution. For any strip $0<a_0<E'<a_1$ with $a_1/a_0<\lambda$, count by the representative $B+sH$ in the strip. Equidistribution of $sH$ modulo one, applied on rectangles in $(H/Y,E')$ as in AllLevels, gives the limiting joint density of $(D/Y,E')$ with respect to **all** orbits:
$$
        \frac{dx\,de}{e\log\lambda},
                   \qquad 0<x<1,\quad a_0<e<a_1 .                 \tag{8}
$$
There is no coprimality factor. Indeed $D=2sH E'-(E')^2$, and only bounded $H$ can fail $B>H$. The sign and extra inequalities in (6) change cutoff values by $o(1)$ as $H\to\infty$, proving (7). For each fixed modulus the pair $(B,H)$ is asymptotically uniform modulo that modulus, independently of (8), by using each progression separately. Conditional on any fixed common divisor $g$, (8) is unchanged by the primitive count of AllLevels applied on $(a_0/g,a_1/g)$. The common divisors have limiting weights $1/(g^2\zeta(2))$, by the area count for each fixed $g$. These weights sum to one.

The relative loss $[R_g(m_h)-R_g(m_h+)]/R_g(m_h)$ at ordinary drops still has the exact limiting law in [WindowOrder (12)](WindowOrder.md). Indeed (4) gives $(A/h)(2-1/w)$, with $A/h=(B+sH)/(\lambda H)$ and $w=E'/(6-2s)$. The common divisor cancels. In particular the median fraction lost of the **gain** over $X$ tends to $.54372886\ldots$.

### A way to count the integer populations themselves

For each fixed $Y$, take all integers $2\le n\le X$ produced by complete grids on the orbits in the cutoff, with $M,k>0$. Let $X\to\infty$ first and then $Y\to\infty$. Each orbit contributes
$$
                 (\log X)/(2\log\lambda)+O_Y(1)
$$
populations, and different orbits overlap only finitely for fixed $Y$. Indeed for a fixed representative $b_0+s h_0$ the populations are asymptotic to $(b_0+s h_0)^2\lambda^{2j}/(8s)$. Infinite overlap would require bounded index differences and then, after extraction, an exact unit ratio of the representatives. Thus (7) gives the same proportions for this iterated sample of integer populations. In particular the certified interval of Theorem 2 applies to all but a bounded initial part of each selected orbit, with a common $c$ for any fixed finite selection.

For **each** row of (7) and also for all orbits, the residues of these populations modulo any fixed $m$ have the law of
$$
          \left\lceil\frac{(U+1)(V+1)}2\right\rceil \bmod m          \tag{9}
$$
for independent uniform residues $U,V$ modulo $2m$. Indeed the grid labels advance by the integral matrix $\left(\begin{smallmatrix}2&3\\1&2\end{smallmatrix}\right)$ of determinant one. Modulo $2m$ all its orbits have periods dividing a fixed common period. For fixed $Y$ the long runs in $j$ average over these periods. Then (8) gives uniform initial pairs for each strip, and the fundamental region gives uniform pairs for the unrestricted sample. Every power of the matrix preserves this uniform law. The ceiling depends only on the two residues.

For example the proportion of **even** populations is $5/8$. Both odd labels give an even population and in the other three parity pairs the two outcomes are equally frequent. For an odd prime $p$, the mass at residue $b$ is
$$
           \frac{p-1}{p^2}
          +\frac{3}{4p}\mathbf1_{\{b=0\}}
          +\frac{1}{4p}\mathbf1_{\{2b=1\}} .                       \tag{10}
$$
In fact each pair of parities is independent of the labels modulo $p$. The product of two independent uniform residues has $2p-1$ preimages at zero and $p-1$ elsewhere. In the even-even case we add one to the product of the incremented labels before dividing by two. This proves (10).

These residue laws concern the eligibility tests in the high-density grid problem. They include many composite populations and assign nonzero weight to every residue class. The confirmed finite jumps on four specific orbits have a different count, given by [FourOrbits §6](FourOrbits.md). Neither sample represents a uniform draw from $2,\ldots,X$.
