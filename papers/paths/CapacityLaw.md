# A distribution law on the integers for near-capacity spacings

In the unit square define
$$
 s=\sqrt3,\qquad \alpha=s/2,\qquad
 \mathcal P(L)=L^2/\alpha+(1+1/s)L,\qquad
             d_n=\mathcal P(1/T_n)-n .
$$
We count actual integer populations, without assuming a Pell seed or a shape for their optimal packings. Since $\mathcal P$ is increasing, $d_n$ is the smallest possible value of $\mathcal P(1/t)-n$ among feasible spacings. In particular a true jump at a spacing with deficit at most $H$ requires $d_n<H$. The converse is not asserted.

## 1. Count, clusters and joint law

Let $X\to\infty$ and $H=H(X)\to\infty$ with $H=o(\sqrt X)$. Put
$$
            \mathcal A(X,H)=\{n\in\mathbb Z:X<n\le 2X,\ d_n\le H\}.
$$

**Theorem 1.** We have the asymptotic
$$
          \boxed{\quad \#\mathcal A(X,H)
                    \sim \tfrac32(\log 2)H^2 .\quad}                \tag{1}
$$
The eligible populations are covered by $\Theta(H)$ intervals of consecutive integers, each of length $O(H)$, separated by gaps of order at least $X/H$. All but $o(H^2)$ of the integers in the cover are eligible. The largest gap between eligible populations has order $X/H$, even including the two possible end gaps in the shell.

Here is the joint distribution. For $n$ in the sample let $M,k$ be the nearest integers to $2/T_n,2/(s T_n)$ and set
$$
 \begin{aligned}
  x&=n/X,& \Delta&=M-sk,& n_0&=\left\lceil(M+1)(k+1)/2\right\rceil,\\
  u&=\frac{k}{H}\left(\frac{\Delta_+}{2}
                        +\frac{(-\Delta)_+}{4}\right),&
  v&=(n_0-n)/H .
 \end{aligned}
$$
For a uniform draw from $\mathcal A(X,H)$ the following variables are asymptotically independent:
* $x$, with density $dx/(x\log2)$ on $[1,2]$,
* the sign of $\Delta$, with probability $2/3$ for negative and $1/3$ for positive,
* the pair $(u,v)$, uniform with density two on $u,v\ge0,\ u+v\le1$.

Also $d_n/H=u+v+o(1)$ except on a negligible fraction, and $n\bmod q$ for each fixed positive integer $q$ tends to the uniform law independently of these variables. In particular $d_n/H$ has limiting distribution function $t^2$ on $0\le t\le1$. For $H$ measured relative to $\sqrt n$ instead of $\sqrt X$ the small-deficit law reads
$$
  \#\{X<n\le2X:d_n\le h\sqrt n\}\sim \tfrac32 h^2 X
             \qquad (h\to0,\ h\sqrt X\to\infty).                   \tag{2}
$$
The weak limits of normalized counts at a fixed $h>0$ need not be assumed for this assertion.

See [PackingConstant](PackingConstant.md) for the sharp additive constant in the packing upper bound.

### Proof

For each candidate pair put $m=M/2$, $a=\alpha k$ and $L_0=\max(m,Mk/\sqrt{M^2+k^2})$. On the eligible sample $1/T_n\asymp\sqrt X$ by the capacity upper bound in Paper IV. [DefectCircles Theorem 1](DefectCircles.md) gives
$$
  |1/T_n-m|+|1/T_n-a|=O(H/\sqrt X),\quad
             1/T_n\ge L_0-o(H/\sqrt X),\quad n\le n_0+o(H).       \tag{3}
$$
In particular $|\Delta|=O(H/\sqrt X)$, $n=\alpha k^2+O(k)$ and $|n-n_0|=O(H)$. Conversely every population up to $n_0$ fits at side $L_0$ by deleting sites of the complete grid.

For any such pair of dimensions,
$$
 \begin{aligned}
  L_0&=a+\begin{cases}\Delta/2 &(\Delta>0),\\
                         \Delta/8+O(\Delta^2/k)&(\Delta<0),\end{cases}\\
  \mathcal P(L_0)-n_0&=k(\Delta_+/2+(-\Delta)_+/4)
               -\beta+O(|\Delta|+\Delta^2),\\
        \beta&=\tfrac12+\tfrac12\mathbf1_{\{M,k\text{ both even}\}} .
 \end{aligned}                                                      \tag{4}
$$
The linear coefficients follow by differentiating at $M=sk$ with $k$ fixed. The ceiling gives $\beta$ in $n_0=(Mk+M+k)/2+\beta$.

Thus necessity in (3) gives $v\ge-o(1)$ and $u+v\le1+o(1)$. Sufficiency includes all $v\ge0$, $u+v\le1-o(1)$ with a suitable vanishing tolerance by (4). In applying sufficiency we restrict to the population shell. The nearest integers for the packing optimum then agree with the given ones because the capacity upper bound and $\mathcal P(L_0)-n=O(H)$ imply $|1/T_n-L_0|=O(H/\sqrt X)$. For eligible $n\le n_0$ the two bounds give the stated estimate on $d_n/H$.

Here is the lattice count with errors uniform even for slowly growing $H$. Use coordinates
$$
                  y=k/\sqrt X,\qquad z=(M-sk)\sqrt X/H .
$$
The image of the integer lattice has covolume $1/H$ and admits a fundamental parallelogram of diameter $O(1/\sqrt H)$. Take two consecutive convergents $p_i/q_i$ of $s$ with denominators comparable to $\sqrt{X/H}$, using bounded partial quotients. The columns $(q_i,p_i)$ have determinant of absolute value one, and their images have the required size since $|p_i-s q_i|\le1/q_i$. Thus the count divided by $H$ tends to area on bounded Jordan measurable regions. The same proof gives the uniform residue law for the label pairs modulo any fixed integer. This argument avoids a logarithmic error relative to $H$.

For each pair, $v$ varies on a mesh of size $1/H$. The limiting count divided by $H^2$ is therefore $dy\,dz\,dv$. One can first take boxes and then approximate the bounded region from inside and outside. Restricting $n$ to one residue modulo $q$ simply changes the last mesh to $q/H$, with any translation allowed. The shell condition is $1<\alpha y^2\le2$ up to a vanishing error. Changing $z$ to $u$ on its two sides gives factors $4/y$ on the negative side and $2/y$ on the positive side. The boundary has measure zero, so the vanishing errors in the necessity and sufficiency tests have no effect. In particular the populations with $v<0$ are negligible. The constant in (1) is
$$
      6\int_{1/\sqrt\alpha}^{\sqrt{2/\alpha}}\frac{dy}{y}
               \int_{u,v\ge0,\ u+v\le1}du\,dv
        =\tfrac32\log2 .
$$
Using $x=\alpha y^2+o(1)$ gives the joint law. For (2) set $H=h\sqrt X$ and replace the triangle cutoff one by $\sqrt\alpha y$, giving $3\int \alpha y\,dy=3/2$ over the same interval.

To obtain the interval cover, group eligible populations by their label pair, taking the smallest integer interval covering each nonempty group. Its length is $O(H)$. All the integers added in the process satisfy the enlarged inequalities for $u,v$ from (3), so the sufficiency comparison shows that their number is $o(H^2)$. There is no assertion of exact contiguity at the ends of the intervals. There are $O(H)$ groups by the lattice estimate, and at least $c H$ by (1). Distinct eligible pairs have different $k$ since $|\Delta|=o(1)$, and their $k$ differ by at least $c\sqrt X/H$ by $\|s l\|_{\mathbb T}\gg1/l$. The formula
$$
             n_0=\alpha k^2+(s+1)k/2+O(H+1)
$$
therefore separates the intervals by at least $c' X/H$, since $H^2=o(X)$.

Finally every interval of $C\sqrt X/H$ consecutive $k$ contains an index with $|M-sk|\le c_1 H/\sqrt X$ for some integer $M$, given sufficiently large $C$ for any small fixed $c_1$. This follows from the largest-gap bound $O(1/l)$ for $l$ consecutive multiples of $s$ modulo one, by comparing a convergent block to an equally spaced grid. For small $c_1$ the full population $n_0$ has deficit less than $H$ by (4). Any interval in the population shell of length $C'X/H$ with $C'$ large enough contains such a full population, by the last display and the derivative $O(\sqrt X)$ of its polynomial part. This proves the claimed gap bounds. $\square$

## 2. The bounded-deficit spectrum

For a fixed nonzero **signed** integer $D=3k^2-M^2$, identify pairs with $M+sk>0$ up to multiplication by powers of $\lambda=2+s$. Use representatives whose forward terms have $M,k>0$. There are finitely many orbits for each signed norm, since one may require $\sqrt{|D|}\le M+sk<\lambda\sqrt{|D|}$ for a representative. The parities are exchanged by the matrix, so $\beta$ of (4) is constant on each orbit. Put
$$
                    b(D,\beta)=
       \begin{cases}D/(8s)-\beta,&D>0,\\-D/(4s)-\beta,&D<0.\end{cases}
$$

**Theorem 2.** For any fixed orbit and any fixed nonnegative integer $p$, the populations $n=n_0-p$ satisfy
$$
                1/T_n=L_0+o(1/k),\qquad
                        d_n=b(D,\beta)+p+o(1).                   \tag{5}
$$
Every sequence of increasing populations with $d_n$ bounded above has a subsequence of this form. More precisely, the set of finite accumulation points of $d_n$ is exactly the set of numbers $b(D,\beta)+p$ for these orbits and $p\ge0$.

For fixed real $h$ outside this discrete spectrum let
$$
             C(h)=\sum_{\text{orbits}}\#\{p\ge0:
                         p\in\mathbb Z,\ b(D,\beta)+p<h\}.
$$
Then, as $X\to\infty$,
$$
            \#\{2\le n\le X:d_n\le h\}
             = \frac{C(h)}{2\log\lambda}\log X+O_h(1).            \tag{6}
$$
In particular $C(0)=6$. For the six orbits this counts all sufficiently large terms of the full populations, with no deletions.

**Proof.** For $n=n_0-p$ the complete grid gives $1/T_n\le L_0$ and (4) gives a bounded capacity deficit at $L_0$. By the upper bound of Paper IV, $\mathcal P(1/T_n)\ge n-O(1)$, so $1/T_n\ge L_0-O(1/k)$. Thus the same nearest integers apply. Bounded $H$ in DefectCircles gives the sharper side lower bound in (5). In (4) replace $\Delta$ by $-D/(sk+M)$ to obtain the limit.

Conversely $d_n$ bounded above gives a bounded signed $D$, $n\le n_0$ exactly by Paper IV and $p=n_0-n$ bounded by the period estimates in (3). Hence only finitely many orbits and deletion counts occur, proving the subsequence claim. The displayed spectrum is locally finite since $\beta\le1$ and both positive costs grow at least as $|D|/(8s)$. For large enough $n$ the membership test at a fixed nonspectral cutoff is exact on each of the finitely many possible orbits and deletion counts. No two such lists have an infinite overlap, since the packing side in (5) then gives identical nearest integers and thus the same orbit and deletion count. On each list $n$ grows like a positive constant times $\lambda^{2j}$, giving (6).

At $h=0$ we need $p=0$. If both labels are even, divide them by two. For positive $D$ their divided norm parameter satisfies $0<D/4<2s$, hence is two or three since one is impossible modulo three. For negative $D$ it satisfies $0<-D/4<s$, hence is one in absolute value. If the labels are not both even we require $0<D<4s$ or $0<-D<2s$. Positive candidates one and four and negative candidate $-2$ are impossible modulo three. Five is impossible since $3k^2-M^2$ never equals one modulo four. Six and $-3$ are impossible modulo nine. This leaves $2,3,-1$. Each of $2,3,-1$ gives exactly one orbit. For $2,3$ this follows by reducing to $-k<M\le k$ as in AllLevels §3, giving $(1,1),(0,1)$. For $-1$ use the elementary unit argument there, giving $(1,0)$. The six values are therefore
$$
                         2,\ 3,\ -1,\ 8,\ 12,\ -4 .
$$
This proves the last claim. $\square$

For example, if $\mathcal J_h$ is the set of populations having a genuine jump **at a spacing with** $\mathcal P(1/t)-n\le h$, then (6) is an upper bound on $\#(\mathcal J_h\cap[2,X])$ at every nonspectral cutoff. At the integer cutoff $h=3$, [TwoAtoms](TwoAtoms.md), [FourOrbits](FourOrbits.md) and [Populations](Populations.md) certify four distinct orbits in this set. Their signed norms are $11,23,39,47$, with $p=0$ and $\beta=1/2$. The spacings used there have reciprocals $L_0+O(k^{-3})$ so (4) applies to the spacings themselves. The exact coefficient $C(3)=67$ for eligibility is computed by [capacity_law.py](../../scripts/peak_paths/capacity_law.py).

## 3. What the distribution requires of true jumps

Let $A(X)=\#\{2\le n\le X:J(n)>0\}$. Theorem 1 gives an unconditional restriction on any proposed distribution of this set. In a shell $(X,2X]$, at most
$$
                  (\tfrac32\log2+o(1))H^2
$$
different populations can contribute even one genuine jump at deficit at most $H$, under the hypotheses of (1). For example if the shell count $A(2X)-A(X)$ were comparable to $X/\log X$, any window $H=o(\sqrt{X/\log X})$ would account for only a vanishing proportion of those populations. If every sufficiently large population has a jump then almost all of them must have their **entire** jump set at deficits larger than any given $o(\sqrt X)$ cutoff. These last implications describe requirements on the hypothetical distributions. Theorems 1 and 2 do not place an upper bound on $A(X)$ beyond the specified windows.
