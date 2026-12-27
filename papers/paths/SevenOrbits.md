# A population with a genuine jump between $X$ and $2X$

## 结论及其范围

在充分大的实数 $X$ 与 $2X$ 之间，必有一个整数点数 $n$，使正方形的最优距离和发生真正的右跳降。上端还可以改成 $1.78856 X$。如果要求同一点数至少有 $c\sqrt n$ 个真跳，且每个跳幅都大于 $c/\sqrt n$，则可把上端取为 $2.32802 X$。常数 $c>0$ 与 $X$ 无关。

这里的新增数列是
$$
        M+\sqrt3 k=(1+4\sqrt3)(2+\sqrt3)^j,\qquad n=(M+1)(k+1)/2 .
$$
它和以前的 $(-1+4\sqrt3)(2+\sqrt3)^j$ 有相同的参数 $47$，却给出两条不同的点数序列。新数列的[证明](NineSites.md)同时处理九位置中两类竞争构型，允许极短区间内有连续下降。整数核验只处理证明中特定的有限不等式。

把所有整数排成一行，给有真跳的点数涂红。这个结论限制了连续不见红点的区间能有多长。七条显式数列本身到 $X$ 为止只有对数多个点。它们之外的整数仍可能大量有跳。还不知道红点的自然密度，甚至还不知道是否有无穷多个不涂红的整数。下述模类比例只描述七条数列在算术级数中的覆盖面。

## Theorem and proof

Use $s=\sqrt3$, $\lambda=2+s$, $L=\lambda^2=7+4s$. Define $A_r(X)=\#\{2\le n\le X:J(n)\ge r\}$, and let $B_c$ be the set of populations having at least $c\sqrt n$ different genuine right drops of size greater than $c/\sqrt n$. There is an absolute $c>0$ such that
$$
 \begin{split}
 A_1(X)&\ge 7\log X/\log L-O(1),\\
 A_2(X)&\ge 5\log X/\log L-O(1),\\
 \#(B_c\cap[2,X])&\ge 4\log X/\log L-O(1).
 \end{split}                                                       \tag{1}
$$
In particular the last right side is a lower bound, with a threshold depending on $r$, for $A_r(X)$ for every fixed $r$. Every sufficiently large open interval
$$
        \left(X,\left(\frac{1+4s}{-1+4s}\right)^2 X\right)
$$
contains a population with at least one genuine jump. Every sufficiently large
$$
        \left(X,\left(\frac{1+4s}{3s}\right)^2 X\right)
$$
meets $B_c$. The multipliers are $1.78855945\ldots$ and $2.32801505\ldots$ respectively.

Indeed take $n=(M+1)(k+1)/2$ with $M+sk=U_i\lambda^j$, now in increasing order
$$
      (U_1,\ldots,U_7)=(-2+3s,\ 5(s-1),\ 1+2s,\ 3s,\ -1+4s,\ 1+4s,\ 3+4s).
$$
The orbit $U_6$ is [NineSites](NineSites.md) and the others are [SixOrbits](SixOrbits.md). The seven have at least one jump eventually, the five indexed by $1,2,4,6,7$ have at least two and the four indexed by $2,4,6,7$ belong to $B_c$ by choosing the minimum of four constants. Since $U_7<\lambda U_1$ the seven lists interlace eventually by
$$
 n=\frac{U_i^2\lambda^{2j}}{8s}
                +\frac{(1+1/s)U_i\lambda^j}{4}+O(1).
$$
This also proves eventual disjointness and (1). In both interval assertions the limiting ratios between neighbors are the squares of the successive ratios of the indicated $U_i$, including the next exponent at the end. The largest is the displayed one in each case. The positive linear term makes the ratios approach these limits from below. This last detail permits open intervals also at the exact multipliers.

### Arithmetic progressions

The four displayed square-root orbits together reach exactly
$$
                      3\cdot2^{d-2}+S(d-4)                         \tag{2}
$$
residue classes modulo $2^d$ for every $d\ge4$, where $S(a)$ counts the squares including zero modulo $2^a$. The proportion tends to $73/96$. In particular every class $5\bmod 8$ and every lift of it modulo a higher power of two contains infinitely many populations in $B_c$. For the full seven orbits the proportion remains $117/128$ for $d\ge7$.

For the new orbit write $F_r(x)=n_{4x+r}$ for $0\le r\le3$. We have
$$
 \begin{array}{c|rrrr}
 r&0&1&2&3\\\hline
 F_r(0)&5&75&924&12420\\
 \Delta F_r(0)\bmod256&56&208&48&136\\
 \Delta^2F_r(0)/2\bmod128&112&80&80&112 .
 \end{array}
$$
By the difference estimates of [Populations §4](Populations.md), the higher Newton coefficients after factorial division are multiples of $128$. Thus the image is in $5,3,4,4\bmod8$ respectively. Also $(F_0(x)-5)/8$ is an odd multiple of $x$ plus twice a convergent integral series preserving congruences, so permutes every ring modulo a power of two. Exactly the lifts of $5\bmod8$ are new among the four square-root orbits by SixOrbits (3). Those lifts were all already reached for one jump. Infinite repetition follows from invertibility of the Pell update modulo $2^{d+1}$, and $S(a)/2^a\to1/6$ gives the limit. $\square$

The [integer inequality](NineLoads.md) and [rational regression checks](../../scripts/peak_paths/nine_sites.py) have separate purposes. The former applies to arbitrary competing paths. The latter check the constants, initial differences, dyadic images for $7\le d\le15$ and 3,776 cut intervals of 64 placements of the two constructions in [NineBuild](NineBuild.md). No tested finite population is used to extrapolate a jump.
