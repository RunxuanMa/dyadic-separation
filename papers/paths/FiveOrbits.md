# Five orbits of populations with genuine jumps

Write $A_r(X)=\#\{2\le n\le X:J(n)\ge r\}$. For $c>0$ let $B_c$ be the set of populations $n$ having at least $c\sqrt n$ distinct interior right drops of size greater than $c/\sqrt n$. An absolute $c>0$ satisfies the following conclusions.

1. With $\lambda=2+\sqrt3$ and $L=\lambda^2$ we have
$$
 \begin{split}
 A_1(X)&\ge 5\log X/\log L-O(1),\\
 A_2(X)&\ge 3\log X/\log L-O(1),\\
 \#(B_c\cap[2,X])&\ge 2\log X/\log L-O(1).
 \end{split}                                                       \tag{1}
$$
2. Every sufficiently large $(X,GX)$ contains an integer of $B_c$, with
$$
                  G=\left(\frac{\lambda\,3\sqrt3}{3+4\sqrt3}\right)^2
                         =3.8152020\ldots <4.                     \tag{2}
$$
For a single jump the bound of [FourOrbits](FourOrbits.md) is still smaller, $2.804757$ suffices.
3. For every $d\ge4$ the two orbits giving the square-root bound reach exactly
$$
                 2^{d-1}+S(d-4)                                  \tag{3}
$$
different classes modulo $2^d$, with $S(j)$ the number of squares, including zero, modulo $2^j$. The proportion tends to $49/96$. **Every one** of these classes contains infinitely many members of $B_c$, with the same $c$ for all classes and moduli. For the five orbits together the proportion reached is $117/128$ for $d\ge7$.

## Proof

Use $s=\sqrt3$ and $M+sk=U_i\lambda^j$, $n=(M+1)(k+1)/2$, with the following five values in increasing order.
$$
   U_1=-2+3s,\quad U_2=1+2s,\quad U_3=3s,\quad
   U_4=-1+4s,\quad U_5=3+4s<\lambda U_1 .
$$
The norm parameters $3k^2-M^2$ are $23,11,27,47,39$, respectively. For $U_1$ use [TwoAtoms](TwoAtoms.md) and FourOrbits, for $U_2$ use TwoAtoms, for $U_3$ use [SixSites](SixSites.md), for $U_4$ use FourOrbits and for $U_5$ use [Populations](Populations.md). Each theorem holds on the whole tail of the corresponding sequence of exponents. Both parities occur in the proofs. Take the smaller of the constants on the two square-root orbits, decreasing it once if necessary. In particular this is the same population at each of its many spacings.

The formula in TwoAtoms §7 is
$$
 n_{i,j}=\frac{U_i^2}{8s}\lambda^{2j}
                 +\frac{U_i(1+1/s)}4\lambda^j+O(1).
$$
Consequently the five lists are eventually disjoint and interlace. Each contributes $\log X/\log L+O(1)$ populations up to $X$, proving (1). For the two square-root orbits the two successive ratios tend to $(U_5/U_3)^2=3.6507118\ldots$ and $G$. The positive linear term makes each approach its limit from below, by expanding the ratio. This proves the open interval assertion (2). The orbits in (1) by themselves have density zero.

For (3), [Populations §4](Populations.md) supplies all lifts of $2,3\bmod8$ and $S(d-4)$ classes lying in $1\bmod16$. On the new orbit $U_3$ use exactly the same matrix for the increment by four in the exponent. Put $F_r(t)=n_{3,4t+r}$, $a_r=\Delta F_r(0)$, $u_r=\Delta^2 F_r(0)/2$. Here the first subscript of $n$ numbers the orbit. Direct integer calculation gives
$$
\begin{array}{c|rrrr}
 r&0&1&2&3\\\hline
 F_r(0)&2&35&407&5372\\
 a_r\bmod256&0&112&120&248\\
 u_r\bmod128&16&80&48&112
\end{array}
$$
Thus the values stay in $2,3,7,4\bmod8$ respectively, and $r=2,3$ reach all lifts of $7,4\bmod8$. Indeed after subtracting the constant and dividing by eight, the integral power series of Populations §4 is an odd multiple of $t$ plus twice an integral series preserving congruences. Differences preserve the valuation, so the values permute every residue ring. All hits recur by invertibility of the Pell matrix modulo $2^{d+1}$. This proves (3), since $S(j)/2^j\to1/6$. The new classes were all already reached by the four-orbit union for the weaker requirement $J(n)\ge1$, proving the last assertion. The leading-digit prescription of Populations §4 also applies within every fixed class by the same argument.

The [integer replay](../../scripts/peak_paths/six_sites.py) checks the table, the inequalities on constants, sample dyadic images, and the cut identities of SixGrid §7 on 45 placements, using all 1,845 constant pieces of the three layers. Those sample checks concern the reference masses and first correction, without an assertion of optimality at the sample populations.

## What this count measures

Consider the subset certified by the two square-root constructions. The limiting upper-to-lower ratio of consecutive members is bounded by (2), while the number up to $X$ grows only logarithmically. Thus a uniform bound on successive ratios is compatible even with very thin distribution. For the full set $\{n:J(n)>0\}$ we only have the lower and gap bounds above. Neither the proportion of dyadic residue classes reached nor the count [by capacity deficit](CapacityLaw.md) supplies an upper bound on this full set. In particular there is no conclusion here that infinitely many populations have $J(n)=0$, or that only finitely many do.
