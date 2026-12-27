# Six population orbits and three square-root counts

Let $A_r(X)=\#\{2\le n\le X:J(n)\ge r\}$, $s=\sqrt3$, $\lambda=2+s$, $L=\lambda^2=7+4s$. For $c>0$ let $B_c$ be the populations with at least $c\sqrt n$ different genuine right drops of size greater than $c/\sqrt n$.

**Theorem.** For some absolute $c>0$,
$$
 A_1(X)\ge\frac{6\log X}{\log L}-O(1),\quad
 A_2(X)\ge\frac{4\log X}{\log L}-O(1),\quad
 \#(B_c\cap[2,X])\ge\frac{3\log X}{\log L}-O(1).                  \tag{1}
$$
Every sufficiently large open interval $(X,3.650712 X)$ meets $B_c$. More precisely the multiplier may be taken to be
$$
                \left(\frac{3+4s}{3s}\right)^2
                         =3.6507118289\ldots .                    \tag{2}
$$
For at least one jump the earlier guarantee $(X,2.80476 X)$ remains valid. The three explicit orbits for $B_c$ reach, modulo $2^d$ for every $d\ge4$, exactly
$$
                  5\cdot 2^{d-3}+S(d-4)                          \tag{3}
$$
classes, where $S(a)$ counts the squares including zero modulo $2^a$. The limiting proportion is $61/96$. In particular **every** class divisible by four modulo a power of two contains infinitely many populations with the square-root count, with the same $c$.

**Proof.** Use $n=(M+1)(k+1)/2$, $M+sk=U_i\lambda^j$ and all sufficiently large integer exponents. In increasing order take
$$
 (U_1,\ldots,U_6)=(-2+3s,\ 5(s-1),\ 1+2s,\ 3s,\ -1+4s,\ 3+4s).
$$
These are parameters $23,50,11,27,47,39$. The new sequence with $U_2$ is that of [FiveSites](FiveSites.md) shifted one exponent because $(s-1)\lambda=1+s$. The others are those in [FiveOrbits](FiveOrbits.md). As proved there the leading term in $n$ is $U_i^2\lambda^{2j}/(8s)$ with next term $U_i(1+1/s)\lambda^j/4$. The lists are therefore eventually disjoint and interlace, including across exponents since $U_6<\lambda U_1$. For $i=2,4,6$ we have the square-root conclusion, for $i=1$ at least two jumps and for $i=3,5$ at least one. This proves (1). Of the three successive multipliers on the square-root lists the largest limit is (2), and the positive linear term in the expansion gives approach from below. This proves the open interval assertion. One-jump coverage follows from [FourOrbits](FourOrbits.md).

By FiveOrbits the two earlier square-root sequences give all lifts of $2,3,4,7\bmod8$ and $S(d-4)$ more in $1\bmod16$. Start the new sequence at $(M,k)=(5,5)$ and put $F_r(x)=n_{4x+r}$ for $r=0,1,2,3$. Direct calculation gives
$$
\begin{array}{c|rrrr}
 r&0&1&2&3\\\hline
 F_r(0)&18&208&2688&36668\\
 \Delta F_r(0)\bmod256&192&152&0&200\\
 \Delta^2 F_r(0)/2\bmod128&32&64&96&64 .
\end{array}
$$
As in [Populations §4](Populations.md), coefficients from differences of order at least three are divisible by $128$ even after division by the factorial. The new values therefore lie in $2,0,0,4\bmod8$ respectively. Since $152/8$ is odd, $(F_1-F_1(0))/8$ is an odd multiple of $x$ plus twice an integral convergent series preserving congruences. It permutes every residue ring modulo a power of two. Thus the new classes are exactly all lifts of $0\bmod8$. This proves (3) and the limit by $S(a)/2^a\to1/6$. Invertibility of the Pell update modulo $2^{d+1}$ gives infinite repetition of every hit. For the weaker requirement $J(n)\ge1$ the union still reaches exactly $117/128$ of the classes for $d\ge7$.

The [rational regression checks](../../scripts/peak_paths/five_sites.py) include all cut pieces of 48 sample placements in [FiveBuild](FiveBuild.md), for 3,696 pieces in total. They check the support and comparison identities there. The separate [universal integer certificate](FiveTests.md) is used in the proof for arbitrary competitors. The sample placements play no part in establishing a finite-grid optimum.

These six sequences themselves have density zero. Neither (1) nor the proportion of residue classes in (3) estimates from above the number of populations with a jump. In particular absence from all six lists does not certify a population without jumps.
