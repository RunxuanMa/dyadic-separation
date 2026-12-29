# Separating the two ends of the height window on almost all ordinary orbits

The physical minimum set used for counting bands also gives a sieve on **seeds**. The comparison of two different ends of the time window introduces a rational point of controlled denominator after taking the residue in horizontal wall units. We can exclude closeness of this point to a sparse set of physical sums for all exponents at once.

## 1. The arithmetic sieve

Put $s=\sqrt3$, $\lambda=2+s$. Use the primitive ordinary even strip of [EvenReturns (1)](EvenReturns.md), with $M+sk=(b+sh)\lambda^j$ and $D=3h^2-b^2$. Let $K$ be the minimum set of $\Phi$ on the physical unit torus. Use the two coordinates $x,y$ of a point of $K$ in $[0,1]$. The set avoids the walls by [PhysicalPrices §1](PhysicalPrices.md). Write $\|t\|$ for distance to the nearest integer and put, for large positive $D$,
$$
      H(D)=\lfloor(\log D)^{1/4}\rfloor,\qquad
      L(D)=\lfloor\exp(\sqrt{\log D})\rfloor .
$$
Use the set $\mathcal T_D$ of all real numbers
$$
           s v_0+\sum_{\nu=1}^m (u_\nu y_\nu+s v_\nu x_\nu),
       \qquad (x_\nu,y_\nu)\in K,\qquad 0\le m\le H(D),           \tag{1}
$$
where all coefficients are integers of absolute value at most $L(D)$, allowing repetitions, zeros and both signs.

**Theorem 1.** Except for at most $\exp(O((\log Y)^{3/4}))$ positive integers $D\le Y$, one has
$$
  \boxed{\displaystyle
        \left\|\frac{12 r k}{D}-t\right\|> D^{-2}
    \quad\text{for all }\gcd(k,D)=1,\quad
           0<|r|\le L(D),\quad t\in\mathcal T_D .}                \tag{2}
$$
Here $r,k$ are integers. The number of exceptional primitive ordinary seeds of norm parameter at most $Y$ is $Y^{o(1)}$. This gives a single set of exceptions for **all** Pell exponents.

**Proof.** Use a dyadic block $Y/2<D\le Y$. By [ZeroDimension Theorem 1](ZeroDimension.md) the set $K$ is covered by $\exp(O(\sqrt{\log Y}))$ squares of side
$$
                   \epsilon=1/(10H(Y)L(Y)Y^2).
$$
The images in (1) of every product of such squares lie in intervals of length at most $1/Y^2$. Including the choices of coefficients, the total number of intervals needed for all these $D$ is at most $\exp(O((\log Y)^{3/4}))$. Enlarge each by $4/Y^2$ on each side. Two distinct reduced fractions with denominator at most $Y$ are separated on the circle by at least $1/Y^2$. Thus only boundedly many possible fractions per enlarged interval can violate (2). For a given reduced denominator $d$ the unreduced denominator $D$ satisfies
$$
                         D/d=\gcd(12r,D)\le12L(Y)
$$
by coprimality. This proves the bound, also after summing dyadic blocks.

For clarity, each such $D$ has at most $Y^{o(1)}$ representatives in the primitive strip. Indeed $\gcd(h,D)=1$ and $b/h\bmod D$ is a root of $a^2=3\bmod D$. For an odd prime other than three there are at most two roots on a prime power by simple lifting, and for two or three there is at most one since neither allows a root on its square. Thus the number is $\le 2^{\omega(D)}=Y^{o(1)}$, where $\omega$ counts distinct prime factors. The last estimate follows by bounding the product of $m$ distinct primes below by $m!$. Equal roots give equal orbits. In fact the coefficients of $(b+sh)/(b'+sh')$ are integers by multiplying by $b'-sh'$ and using the congruences modulo $D$. The ratio has norm one and is positive, so is a power of $\lambda$. This follows also by reducing into $[1,\lambda)$ and comparing the coefficient of $s$ using the reciprocal. The strip endpoints for $sh-b$ have ratio $2<\lambda$, so the representatives are identical. Finally $\gcd(M,k)=1$ by the unimodular recurrence, hence $\gcd(k,D)=1$ for every exponent. $\square$

## 2. Wall units

Retain $4\mid h$ and the small loss bound of [SecondSeparation](SecondSeparation.md), with fixed seed. Use
$$
 \begin{gathered}
        N=2Mk,\quad T=Z-1,\quad H_0=Z/2,\quad O_i=H_0+iZ,\\
        E'=hZ-p_0N,\quad e=(b+sh)^{-1},\quad l=1+s,\quad
        J=2s/(sh-b),\quad a=l-J .
 \end{gathered}
$$
One horizontal wall unit of time or height is $k/E'$. The reference length $J$ satisfies
$$
        \boxed{\displaystyle
                \frac{E'J}{k}=\frac{12k}{D}+O_D(1/k).}            \tag{3}
$$
Indeed $E'=eN+O_D(1)$ and $Je=2s/D$. Use $sM=3k+O_D(1/k)$. The formula holds with $J_k=J+O_D(1/N)$ as well. The quantity $lE'/k$ is an integer up to $O_D(1/k)$ by $l'E'=cN-qZ$, $l'=l+O_D(1/N)$. Both $E'/k$ and $O_i/k$ are integers.

Use the actual lists of [GridPressure §1](GridPressure.md). Let $S_i^k$ denote the site numbers, $\tau$ the mark times, including zeros, and $w$ the horizontal wall times of [WallCuts §1](WallCuts.md). The same estimates hold for exact site endpoints $S_i'$ or for identified mark steps within bounded error in grid steps. After extracting the physical limit points of the centers, the following formulas hold modulo one:
$$
 \begin{array}{c|c}
       \text{quantity multiplied by }E'/k &\text{residue}\\ \hline
             S_i^k & -y_i+o(1)\\
             \tau  & -y_c+o(1)\\
             w,\ l,\ 1 & o(1)
 \end{array}                                                       \tag{4}
$$
Here $y_i,y_c$ are second coordinates of points in $K$. In fact $E'S_i'=O_i-C_i-1/2\bmod N$ and $E'\tau$ in the appropriate slot equals $TC_c$ up to bounded multiples of $T,Z$, a bounded number of steps, and subtraction of $O_i$. Now $T=-1\bmod k$ and each center has limiting physical position in $K$. Ordinary lifts change the residue by integers. The allowed wall times form a subset of all $nk/E'$, which suffices for (4).

**Theorem 2.** Fix a large nonexceptional seed in Theorem 1. On every sufficiently large grid, in the above setting, consider the two sets of events
$$
 \begin{array}{ll}
      \mathcal A: &S_i^k,\ -\tau,\ -w,\ 0,\\
      \mathcal B: &S_i^k-a,\ J-\tau,\ J-w .
 \end{array}                                                       \tag{5}
$$
Allow the ordinary lifts, omitting the wall events when using just the ordinary costs. The distance between **every** event of the first set and every event of the second, even modulo $k/E'$, exceeds
$$
                               \frac{k}{2D^2 E'} .                 \tag{6}
$$
This holds for every fixed support bound, uniformly in the actual angles and laws subject to the stated hypotheses. The conclusion also holds after replacing $J,l$ by $J_k,l'$ and $a$ by their difference $l'-J_k$.

**Proof.** Each cross difference in wall units is $12k/D$ up to a sign, the sum of at most two signed physical coordinates, an integer and $o(1)$ by (3)–(4). Use (2), with $H(D)\ge2$. A sequence of failures admits precisely the compact extraction used in (4), proving the uniform assertion for the fixed seed. $\square$

### Additional marks

The same sieve also handles a bounded number of physical pair samples with *both* ends close to original labels. Here is a precise version. Suppose $I,TI$ are respectively within $A k$ steps of positions $P,Q$ given by centers or conjugate centers, allowing bounded translations by $Z$ and bounded integer offsets. By choosing lifts put $d=(I-P)/k$, $e_1=(TI-Q)/k$ with $|d|,|e_1|\le A$. Denote limiting horizontal coordinates by $x_P,x_Q$, and limiting vertical coordinates modulo one by $y_P,y_Q$, allowing the negated vertical coordinates for conjugate positions. With bounded integers $a_1,b_1$, after extraction,
$$
 d-e_1=s(x_Q-x_P+a_1)+o(1),\qquad
 d+e_1=-y_P-y_Q+b_1+o(1).
$$
Indeed $TI=I\bmod M$ and $TI=-I\bmod k$. Therefore
$$
       2 I/k = y_P-y_Q+s(x_Q-x_P+a_1)+o(1)\pmod1 .                \tag{7}
$$
The integer $a_1$ has $|a_1|\le 2A+3$. Thus (6) still applies with half its lower bound if times with $E'\tau=I-O_i+O(1)\bmod N$ are included in (5), provided $H(D)\ge4$ and $4A+6\le L(D)$. Use $r=2$ after doubling the comparison. The assertion for $A$ is limited to the displayed range. In particular this argument does not require every possible enlarged arc from a subsequence construction to have a radius constant below this cutoff.

## 3. Consequences for all the ordinary and wall tables

Now omit the additional marks of (7). In any fixed bounded lift list, take the ordinary height subdivision or its common refinement with [WallCuts Theorem 1](WallCuts.md), using just the preceding and following walls at each mark. Include integer height boundaries. In the small loss regime, after equalities have been grouped, **every event has length at least $c_D/k$** except possibly the following:
$$
          \text{successive site heights on the same side,
                 from one constant block of }S^* .               \tag{8}
$$
The union of the exceptions of length below this threshold has length $O_D(W/N)$, with $W=\sqrt{k/\log k}$. Constants here and in what follows can depend on the fixed tables as well as the seed.

Indeed (6) handles cross differences. Within either side of (5), $lE'$ is an even multiple of $k$ up to bounded error, and wall times are separated by at least one wall unit. All marks and sites are separated from these residues by (4) and the compact wall exclusion. For the site-versus-mark test the appropriate unshifted comparison is of a center with a conjugate center up to bounded horizontal translations and bounded integer offsets. This uses $l'E'=cN-qZ$ for the translated site boundary. It has a margin of order $k$ in steps by PhysicalPrices (1). Distinct row times on the same side have such a margin by GridPressure §1. In these comparisons a lift adds an integral multiple of $E'$ and hence only a fixed translation by $Z$ modulo $N$. The pure sites within either side can be close only within one limiting block. For consecutive sites of the block the step distance is either $O(W)$ or at least a fixed multiple of $k$ by [BandMinima (1)–(2)](BandMinima.md), comparing to the two diagonal minima and allowing the bounded adjustment and chain averaging. Indeed the advances of those minima are $T,Z$ or at most $T-c k$. For the ordered list of sites the same dichotomy follows by addition. This proves (8) and its total length bound.

For a **fixed law** write $D(w),D_\#(w)$ for the ordinary and wall values when the window length $J$ alone is replaced by $w$, including $l-w$ instead of $a$ in the slot range. Hold the wall and mark lists fixed. Put $b_0=k/(4D^2 E')$. On the whole interval
$$
                              |w-J|\le b_0                        \tag{9}
$$
both functions are affine, with the same lists of minimizing assignments on corresponding intervals as at $J$. This assertion is simultaneous over all the laws, with no uniform choice of a minimizing assignment across laws required. To check it, changing the length moves all the second events by the same amount and keeps the first events fixed. There is no crossing by (6). Inside each event the slots and the retained marks are unchanged, as are both endpoint restrictions in WallCuts. Only the event lengths change, affinely. In particular the exceptional lengths (8) are constant on (9).

For example, $R(w)=D_\#(w)-D(w)$ is nonnegative, so that
$$
                           |R'(J)|\le R(J)/b_0 .                 \tag{10}
$$
If the two tests agree at $J$ they agree throughout (9). The same argument applies to the nonnegative difference between the integrated cost of any fixed list of ordinary assignments and $D(w)$. Every change of a retained event length on (9) occurs on an event of length at least $2b_0$ at $J$. Thus even when some pure site lengths are much shorter, they do not enter this height derivative.

## 4. Scope for the population problem

For example, impose
$$
         4\mid h,\qquad
          3-s<sh-b<2s/(l-1/1500),\qquad \gcd(b,h)=1 .
$$
The number of such seeds with $D\le Y$ satisfying Theorem 1 is asymptotic to
$$
               \frac{Y}{12s\,\zeta_{\rm R}(2)}
                        \log\!\left(\frac{l}{l-1/1500}\right),     \tag{11}
$$
where $\zeta_{\rm R}$ is the Riemann zeta function. Indeed use the two primitive residue pairs $(1,0),(3,0)$ modulo four in [AllLevels Theorem 3](AllLevels.md). Their combined coprimality factor before the strip integral is $2\cdot 4^{-2}\prod_{p>2}(1-p^{-2})=1/(6\zeta_{\rm R}(2))$. The exceptions in Theorem 1 are negligible. Each fixed sufficiently large seed in (11) therefore has both the loss comparison of [ExtraRows](ExtraRows.md) and the separation (6) on the full sufficiently large tail. The joint paired pressure estimates of [AllPairs](AllPairs.md) apply there as well. Distinct seeds have only finitely many common populations per pair by the exponent and ratio argument of [PellComparison §6](PellComparison.md).

Formula (11) counts seeds with the stated properties. It does not assert the presence of a true jump. In particular the wall restriction is an upper pressure test. Affineness in (9) has been proved for ordinary and wall assignments, without imposing full equality at all paired incidences.

### Replay

~~~sh
python3 -B scripts/peak_paths/height_sieve.py
~~~

For 100 seeds and 600 grids the check uses the exact quadratic field for (3), the reduced denominators for seven multipliers and the $M/k$ version of the pair identity for 12,000 samples. On 43 synthetic signed tables with separated endpoints it verifies affineness of the ordinary and the wall value by independent evaluations at three lengths. The exclusion of the exceptional norms uses the covering theorem, without sampling the minimum set.
