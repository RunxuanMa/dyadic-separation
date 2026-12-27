# Which populations have many genuine jumps?

Let $A(X)=\#\{2\le n\le X:J(n)>0\}$. We give a lower bound with an explicit coefficient, a bound on multiplicative gaps and arithmetic progressions containing infinitely many large values of $J$. The main geometric step is that the two parities of the parameter 39 orbit both work. The earlier restriction to even exponents matters to one of the phase reductions and we supply the missing argument.

**Update.** [TwoAtoms](TwoAtoms.md) proves genuine jumps for two additional orbits. Their individual jump sizes have positive limits. Combining the three families triples the coefficient in the lower bound for $A(X)$ and puts a witness in every sufficiently large $(X,5X)$. The stronger square-root jump **count** here still refers to the parameter 39 family.

## 1. Populations on the full orbit

Put $\lambda=2+\sqrt3$, $L=\lambda^2=7+4\sqrt3$. Write
$$
 M_j+\sqrt3 k_j=(3+4\sqrt3)\lambda^j,\qquad
 N_j^{\rm pop}=(M_j+1)(k_j+1)/2,\qquad j\ge0.
$$
Only here we abbreviate $N_j^{\rm pop}$ as $n_j$. In Paper VI the earlier sequence takes indices $2j$ of this list.

**Theorem 1.** For some absolute $c>0$, all sufficiently large $j$ satisfy
$$
 \#\{0<t<T_{n_j}:F_{n_j}(t)-F_{n_j}(t+)>270/\sqrt{n_j}\}
                      \ \ge\ c\sqrt{n_j}.                          \tag{1}
$$
The intervals and bounds of [ScoreSteps](ScoreSteps.md) apply. Thus if $A_c(X)$ counts all populations up to $X$ satisfying (1), then
$$
       A(X)\ge A_c(X)\ge\frac{\log X}{\log(7+4\sqrt3)}-O(1).       \tag{2}
$$
Every open interval $(X,LX)$ for sufficiently large real $X$ contains such a population. The factor $L$ is optimal for this particular sequence. For example, every sufficiently large $(X,14X)$ contains an integer with at least $c\sqrt X$ jumps of the indicated sizes.

These are results on actual global jumps, with the usual quantifier "sufficiently large". The first terms $10,114,1435,19425,268474,3731610$ illustrate the indexing only. No jump count at any of these six integers follows from the asymptotic proof.

## 2. Removing the parity restriction

Use $M=M_j,\ k=k_j,\ N=2Mk$ and the other notation of [MovingPeak](MovingPeak.md). We verify the inputs of ScoreSteps §2, specifying the only extra case in applying the path bound.

### Arithmetic and alignment

Multiplication by $\lambda$ sends $(M,k)$ to $(2M+3k,M+2k)$, preserving coprimality and $3k^2-M^2=39$, and interchanging the two parities. The other parity class in the rectangle can be mapped to the chosen one by reflection in the midline of the coordinate with odd grid length. In particular the two classes have the same cardinality. All competing configurations have the same alignment conclusion as in [TwoPeaks §2](../square/TwoPeaks.md) after symmetry. Indeed the matching theorem there uses the bounded capacity difference and the nearest period integers $M,k$. The choice of parity uses just the reflection specified above.

The diagonal step still traverses the whole even parity torus since $\operatorname{lcm}(2M,2k)=2Mk$. Put
$$
 l=(3k+9M)/39,\qquad v'=(-9k-M)/39,\qquad Z=2kl,\qquad T=Z-1.
$$
These are integers, since $(l,v')=(1,-1)$ initially and the update is $(2l-3v',2v'-l)$, by substitution. They satisfy $lk+v'M=1,\ Ml+3kv'=-9$. Thus
$$
 Z/2\equiv 1\bmod M,\quad Z/2\equiv0\bmod k,\quad
 T\equiv1\bmod 2M,\quad T\equiv-1\bmod2k.
$$
In particular $T^2\equiv1$, $TZ\equiv Z\bmod N$, and $T/N=z+O(N^{-2})$ for $z=(9+\sqrt3)/39$. The two phases, the irrational rotation for wall samples and all the leading parameters agree.

For clarity, the only parity input in the displacement and phase limits in TwoPeaks §§2–3,6 and [PhaseFrontier §7](PhaseFrontier.md) is the above alignment. The one-orbit argument uses the bottom-wall progression starting on the even class and the same $z$. On restoring normal displacements and reflecting, the steps $1,T,Z$ and the odd displacement symmetry are unchanged. Therefore the low-class gain is still strictly below $1.4$ in the limit, the higher separation is feasible and the exact four-site equations are the same. The inequalities, normalization, concentration and first moments in [PeakSeparation](../square/PeakSeparation.md) and [PeakLocalization](../square/PeakLocalization.md) carry over directly. Their wall exceptions use that a fixed number of successive diagonal steps can meet only boundedly many wall indices and that omitted rows and columns have vanishing proportion. Neither uses the parity of a particular side. This gives the localization input for the actual spacing of every competitor above the explicit spacing $a$ with gain at least $1.4$.

### Primitive and center residues

In [InfiniteJumps §2](../square/InfiniteJumps.md) the half-period shift $N/2=Mk$ on the reflected torus acts by $(0,k)$ for even $k$ and by $(M,0)$ for even $M$. Thus on the original rectangle it induces reflection in the horizontal or vertical midline respectively. In either case the reference packing has this symmetry and the extended direction field, including wall weights, is invariant under the torus shift. For instance with $M$ even, on the segment from $0$ to $M$ first shift by $M$ and then fold back. The site is reflected in the vertical midline, and the sign of its first component under this reflection is canceled by the sign of the folding extension. Hence $P_{i+N/2}=P_i$ and $P_{-1-i}=P_i$ for the zero-mean discrete primitive $P$. The proof of the uniform primitive limit in that section needs only coprimality, the approximation to $\sqrt3$ and the wall step limits. Its Fourier denominators vanish at the same two frequencies, the trivial frequency and the parity character as in [VacancyScore §2](../square/VacancyScore.md). The score comparisons (4)–(7) of InfiniteJumps thus apply. We do not need the horizontal curvature calculation there.

As in ScoreSteps §2, a gain above $1.4$ excludes a reflected pair fixed as a set, two fixed centers and approach of a center to a vertical wall. For the first two exclusions the relevant congruences are $2c+Z=O(1)\bmod N$ and $2c=O(1)\bmod N$, which give corners in either parity. We have two exchanged pairs. Use the reference labels
$$
            c,\quad c+T,\quad -1-c-T,\quad -1-c,\qquad
            c=c_0+q,\quad c_0=(N-3Z)/2.
$$
One can translate by the half period and choose the first pair, exactly as in MovingPeak §1. At this point one obtains, with $t=c/N$,
$$
                  t_0-O(1/N)\le t\le t_2+O(1/N),\qquad
    t_0=(1-3z)/2,\quad t_2=1/4-z/2 .                              \tag{3}
$$
This follows from the gaps $T,N-1-2c-2T,T,2c+1$, all at most $T+O(1)$, and the change to $1/2-z-t+O(1/N)$ on exchanging the two pairs and reducing modulo a half-period. Bounded adjustments cover the use of one past a median in defining $c$. We have $c_0\equiv-3\bmod M$ and $c_0\equiv0\bmod k$. Thus $q\gg k$ by the vertical-wall exclusion, and each nondesignated gap is shorter than $T$ by $\gg k$, since the other end $z/2$ is strictly above $t_2$. This already removes the left error in (3).

### The upper endpoint of (3)

For even $M$ the index $N/4-Z/2$ can be near a **horizontal** wall without being near a vertical one. One must handle the error on the right in (3) before applying a finite test with $t\le t_2$.

Restrict to competitors needed for the upper bound of ScoreSteps, so their actual spacings satisfy $\liminf\Gamma\ge\Gamma_*$ in the notation of MovingPeak. Suppose $t\to t_2$. The preceding gap bounds give two chains of length two, with the other margins tending to infinity. Use the limiting argument of [Endpoint §1](Endpoint.md), through its formula (7). This argument takes arbitrary limiting positions. The identity on the three short windows, the signed test, and the passage to the limit use just the first moments, $T^2\equiv1$, ordinary horizontal comparisons and the $O(1/N)$ horizontal-wall error away from crossings of vertical walls. All hold by the preceding paragraphs.

In detail take the limiting second phases $y_i=\lim Tc/N+iz\bmod1$ for fixed offsets $i$. The link inequality of Endpoint (5) for the first chain holds whenever $y_i$ is outside the closed high set in [PathBound](PathBound.md) at $t=t_2$. Indeed the only possible complications there are the two low-to-low junctions. At the junction $t_2$, if $T(c+i)$ lies within bounded steps of $c$, the difference $T(c+i)-(c+i)$ is divisible by $2M$, so the indices agree modulo $N$. The horizontal test on that wall then bounds twice the same excess. At the other junction $1-t_2-z$ proximity within bounded steps to the reflected center would place $c$ at bounded horizontal index distance from a vertical wall, impossible. At either junction if the distance diverges the conjugate excess tends to zero by the first moment bound, since the two reference cuts coincide exactly within the corresponding chain. There is no vertical crossing at $c+i$. Consequently the two reflected chains give the ordinary PathBound sum, with the median condition and $t=t_2$. Its bound gives
$$
                   \limsup\Gamma\le D(t_2)p^2
                       < D(t_0)p^2=\Gamma_* ,
$$
a contradiction. Here the limiting comparison followed by PathBound works even if $t$ approached from outside the interval of the finite grid test. Thus eventually the exact $t$ lies in $[t_0,t_2]$ for all the required optimizers.

### The moving interval

Now [WholePeak §§2–3](WholePeak.md) and MovingPeak apply with the same estimates. In the omitted-wall comparison $j'=M+dk$ has $Tj'=j'-2M\bmod N$ in both parities. In the horizontal-wall comparison the fixed indices of $T$ are precisely the multiples of $k$ and $Ti-i$ is divisible by $2M$. The center and reflected-cut remainder estimates use only these congruences and the two gap margins above. In particular (4) of WholePeak gives $q\le hk+O(1)$ at the spacings $s_k(h)$, $.445\le h\le.48$. The construction of MovingPeak §5 uses the same irrational phase step, exact reflection and center residues, so gives the lower bound of ScoreSteps §2 on the entire interval including a fixed small enlargement. The rest of that section and the return argument use only $c_0\bmod M,k$, the uniform primitive limit, and the phase constants. The integer certificate for the paths is unchanged. Hence the sum of the jumps above $300/k$ exceeds $.29$, with every jump $O(1/k)$ there. Since $300\sqrt n/k\to300\sqrt{\sqrt3/2}>270$, this proves (1). This extension needs neither the exact endpoint of the high class nor a prior jump at $a$.

## 3. Gaps and size

Write $s=\sqrt3$, $a_0=3+4s$ and $b_0=4s-3$. The two conjugates give
$$
  n_j=\frac{a_0^2}{8s}L^j+
       \frac{a_0(1+1/s)}4\lambda^j+
       \frac12-\frac{b_0(1-1/s)}4\lambda^{-j}
                 -\frac{b_0^2}{8s}L^{-j}.                         \tag{4}
$$
Thus $n_j$ is increasing, $n_{j+1}/n_j\to L$ from below and the number up to $X$ is $(\log X)/(\log L)+O(1)$. This proves the remaining claims in Theorem 1. An additional consequence for the total jump count is
$$
                         \sum_{2\le n\le X} J(n)\gg \sqrt X,
$$
by using the last guaranteed population at most $X$. All $n_j$ are composite since $(M_j+1)(k_j+1)$ has exactly one even factor and both factors after dividing out the two exceed one. Sparseness in this construction is quite compatible with compositeness.

## 4. Progressions with infinitely many large values of $J$

For an integer modulus $b\ge2$ put $\mathcal R_b=\{n_j\bmod b:j\ge0\}$. Every member recurs periodically from the start, since the state update is invertible modulo $2b$. In particular for **each** $a\in\mathcal R_b$,
$$
 \#\{2\le n\le X:n\equiv a\bmod b,\ n\text{ satisfies (1)}\}
      \ \ge\ \frac{\pi_b(a)\log X}{\log L}-O_b(1) ,              \tag{5}
$$
where $\pi_b(a)>0$ is the fraction of exponents in one period giving $a$. We can also prescribe any initial string of digits beginning with a nonzero digit in any fixed integer base $B\ge2$, with a corresponding positive factor in the lower bound up to an $o(\log X)$ error. Indeed $\log_B L$ is irrational, since an equality $L^u=B^v$ with $u,v>0$ would be contradicted by algebraic conjugation. By (4) the fractional parts of $\log_B n_j$ are equidistributed along each fixed progression of exponents. This follows by summing the geometric series at each nonzero integer frequency and using the $o(1)$ error in the logarithm. A leading digit string prescribes an interval of positive length on that circle.

**Theorem 2.** For every $d\ge4$, all classes $2,3\bmod 8$ lifted to modulus $2^d$ belong to $\mathcal R_{2^d}$. The remaining classes in the image all have residue $1\bmod 16$. Exactly
$$
     |\mathcal R_{2^d}|=2^{d-2}+S(d-4),\qquad
     S(a)=1+\sum_{i=0}^{\lfloor(a-1)/2\rfloor} 2^{\max(0,a-2i-3)} . \tag{6}
$$
In particular $|\mathcal R_{2^d}|/2^d\to25/96$. For each of these classes $\limsup J(n)/\sqrt n$ within the class is at least the **same** positive constant. The statement counts residue classes with infinitely many witnesses. It gives no positive natural density of the witnesses.

**Proof.** Use the four subsequences $F_r(x)=n_{4x+r}$, $r=0,1,2,3$, for nonnegative integral $x$. One step in $x$ multiplies the pair by
$$
         B_0=\begin{pmatrix}97&168\\56&97\end{pmatrix}
                          \equiv I\bmod8 .
$$
Write $\Delta$ for the forward difference. Since $2n=(M+1)(k+1)$, the induced action on polynomials of degree at most two differs from the identity by an integer matrix divisible by eight. Thus
$$
   2^{3i-1}\mid\Delta^i F_r(0)\quad(i\ge1).
$$
Direct calculation at the first three inputs gives
$$
\begin{array}{c|rrrr}
 r&0&1&2&3\\ \hline
 F_r(0)&10&114&1435&19425\\
 \Delta F_r(0)\bmod32&16&8&24&16\\
 \Delta^2 F_r(0)\bmod64&32&32&32&32
\end{array}
$$
We give the lifting details using the ring $\mathbb Z_2$ of compatible residues modulo powers of two. The binomial expansion $F_r(x)=\sum_{i\ge0}\binom xi\Delta^i F_r(0)$ is an ordinary power series with integral $2$-adic coefficients tending to zero, since the valuation after division by $i!$ is at least $3i-1-v_2(i!)$. For $i\ge3$ this is at least seven, using $i=3$ separately. The expansion agrees at nonnegative integers by finite differences. Such series give maps preserving every congruence, and their reductions use finite sums. All classes in their image modulo any fixed power occur already on nonnegative integers.

For $r=1,2$, $(F_r(x)-F_r(0))/8$ is an odd multiple of $x$ plus twice such an integral series. It preserves the valuation of every difference of inputs, so permutes the residues at every level. This proves the first assertion. For $r=0$ the image lies in $10\bmod16$, already covered. For $r=3$ put $G=(F_3-F_3(0))/16$. The difference table gives
$$
                 G(x)=u x^2+2b x+8H(x)
$$
with $u$ odd and $H$ an integral series as above. The equation $G'(c)/2=u c+b+4H'(c)=0$ has a unique solution $c\in\mathbb Z_2$, by the same permutation argument with compatible reductions. Translation of the convergent series gives
$$
       G(c+y)-G(c)=u y^2(1+8T(y))
$$
with an integral series $T$. For each $y$, solve $w+2w^2=T(y)$ by the same lifting. Then $w=w(y)$ preserves congruences, and $1+8T(y)=(1+4w(y))^2$. The map $y\mapsto y(1+4w(y))$ permutes every residue ring. Hence the remaining image is exactly
$$
              F_3(c)+16u\{z^2:z\in\mathbb Z_2\}\pmod {2^d}.       \tag{7}
$$
This is disjoint from the first two mod-eight classes since the new image is $1\bmod16$. In (7) only the class of $u$ modulo eight is needed for its square coset.

The number of squares modulo $2^a$ is $S(a)$. Count zero, then the nonzero squares of valuation $2i<a$. Odd squares modulo $2^j$ are precisely the units congruent to one modulo $2^{\min(j,3)}$ by the same identity for $1+8T$, giving $2^{\max(0,j-3)}$ choices. Summing yields (6), including $S(0)=1$. The limit $S(a)/2^a\to1/6$ follows by the geometric sum with ratio $1/4$, giving $1/4+1/96=25/96$. $\square$

## 5. Prime moduli

One can also give lower bounds on the number of classes hit for typical prime moduli without an equidistribution assumption on the populations. For a prime $p\ge5$, $p\ne13$, let $d_p$ be the period of the matrix
$$
                     B=\begin{pmatrix}2&3\\1&2\end{pmatrix}
$$
modulo $p$. Then
$$
                     d_p/4\le|\mathcal R_p|\le d_p .               \tag{8}
$$
In fact the vectors $(3,4)^t$ and $B(3,4)^t=(18,11)^t$ have determinant $-39$, so the orbit has exactly $d_p$ distinct states. For each proposed residue $n$ reduce the equations of §1 to obtain
$$
           3(2n-M-1)^2=(M^2+39)(M+1)^2\bmod p.
$$
When $M\ne-1$ each root determines $k$. A root $M=-1$ requires $n=0$ and has multiplicity at least two, allowing the at most two choices of $k$. The polynomial has degree four with unit leading coefficient, proving (8).

In particular among primes $p\le Y$ all but $o(Y/\log Y)$ have
$$
                         |\mathcal R_p|\ge\sqrt p/(4\log p) .
$$
For an elementary proof discard first $p\le\sqrt Y$. For larger exceptions $d_p<2\sqrt Y/\log Y$. Each divides one of the nonzero integers $(B^i)_{11}-1$ for $1\le i\le2\sqrt Y/\log Y$, of logarithms $O(i)$. Their product has logarithm $O(Y/\log^2Y)$ and hence at most $O(Y/\log^3Y)$ distinct such prime divisors. The claim follows. In particular infinitely many progressions forced by (1) leave the question of the complementary progressions open.

## 6. Scope of the count

For any fixed $C>39/(8\sqrt3)-1/2$, all jumps used in (1) are in $|\mathcal P(1/t)-n|\le C$ with $\mathcal P$ of [WholePeak §7](WholePeak.md), since the estimates for $\ell$ and the intervals are unchanged. The number of populations admitting even a feasible spacing in this fixed capacity window is $O_C(\log X)$ by Paper V §8. Thus the order of (2) is sharp within the window. The statements about arbitrary spacings in this note are lower bounds only.

In particular the following questions are distinct. Does $A(X)/X$ tend to zero? Is $X-A(X)$ bounded? Is $\liminf J(n)=+\infty$? No upper bound on $A$ of order $o(X)$ and no infinite family with $J(n)=0$ have been proved here. For example the mod-four class zero is absent from this particular orbit. All other spacings and populations would need to be considered to rule out jumps there.

[Integer tests](../../scripts/peak_paths/populations.py) check the two period congruences, all cuts of the sparse moving construction on seven odd-$k$ grids, the initial difference table and sample residue counts. They supplement the analytic argument and the original PathBound certificate.
