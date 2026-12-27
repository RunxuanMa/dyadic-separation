# A linear rigidity estimate for three lattice phases

Let $\Lambda$ be the unit triangular lattice and $\mathcal R$ its group of six rotations. A field $\mathcal F$ on the plane records at each point a rotation and a value, modulo
$$
           (U,y)\sim (gU,gy+\lambda),\quad
                           g\in\mathcal R,\quad \lambda\in\Lambda .
$$
Use the quotient metric $d_\Lambda$ of [LatticePhases §2](LatticePhases.md), namely the minimum of 1 and $|U-gV|+\operatorname{dist}(y-gz,\Lambda)$ over $g\in\mathcal R$ for a comparison with $(V,z)$. Let $[A]\,(x)=(U,A(x))$ in these classes for a direct isometry $A(x)=Ux+a$. On an axis-aligned square $Q_R(x)$ of side $2R$ put
$$
   E(Q)=\inf_A\left(\fint_Q d_\Lambda(\mathcal F,[A])^2\right)^{1/2}.
$$

**Theorem.** Suppose $\mathcal F$ is measurable, $\nu$ is a locally finite positive measure, and for every fixed $R_0$ one has
$$
       E(Q_r(x))\le C_0(R_0)\nu(Q_{40r}(x))
                                   \qquad(1\le r\le R_0).          \tag{1}
$$
Then for every $R\ge1$,
$$
                   E(Q_R(x))\le C\,\nu(Q_{40R}(x))/R .             \tag{2}
$$
The constant depends only on the bounds in (1). In particular this removes the factor $\log^A(2+R)$ from Theorem 2 of LatticePhases. The estimate is on the **coordinate value** as well as the rotation. There is no assumption of a global single-valued development, no restriction on the number of dislocations, and no bound on the sizes of complementary components.

We first prove that $E\to0$ whenever $\nu(Q_{40R})/R\to0$. The main issue is rotation error. If the angle is only $o(1)$ on most of the square, its square integrated along a path of length $R$ could still be large. We use three circle-valued functions whose product is one, each nearly constant along its own slightly tilted direction. Frequency localization commutes with this transport up to a small error in integral norm. The three directions force a common frequency at any diverging observation scale. Subtracting a plane wave determined by a median rules out escape to high frequencies. In §6 the qualitative result and the earlier logarithmic estimate give (2). Section 7 closes the estimate independently of the logarithmic bound.

## 1. Three transported phases

All limiting arguments in §§1–5 are along sequences, with sequence indices omitted. Use fixed domains in the plane, and write $D$ for an open square. Take unit vectors $e_j$, $1\le j\le3$, at angles $120^\circ$, $t_j=Je_j$ with $J$ counterclockwise rotation through $90^\circ$. Suppose $f_j:D\to\mathbb C$ are uniformly bounded by one and
$$
                         f_1 f_2 f_3\to1\quad\text{in }L^1(D).    \tag{3}
$$
Consequently $|f_j|\to1$ in every finite $L^p$. The following form of transport suffices. On a finite polygonal subdivision suppose there are constant vectors $b_j$ per polygon with
$$
  \|b_j\|_\infty\le C,\qquad
  \|b_j\|_{L^1(D)}+|D b_j|(D)\to0,\qquad
  (e_j+b_j)\cdot\nabla f_j=0\quad\text{in the open polygons}.      \tag{4}
$$
Here $|D b_j|$ is total variation, the integral of jump size on internal sides. Assume $f_j$ are smooth up to the sides on each polygon and the integrals of their absolute jumps on internal sides tend to zero. We permit the subdivision to vary.

Use Fourier transform with the sign $-2\pi i x\cdot\xi$. For an arbitrary sequence $L\to\infty$ and $a\in C_c^\infty(\mathbb R^2)$ put
$$
                          P_a f=\mathcal F_{\rm Four}^{-1}
                                 [a(\xi/L)\widehat f(\xi)] .
$$
For this operation extend functions by zero. We use the letter $\mathcal F_{\rm Four}$ only for the Fourier transform. The kernel $K_L(y)=L^2 K(Ly)$ has bounded $L^1$ norm, where $K$ is the inverse transform of $a$.

**Transport lemma.** For a real $a$ and $w_j=\overline{f_j}P_a f_j$, one has
$$
      \partial_{e_j} f_j\to0,\qquad
      \partial_{e_j} w_j\to0\quad\text{in }H^{-1}_{\rm loc}(D).      \tag{5}
$$
For $v=f_j$ or $w_j$, any smooth compactly supported cutoff $\chi$ in $D$, fixed $\zeta>0$ and $H\to\infty$,
$$
        \int_{\{|\xi|\ge H,\ |\xi\cdot e_j|>\zeta|\xi|\}}
                             |\widehat{\chi v}(\xi)|^2\,d\xi\to0 . \tag{6}
$$

*Proof.* Write $A=e_j+b_j$. In $D$, $\operatorname{div}(A f_j)$ is a measure of vanishing total variation by (4) and the jump bounds. In every relatively compact open subset,
$$
                         \|A\cdot\nabla P_a f_j\|_1\to0 .
$$
Indeed subtract $K_L*\operatorname{div}(A f_j)$. The difference is
$$
          \int \nabla K_L(y)\cdot (A(x)-A(x-y))f_j(x-y)\,dy .
$$
For $|y|$ smaller than the boundary buffer, the integral of $|A(x)-A(x-y)|$ in $x$ is bounded by $|y|\,|D b_j|(D)$ by counting segments crossing each internal side. Use $\int |y|\,|\nabla K_L(y)|\,dy=O(1)$. For longer translations use rapid decay. Extension by zero in the divergence term adds at most bounded measure on the boundary, with convolution tending to zero on the smaller domain. These arguments do not require a gradient bound on $f_j$ transverse to $A$.

The bounded function $w_j$ has vanishing jump integral locally, and its directional derivative along $A$ within polygons has integral norm tending to zero there by the last estimate. Thus for both $v$, $\partial_{e_j}v$ locally is the sum of a measure small in total variation and a divergence of a vector small in $L^2$, since $\|b_jv\|_2\to0$. This implies (5) here. To see it directly, for a smooth real test of $H^1$ norm at most one, truncate its values smoothly to magnitude at most $2M$ leaving them unchanged below $M$, with bounded derivative of the truncation. Testing the two terms against this truncation gives $o_M(1)$ for fixed $M$. The remainder is tested directly against $\partial_{e_j}v$, at cost $O(1/M)$ by the uniform bound on $v$, Cauchy–Schwarz and the support area $O(M^{-2})$. Let $M$ increase. Finally use $\partial_{e_j}(\chi v)=\chi\partial_{e_j}v+v\partial_{e_j}\chi$. The second term is bounded in $L^2$, hence negligible in $H^{-1}$ above frequency $H$. Plancherel gives (6). $\square$

## 2. Transfer of a Fourier multiplier

Let $a_1,a_2,a_3$ be real smooth compactly supported symbols with
$$
                           a_1(s t_1)=a_2(s t_2)=a_3(s t_3)
                                      \quad(s\in\mathbb R).        \tag{7}
$$
Any one symbol can be prescribed. Extend its restriction to the line smoothly, using a cutoff transverse to each of the two other lines. All $P_j=P_{a_j}$ use the same arbitrary $L\to\infty$. For every smooth cutoff $\chi$ compactly supported in $D$,
$$
 \begin{aligned}
   \int \chi (P_1 f_1) f_2 f_3
       &=\int \chi f_1 (P_2 f_2) f_3+o(1),\\
   \int \chi (P_1 f_1)(P_2 f_2) f_3
       &=\int \chi (P_1^2 f_1) f_2 f_3+o(1).
 \end{aligned}                                                     \tag{8}
$$
The same conclusions hold after permutations. Products in these integrals are ordinary products, without conjugation.

We give details, in particular for the passage from potentially much higher frequencies. We can apply a fixed smooth spatial cutoff to each $f_j$ before taking its multiplier, choosing the cutoffs so their product is $\chi$, and drop $\chi$ from the integrals. Indeed the commutator with a smooth cutoff is $O(1/L)$ in both $L^\infty$ and $L^2$ on bounded inputs of bounded support, by the first absolute moment of $K_L$. For example use $\chi$ and two functions equal to one on its support. Write $u_j$ for these cutoff inputs.

In each integral at least one factor is localized to $|\xi|\le A_0 L$, with fixed $A_0\ge1$, and is bounded in $L^\infty$. Insert smooth radial cutoffs equal to one on $|\xi|\le B L$ and zero on $|\xi|\ge 2B L$ in all three inputs, with fixed $B>10A_0$. This changes the integrals by $o(1)$. For the difference term the second factor, say, has frequencies of magnitude at least $B L$. The third can be restricted to frequencies of magnitude at least $B L/2$ by the triangle inequality. For these two factors discard frequencies outside small fixed double cones about their respective lines $\mathbb R t_j$ using (6). The cost is $o(1)$ by $L^2,L^2,L^\infty$ with the initially localized factor as the bounded one. Inside the cones the sum of the two frequencies has magnitude at least one half of the larger magnitude, by the angle between the lines, if the apertures are small enough. The integral is then zero by Fourier support. The same argument inserts the next radial cutoff, with the preceding cutoffs of bounded operator norm on $L^2$. These support arguments follow also by first bounding all frequencies and taking $L^2$ limits. This proves the reduction.

For transfer between factors 1 and 2 take the vector $h$ with
$$
                      h\cdot t_1=1,\quad h\cdot t_2=-1,\quad
                      h\cdot t_3=0 .
$$
It exists since $t_1+t_2+t_3=0$. Write $a_0(s)=a_1(st_1)$. On the cut inputs, replace $P_1,P_2$ by the respective multipliers $a_0(h\cdot\xi/L), a_0(-h\cdot\xi/L)$ at $o(1)$ cost in $L^2$. In fact any two continuous symbols agreeing on the relevant line are interchangeable in this statement by (6) and continuity on the rescaled bounded ball. To be explicit, separate $|\xi|\le\delta L$, where both are close to their value at zero, and outside it use (6) followed by narrowing the cone. The new operators are averages of translations along $h$ with integrable rapidly decreasing weights, so all other factors retain the required bounds. For fixed $y\in\mathbb R$ the cut third input changes by $o(1)$ in $L^2$ under translation by $y h/L$, by the same line argument applied to the translation symbol. Move the translations on the first factor to the other two by a change of variables and use dominated convergence to ignore their effect on the third. The sign of the translation reverses on the second factor. This proves the first identity. Moving the second multiplier to the first when the latter already has one proves the second. This proves (8).

## 3. A single frequency at each escaping scale

For symbols as in (7) set $w_j=\overline{f_j}P_j f_j$. We have
$$
       w_1-\overline{w_2}\to0,\qquad
       w_2-\overline{w_3}\to0,\qquad
       w_3-\overline{w_1}\to0\qquad\text{in } L^2_{\rm loc}(D).       \tag{9}
$$
For instance with nonnegative smooth $\chi$ compactly supported in $D$,
$$
 \begin{aligned}
 \int\chi |w_1|^2
   &=\int\chi |P_1 f_1|^2+o(1)
     =\int\chi (P_1^2 f_1) f_2 f_3+o(1)\\
   &=\int\chi w_1 w_2+o(1)
     =\int\chi |w_2|^2+o(1).
 \end{aligned}
$$
Here self-adjointness uses the real symbol, and the cutoff commutator is as above. In replacing $\bar f_1$ by $f_2 f_3$ and $\bar f_1\bar f_2$ by $f_3$ use (3) and boundedness. The third equality is (8) and the last follows by interchanging the two indices. The squared norm of $w_1-\bar w_2$ now gives (9). Thus all three agree to $o(1)$ locally in $L^2$ and their imaginary parts tend to zero.

After passage to a subsequence they converge strongly locally in $L^2$ to the same real constant. In fact (5), (9) and two independent directions give both derivatives tending to zero locally in $H^{-1}$. Any weak limit is constant on the square. To see strong convergence subtract that limit and multiply by a smooth compactly supported cutoff. The cutoff derivative terms tend to zero in $H^{-1}$ by local weak $L^2$ convergence and compactness, as does the cutoff difference itself. One can use Fourier transformation directly here since the functions have fixed bounded support and are bounded in $L^2$, giving pointwise convergence of transforms and uniform control of $H^{-1}$ tails. The $H^{-1}$ norms of the difference and both its derivatives together control the $L^2$ norm by Plancherel.

**Consequence.** Fix a nonzero smooth cutoff $\psi$ with compact support in $D$ and any index $j$. Form the probability distribution of $\xi/L$ under
$$
       \frac{|\widehat{\psi f_j}(\xi)|^2}{\|\psi f_j\|_2^2}\,d\xi.  \tag{10}
$$
Every subsequential limit on the one-point compactification of $\mathbb R^2$ is a point mass, either at infinity or on $\mathbb R t_j$. Indeed for any real $a_j\in C_c^\infty$ choose (7) and use a further subsequence giving the strong limit $c$ above. The limit of the mean of $a_j$ in (10) is $c$, by the cutoff commutator, and that of $a_j^2$ is $c^2$ by the same calculation with $\|P_j(\psi f_j)\|_2^2$. Thus the limit distribution has zero variance for each such test. The subsequence used to compute the variance can depend on the test since the distributional limit was fixed. The tests separate points including infinity. The line restriction follows from (6).

Suppose now that for index 1 and one such cutoff the scalar frequency $t_1\cdot\xi$ has **median zero** for every member of the sequence. Then the unscaled Fourier distributions of $\psi f_1$ are tight. Otherwise some fixed quantile of $|\xi|$ of order $\lambda\in(0,1)$ tends to infinity on a subsequence. More explicitly a nonvanishing tail of mass at least $\delta>0$ beyond increasing bounds permits $\lambda=1-\delta/2$. The distributions have densities, so take $L$ with mass $\lambda$ in the closed centered disk of radius $L$. A subsequential limit of (10) gives mass at least $\lambda$ to the closed unit disk and at least $1-\lambda$ to its closed exterior including infinity. The only possible point masses are thus at $\pm t_1$. But each of the closed half-planes determined by $t_1\cdot\xi=0$, with infinity added, must receive at least $1/2$. This is a contradiction.

In this median normalization **every** $\phi f_j$ with $\phi$ smooth and compactly supported in $D$ has tight unscaled Fourier distributions. To see this, take an arbitrary $L\to\infty$ and common smooth real radial symbol $a_j$ equal to one on the unit disk, between zero and one, and zero outside the disk of radius two. Tightness for $\psi f_1$ implies $\int |\psi|^2 w_1\to\|\psi\|_2^2$ by the commutator. Thus all strong subsequential constants are one. Applying this to $\phi$ proves that the mass beyond $2L$ tends to zero for every $j$, as claimed. In particular the three phases are precompact locally in $L^2$. For example on any weakly converging subsequence apply pointwise Fourier convergence on compact frequency sets to $\phi f_j$ and use the tight tails.

## 4. Application to the lattice field

We prove
$$
       \nu(Q_{40R})/R\to0 \quad\Longrightarrow\quad E(Q_R)\to0.    \tag{11}
$$
We have translated to center zero. Bounded $R$ follows from (1), so let $R\to\infty$. Work on $D=Q_3^\circ$ in coordinates $x$ divided by $R$, thus a physical point is $Rx$. Tile the physical domain by unit squares. For each meeting tile take its approximating isometry $A_i(y)=U_i y+a_i$ on the concentric square of radius two, and put $\varepsilon_i$ equal to the root mean square error there. Then
$$
                         \sum_i\varepsilon_i\le C\nu(Q_{40R})=o(R).
$$
The elementary isometry comparison [LatticePhases (3)](LatticePhases.md) gives, on adjacent tiles with both errors small, a unique aligning rotation and a translation in $\Lambda$ after which the two rotations and the two isometry values all differ by $O(\varepsilon_i+\varepsilon_{i'})$ on both tiles. For that comparison the overlap contains a disk of fixed radius and Chebyshev gives the required fraction. On pairs with a large error the bounded metric suffices.

Consequently the tile rotations modulo $\mathcal R$ have total jump integral $o(1)$ in the normalized square. They converge in distance in $L^1$ to a sequence of constant rotation classes. Indeed use $U_i\mapsto\exp(6\mathrm i\arg U_i)$, bi-Lipschitz on rotation classes, and compare two points along a horizontal then vertical line, averaging the jump sums over both points. Choose one point as representative. Let $B$ be a representing rotation, depending on the member of the sequence. Pass to a subsequence on which $B$ converges.

Choose a reciprocal basis $m_1,m_2$ of length $b_*=2/\sqrt3$ with angle $120^\circ$ and let $m_3=-m_1-m_2$. Define $e_j$ by the limit of $B^t m_j/b_*$, and $t_j=Je_j$. On the tiles within angular distance $.2$ of $B$ choose the unique representative $U_i$ within this angle, applying the same lattice rotation to the isometry. Use a smooth cutoff $\chi_i$ on rotation classes equal to one at distance at most $.05$ and zero at distance at least $.1$ from $B$. On all other tiles take $\chi_i=0$. For an arbitrary rotation $B'$ tending in distance to $B$, set
$$
        f_j(x)=\chi_i\exp\big(2\pi\mathrm i\,m_j\cdot
                                  (A_i(Rx)-B' R x)\big).          \tag{12}
$$
Where $\chi_i=0$ the choice of representative is immaterial. On neighboring tiles in the support the rotations align as already chosen for small errors, and lattice translations disappear on exponentiation. Across a cutoff boundary use the Lipschitz estimate for $\chi_i$. Thus the total jump integrals are $O(\sum\varepsilon_i/R)=o(1)$, and (3) holds since the product is $\chi_i^3\to1$ in $L^1$. On the open tiles the integrals of $|\nabla f_j|$ are $o(R)$ in total by the convergence of the rotation classes.

To verify (4), write $U_i(B')^t$ as rotation through $\gamma_i$ close to zero on the support. If $e_j'=(B')^t m_j/b_*$ then the phase gradient there, up to a common scalar, is
$$
           (\cos\gamma_i-1)e_j'-\sin\gamma_i\,J e_j' .
$$
It is orthogonal to $e_j'-\tan(\gamma_i/2)J e_j'$. Use this last vector as $e_j+b_j$, extending the coefficient $\tan(\gamma_i/2)$ by a smooth cutoff in the rotation class vanishing outside distance $.2$ from $B$. The integral norm of $b_j$ tends to zero, and its total variation tends to zero by the tile rotation estimate. This verifies the transport assumptions with the **exact** phase gradient.

For $B'=B$ and a nonzero smooth cutoff $\psi$ supported in $D$, the median $M$ of $t_1\cdot\xi$ in the Fourier distribution of $\psi f_1$ is $o(R)$. In fact $\psi f_1$ has bounded supremum and total variation $o(R)$ including jumps. Its squared $L^2$ translation difference is at most $o(R)|h|$ at shift $h$ by the $L^1$ translation bound and boundedness. Average this over a disk of shifts of radius $1/R$. By Plancherel, at $|\xi|\ge cR$ for any fixed $c>0$ the resulting multiplier is bounded below by a positive constant depending on $c$, since the normalized disk average of $|1-\exp(2\pi\mathrm i \xi\cdot h)|^2$ vanishes only at zero frequency and tends to two at infinity in the rescaled variable. This proves the claim.

Choose $B'$ by a rotation of $B$ through an angle tending to zero so that
$$
                         R t_1\cdot((B')^t-B^t)m_1=M .
$$
The derivative with respect to the angle at zero divided by $R$ tends to $-b_*$. This multiplies (12) for index 1 by a plane wave shifting its median exactly to zero. The other two functions use the same $B'$. Section 3 now gives strong local $L^2$ convergence along a subsequence to unit functions $f_j^\infty$.

## 5. Identification of the remaining frequency

By (5) the limit $f_j^\infty$ depends only on $t_j\cdot x$ in $D$, since sections of this square by parallel lines are intervals. By (3) their product is one. Thus
$$
        f_j^\infty(x)=\exp(2\pi\mathrm i(c_j+\omega t_j\cdot x)),
                 \qquad c_1+c_2+c_3=0\pmod1                       \tag{13}
$$
for a common real $\omega$. To justify the assertion with almost everywhere equalities, work first in any small rectangle in the two coordinates $t_1\cdot x,t_2\cdot x$. The third coordinate is minus their sum. Integrate the equation for the first factor as the conjugate product of the others against a smooth probability density of the second coordinate with support inside the rectangle. This gives a continuous representative for the first factor by translation continuity in integral norm. Use the other pairs of coordinates in smaller neighborhoods to do the same for each factor. Then the equation holds everywhere locally. Take continuous local logarithms. The ordinary additive-argument equation up to a constant gives equal constant slopes, by comparing shifts of equal size in the first and second coordinates and using continuity of the resulting additive increment. The slopes and constant phases agree on overlaps, giving (13) by connectedness.

Choose $a$ with $m_j\cdot a=c_j\bmod1$ using the reciprocal basis. Rotate $B'$ on the left through $-\omega/(Rb_*)$ to get $U_*$. On $Q_1$ uniformly,
$$
             m_j\cdot (U_*-B')Rx=\omega t_j\cdot x+o(1).
$$
The rotation classes are already close to $U_*$ in measure. Equations (12)–(13) now give that $A_i(Rx)$ is close to $U_*Rx+a$ modulo the lattice in measure, since the first two reciprocal coordinates determine this distance up to bounded factors. The assigned isometries themselves approximate the original field in mean square on $Q_1$ in normalized coordinates, with squared error $O(R^{-2}\sum_i\varepsilon_i^2)=o(1)$. This proves (11) by the bounded metric and the subsequence argument. All constants and the threshold implicit in (11) are uniform when the bounds in (1) are fixed.

## 6. From qualitative to linear control

For this section we use the earlier logarithmic bound [LatticePhases (5)](LatticePhases.md), with its fixed constants $K,A$. We first allow a larger dilation, say $Q_{10000R}$ on the right of (2), and write $M=\nu(Q_{10000R})$. Assume $R$ is large and $M/R$ sufficiently small. When $M=0$ apply (1) at this radius. Otherwise the large-ratio case follows by the bounded metric.

### 6.1 Angular errors off disks

Use the dyadic descendants of the square of side $64R$ down to sides in $[1,2)$. For each tile $i$ of side $r_i$ compare on the concentric square of radius $r_i$ to an optimal isometry $A_i$ with rotation $U_i$. Its error $\varepsilon_i$ satisfies
$$
 \varepsilon_i\le \min\left(1,\frac{K\log^A(2+r_i)}{r_i} M_i\right),
 \qquad M_i=\nu(Q_{40r_i}(\text{center of tile }i)).
$$
At each scale $\sum M_i\le C M$. By (11), for an arbitrarily small fixed $\delta>0$ one can choose $\kappa>0$ so that $\varepsilon_i\le\delta$ if $M_i\le\kappa r_i$. Take $M/R$ sufficiently small so the root is of this kind. Cover all tiles failing this condition by disks of total radii $O(M)$. Indeed take disjoint enlarged squares $Q_{40r_i}$ greedily in order of decreasing size. Triples cover the failed tiles, and the sum of the radii is bounded by a constant times $M/\kappa$. We may enlarge the covering disks by any fixed factors and include the entire closed unit-scale tiles with a failed ancestor.

On remaining leaf tiles use the representatives aligned successively to the root rotation $U$ by the isometry comparison in LatticePhases (3). Between a child and parent the rotation discrepancy is at most $C(\varepsilon_i+\varepsilon_{\rm parent})/r_i$ since the enlarged squares have an overlap of comparable diameter containing a disk. For bounded bottom scales one can use the rotation part of the metric directly. Their sum on a retained chain is $O(\delta)$ by geometric summation, so adjacent retained leaves also use consistent rotations, for $\delta$ small. Write $\gamma_i=|U_i-U|$ on such leaves. We have the summable bound
$$
                 \sum_{\rm retained\ leaves}\gamma_i^2
                              \le C\min(M,M^2).                   \tag{14}
$$
Here retain a leaf if every ancestor including itself passed. At a fixed scale $r$ the $L^2$ norm over retained leaves of the rotation change contributed by that level is at most a constant times $(\sum\varepsilon_i^2)^{1/2}$ over the tiles of that and the parent scale, since tile areas are $r^2$. Now at scale $r$
$$
 \left(\sum\varepsilon_i^2\right)^{1/2}
        \le C \min\left(
              \sqrt{\frac{M\log^A(2+r)}r},
                    \frac{M\log^A(2+r)}r\right).
$$
Use respectively $\varepsilon_i\le1$ and the sum of the $\varepsilon_i$. Each estimate sums geometrically with a polynomial factor in the scale index. The triangle inequality for the $L^2$ norm gives (14). The leaf side length lies in $[1,2)$. The same bound $C\min(M,M^2)$ holds for the sum of the leaf errors squared.

### 6.2 Line estimates and the slope

We recall the coupling explicitly to control also the normalization of the fitted rotation. Use the three reciprocal vectors $m_j$ as in §4 and now put
$$
                        t_j(x)=m_j\cdot JUx/R .
$$
For each of these three families of lines $t_j(x)=t$ count the following weights on the intersection with $Q_{20R}$:
* one for each covering disk met,
* $\varepsilon_i+\gamma_i^2$ for each retained leaf whose closure is met.

Let $w_j(t)$ be the resulting sum. By (14), the bounded leaf widths and the sum of the radii,
$$
                         \int w_j(t)\,dt\le C M/R .               \tag{15}
$$
For a line with $w=w_j(t)\le\eta_0$, where $\eta_0<1$ is a small fixed constant, there is no disk hit. On that entire line segment the phase
$$
                        m_j\cdot(A_i(x)-Ux)\pmod1
$$
has oscillation at most $C w$. Indeed jumps at boundaries cost $C(\varepsilon_i+\varepsilon_{i'})$ by comparing the overlapping doubled leaves, including all incident leaves at corners. On a leaf the derivative in the unit line direction $U^t m_j/|m_j|$ has magnitude $|m_j|\gamma_i^2/2$ by the cosine identity. This is the place where (14) is used. Fix any consistent assignment on tile boundaries.

Put $b=C_1 M/R$ for a sufficiently large fixed $C_1$ and take $M/R$ small enough. In $[-8,8]$ the set $w_j>b$ has measure at most $.001$ in each family by (15). On each good line with $w_j\le b$ choose the phase at its closest point to the origin. At triples of good parameters of sum zero, the common intersection is in $Q_{20R}$ by the angles between the vectors. The phases sum to $O(b)$ modulo one at the chosen points, since they sum to zero at the intersection. Lemma 1 of LatticePhases gives constants $a_j$ with sum zero modulo one and common real slope $\omega$, so that on every line $|t|\le2$ with $w\le\eta_0$,
$$
             m_j\cdot(A_i(x)-Ux)=a_j+\omega t+O(b+w)\pmod1 .
$$
For a line with $b<w\le\eta_0$ use its intersection with a good line having parameter in $[-1/2,1/2]$ such that the third line is good as well, then the oscillation bound. The needed other parameters are in $[-3,3]$.

Choose $a$ with $m_j\cdot a=a_j\bmod1$ and write
$$
                         B(x)=(I+(\omega/R)J)Ux+a .
$$
On $Q_R$ each $|t_j(x)|\le2$. When two line weights are at most $\eta_0$ the basis property gives
$$
           \operatorname{dist}(A_i(x)-B(x),\Lambda)
                  \le C(b+w_{(2)}(x)),                             \tag{16}
$$
where $w_{(2)}$ is the middle of the three weights at $x$. Otherwise one can use the bounded covering radius. The integral of $w_{(2)}^2$ is at most $C M^2$, since the middle square is bounded by the sum of pair products and (15) applies in each pair of independent coordinates. In particular the portion of $Q_R$ where two weights exceed $\eta_0$ has area $O(M^2)$.

For the normalization of $B$, first observe $|\omega|\le C$ by the small root error. Indeed for more than $9/10$ of $Q_R$ all three weights are at most $b$ if $C_1$ is chosen sufficiently large. The root isometry gives arbitrarily small fixed discrepancy to the field on most of $Q_R$ by taking $\delta$ sufficiently small, allowing for its larger square. On most of $Q_R$ the same holds for the selected leaves by the bound on the sum of squared leaf errors and $M/R$ small. Thus on at least half the square the leaf and root comparison uses their already aligned rotations and has small fixed value discrepancy modulo translations. By (16) the root isometry and $B$ have small fixed value discrepancy modulo the lattice there. Their difference has linear part $(\omega/R)JU$, so the similarity comparison of LatticePhases (3) gives $|\omega|\le C$. For $M<1$ we also have $|\omega|\le C M$. Indeed select a leaf wholly inside $Q_R$ with at least half its area having all weights at most $b$, and with $\gamma_i\le C M/R$ by (14). Such a leaf exists by area counting, increasing the constant. On that leaf use (16) and the same similarity comparison at unit scale. The linear part of $B$ is within $C b$ of $U_i$, proving the additional bound.

Normalize the linear part of $B$ to a rotation with the translation unchanged. This costs $O(\omega^2/R)=O(M/R)$ in values, and the new rotation is within $C M/R$ of $U$. On $Q_R$ use (16), (14) and the squared leaf error bound, paying the bounded metric where two or more lines have weight above $\eta_0$. This includes every discarded leaf since every line there meets a covering disk. The total squared error is $O(M^2)$, proving (2) with the larger dilation.

Finally cover $Q_R$ by a fixed square mesh of overlapping squares of radii $R/1000$ whose $10000$-fold enlargements stay in $Q_{40R}$. For bounded $R$ use (1). Otherwise the larger-dilation estimate gives errors $O(\nu(Q_{40R})/R)$ on each. When the ratio is sufficiently small use (3) of LatticePhases on successive overlaps along a spanning tree. The number of squares is absolute, and the rotations and values after alignment compare over the full square with the same order of error. Otherwise use the bounded metric. This gives (2). $\square$

## 7. An independent closing of the estimate

For clarity we give a second way to close §6, avoiding the logarithmic bound entirely. It uses only the elementary comparison and three-line lemma in LatticePhases §§1–2. We include it because a direct iteration of a fixed multiplicative constant across scales could reintroduce a logarithm.

Induct on the radius in (2), with constant $K_*$ to be chosen. It suffices to treat $M_0=\nu(Q_{40R})<R/K_*$. Use a fixed cover by overlapping squares of radii $r=R/1000$ as in the last paragraph of §6. On each use §6 with $r$ in place of $R$ and $M_0$ as an upper bound for $M$. All tile radii $s$ are at most $64r<R/2$ and their $40$-fold enlargements are in $Q_{40R}$. The induction assumption gives $\varepsilon_i\le K_* M_i/s$. The root and retention checks use only (11), with fixed $\delta,\kappa$ chosen before $K_*$. The disk radii bound is $C M_0$, independent of $K_*$. If $M_0=0$ use (1).

Fix $s_0>2$. At scales $s\ge s_0$,
$$
 \sum_{i:r_i=s}\varepsilon_i^2
           \le C\min\left(K_* M_0/s,\ (K_* M_0/s)^2\right).
$$
At smaller scales use (1), with constants now allowed to depend on $s_0$. Write $T=C(s_0)+K_*/s_0$, increasing the first constant as needed. Summation in §6.1 gives
$$
       \sum_{\rm retained\ leaves}\gamma_i^2+
                       \sum_{\rm leaves}\varepsilon_i^2
                        \le C\min(T M_0,T^2 M_0^2).
$$
Here and below $C$ is independent of $s_0,K_*$, while $C(s_0)$ may depend on the local bounds in (1). In particular the line weight integral in (15) is at most $C T M_0/r$. Use $b=C_1 T M_0/r$ in §6.2. This is sufficiently small once $T/K_*$ is sufficiently small. In the comparison for $B$ the root discrepancy is bounded by $K_* M_0/(64r)$ by induction and also by the fixed small constant from (11). The leaf errors on a fixed large fraction of the square are bounded by $C T M_0/r$. The similarity comparison on the common good fraction therefore gives
$$
                            |\omega|\le C K_* M_0/r .
$$
The bound is also a small absolute constant by the qualitative estimate for the root and the choice of $T/K_*$. Thus normalization of $B$ costs at most $C K_* M_0/r^2$ both in the rotation and in values. Taking $r\ge s_0$ absorbs this into $C T M_0/r$. The estimates after (16) and the fixed covering give
$$
                             E(Q_R)\le C' T M_0/R
$$
with $C'$ independent of $s_0,K_*$. First take $s_0$ large, then $K_*$ large so that all smallness requirements for $T/K_*$ hold and $C'T\le K_*$. Also take $K_*$ large enough in (1) for $R\le1000s_0$. This closes the induction, using only radii less than $R/2$ in the induction step.

## 8. Consequences for packings and scores

Use the notation of LatticePhases for the packing problem with $P(\ell)=2\ell^2/\sqrt3+(1+1/\sqrt3)\ell$ and $d=1+(P(\ell)-n)_+$. Then Theorem 1 there holds with **$D=d$**, for $d\le c\ell$ with small absolute $c>0$. Indeed its §5 obtains (12) for $d=o(\ell)$. In the range $d\le c\ell$ the preliminary bound there is $D_1=O(\sqrt\ell+d)$. The crossing argument needs small $D_1/\ell$, and the error $O(1+D_1^2/\ell)$ is $O(d)$, as before. Equivalently the uniform assertion of (12) up to some $c\ell$ follows by contradiction from the uniform assertion on all sequences $d/\ell\to0$. The application of (2) and the period, reflection, matching and counting arguments of LatticePhases §§6–7 now give
$$
 \begin{split}
 N(\ell)&\le P(\ell)+C-c\ell
       \big(\|2\ell\|_{\mathbb T}+\|2\ell/\sqrt3\|_{\mathbb T}\big),\\
 \#\mathcal N(X,H)&\asymp\min(X,H^2)\qquad(H\ge H_0).
 \end{split}                                                       \tag{17}
$$
Here $N$ is the packing number and $\mathcal N(X,H)$ counts populations $X<n\le2X$ admitting at least one feasible spacing with $P(1/t)-n\le H$. The second estimate uses the lower bound already proved there. In particular all but a proportion $O(H^2/X)$ have **no feasible spacing** in such a capacity window if $H_0\le H\le\sqrt X$.

On the weighted exterior of the central hole, [ResonantTurns](ResonantTurns.md) holds with $A=0$ in its statements and estimates. In particular for every sufficiently large population
$$
                       \boxed{J(n)+K(n)\ge c\sqrt n}.             \tag{18}
$$
The number of nonempty clusters of supporting points in the fixed inner band is $\Theta(n^{1/3})$, of diameters $O(n^{-2/3})$ and with center separations $\gg n^{-1/3}$ in the normalized variable. The envelope error relative to $f+g/\sqrt n$ and the uniform distribution error for supporting slopes are of exact orders $n^{-2/3}$ and $n^{-1/3}$ respectively. Here the uniform errors are suprema as in (2)–(5) there.

We detail the two changes needed to apply that proof.

1. In (8) there use (2) here on the finitely many overlapping squares in the fixed exterior cover. The matching error on those squares becomes $O(d/\sqrt n)$. In this application $d$ is the score deficit of OuterResonance. The sum of errors in the reflected triangulation on the exterior is $O(d)$ by the weighted surface estimate, and $d/\sqrt n$ can be required sufficiently small in the nontrivial case. The comparison between first periods and the two axial reflections is unchanged. Hence the term subtracted in [ResonantTurns (7)](ResonantTurns.md) is at least $c\,\omega(\ell)/\sqrt n$.
2. For the midpoint argument use (9) there with $r=\lfloor c_0\sqrt n\rfloor$ instead of $o(\sqrt n)$. The consecutive blocks now have lengths bounded below by a sufficiently large fixed constant, by choosing $c_0$ small. The translated grid proof only needs this lower bound to fit the chosen grid interval, and gives $0<m-\alpha k\le C c_0$ with a constant independent of small $c_0$. In the quadrature of OuterResonance §4, a missing top strip of height $O(c_0/m)$ costs $O(c_0 m)$ in the sum. The discrepancy on convex sublevels is still $O(m)$, the site changes are in a level band of width $O(1/m)$ and the spread density error is $O(1/m)$. There are enough sites since the density interval is fixed below one. Thus the normalized score error at the midpoint is $O(n^{-1}+c_0/\sqrt n)$ with constants independent of small $c_0$. At the two endpoints $1/m\pm1/(10m^2)$, $\omega$ is bounded below by a positive absolute constant. Choosing $c_0$ small proves the strict midpoint gain $\gg n^{3/2}$ before normalization at all these disjoint intervals. This gives (18) and also the capped slope estimate in that note with $\gg\sqrt n$ intervals and cap scale $c n^{5/2}$.

All uses of increasing block lengths for the envelope estimate still have $r=o(\sqrt n)$. In the lower envelope error argument take $l=c_0 n^{-1/3}$ in place of $c_0 n^{-1/3}/\lambda^{A/3}$, since (12) there now uses threshold $C_0\sqrt n\,l^2$. That proof gives the two claimed matching lower orders.

In each of the intervals proving (18), the total decrease is at least $c n^{3/2}$ by monotonicity and the midpoint gain. There are at most $O(\sqrt n)$ disjoint intervals with such a decrease, by the total score. This last upper bound concerns intervals with a prescribed **amount of loss**. It gives no upper bound of this order for the number of events with arbitrary sizes, and (18) still allows continuous turns to account for all its events.

### Scope of the proof

The three-phase result uses analytic estimates. It requires no computer certificate. The square application uses the local geometric inequalities of Papers IV and V and the weighted verification in [WeightedCertificate](WeightedCertificate.md). The joint count here is analytic. The existing Lean proof in [JumpGrowth](../../Separation/JumpGrowth.lean) has exponent $1/4$.
