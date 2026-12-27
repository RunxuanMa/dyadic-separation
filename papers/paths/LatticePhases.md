# Recovering a triangular lattice in the presence of defects

The subsequent [linear rigidity estimate](PhaseRigidity.md) removes the logarithms in Theorems 1–2 and gives $\#\mathcal N(X,H)\asymp \min(X,H^2)$ for $H\ge H_0$. The arguments below include the independent earlier proof used in one of the two derivations of the linear estimate.

We give a quantitative extension of [SurfaceMatching](../square/SurfaceMatching.md). The defect is allowed to grow. The estimate applies, for example, to any deficit of order $O(\ell^{1-\epsilon})$ for fixed $\epsilon>0$.

Set
$$
 s=\sqrt3,\qquad \alpha=s/2,\qquad
 P(\ell)=\ell^2/\alpha+(1+1/s)\ell,\qquad
 d=1+(P(\ell)-n)_+ .
$$
Let $Y$ be an arbitrary set of $n$ points of mutual distances at least one in $[0,\ell]^2$. The following estimates are uniform. Constants may be large.

**Theorem 1.** There are absolute constants $A,C,c>0$ with the following property. Put $D=d\log^A(2+\ell)$. If $\ell$ is sufficiently large and $D\le c\ell$, there are positive integers $M,k$ satisfying
$$
 |2\ell-M|+|2\ell-sk|\le C D/\ell,\qquad |M^2-3k^2|\le C D.       \tag{1}
$$
After interchanging the axes if needed, for some $p\in\{0,1\}$ one can discard at most $C D^2$ sites on each side and bijectively match the rest of $Y$ and
$$
 X_p=\{(i\ell/M,j\ell/k):0\le i\le M,\ 0\le j\le k,\quad
                            i+j\equiv p\bmod 2\}
$$
with **sum of squared distances** at most $C D^2$. Here distances are in the square of side $\ell$. For bounded $d$, the earlier proof gives (1) and the matching with $D$ replaced by a constant.

The proof allows dislocations. It uses local choices of triangular coordinates without continuing them around holes. Two independent reciprocal lattice coordinates detect a translation modulo the lattice. A third direction couples their one-dimensional variations. At a point it suffices to control the best two of three lines, an observation used for the square-integrable estimate in §4.

## 1. A local lemma for three phases

Throughout, $\mathbb T=\mathbb R/\mathbb Z$ with its usual distance, also denoted by $\|\cdot\|_{\mathbb T}$ on differences. All error bounds in $\mathbb T$ are in this distance. Write $I=[-8,8]$.

**Lemma 1.** Let $G_j\subset I$ be measurable, each omitting length at most $.001$. Suppose measurable $f_j:G_j\to\mathbb T$ satisfy
$$
  \|f_1(t_1)+f_2(t_2)+f_3(t_3)\|_{\mathbb T}\le b
       \quad(t_1+t_2+t_3=0,\ t_j\in G_j).
$$
There are real $\omega$ and $a_j\in\mathbb T$ with $\sum a_j=0$ such that
$$
         f_j(t)=a_j+\omega t+O(b),\qquad t\in G_j\cap[-3,3].
                                                                    \tag{2}
$$
The implied constant is absolute.

*Proof.* It suffices to consider small $b$. For $|h|\le1$ consider increments $f_j(x+h)-f_j(x)$ at good pairs, $|x|\le4$. For different indices $i,j$ compare the two triples using $(x+h,y)$ and $(x,y+h)$, with third coordinate $-x-y-h$. The increments differ by at most $2b$ whenever this last coordinate is good. For two starting points on the same line choose a common $y\in[-1,1]$ on another line, requiring $y,y+h$ and both third coordinates to be good. The exclusions have measure at most $.004$. This bounds the difference by $4b$. The same comparison through a good starting point in $[-1,1]$ bounds differences across any two indices by $O(b)$. All third coordinates used lie in $I$.

Exponentiate by $u\mapsto e^{2\pi i u}$ and average the first increments with $x\in[-1,1]$, $x,x+h\in G_1$. The mean is continuous in $h$ by translation continuity in $L^1$ (extend the functions by zero outside the good set). For small $b$ it is nonzero. Normalize to modulus one and take a continuous real lift $g(h)$ with $g(0)=0$. Thus every tested increment equals $g(h)+O(b)$ modulo one. If $|h|,|k|,|h+k|\le1$, use a common good triple $x,x+h,x+h+k$ on the first line, with $|x|\le1$. It follows that
$$
          |g(h+k)-g(h)-g(k)|\le C b
$$
over the reals, since the defect is within $Cb$ of an integer on a connected set and is zero at the origin.

For $|h|\le1/4$ average $g(x+h)-g(x)$ for $0\le x\le1/2$. This average differs from $g(h)$ by $O(b)$ and has derivative $2(g(h+1/2)-g(h))=2g(1/2)+O(b)$. Thus $g(h)=\omega h+O(b)$ there. Any two good points in $[-3,3]$ can be joined in a bounded number of steps of length at most $1/4$ through good points there, by the small excluded length. This proves (2) with some constants $a_j$. A good triple in $[-1,1]$ of sum zero exists by the same measure estimate. Change one constant by $O(b)$ to make their sum zero. $\square$

## 2. A metric for triangular coordinates

Let $\Lambda$ be the unit triangular lattice with a horizontal unit vector and a lattice point at zero. Denote by $\mathcal R$ the six rotations preserving $\Lambda$. A coordinate at a point is a pair $(U,y)$, with $U\in SO(2)$ and $y\in\mathbb R^2$, taken up to
$$
       (U,y)\sim(gU,gy+\lambda),\qquad g\in\mathcal R,\quad\lambda\in\Lambda .
$$
Use the quotient distance
$$
 d_\Lambda((U,y),(V,z))
     =\min\left(1,\min_{g\in\mathcal R}\left\{
       |U-gV|+\operatorname{dist}(y-gz,\Lambda)\right\}\right).
$$
Matrix norms here are operator norms. The action preserves the product distance, so this is a metric on classes. Write $[A](x)=(U,A(x))$ in this metric for an affine orientation-preserving isometry $A(x)=Ux+a$. A general measurable field of classes will be denoted by $\mathcal F(x)$.

We use the following comparison. Suppose two isometries $A,B$ have $d_\Lambda([A],[B])\le e$ on at least half of a disk of radius $r\ge1$, where $e$ is sufficiently small. There is a unique **rotation** $g\in\mathcal R$ possible on this set, since distinct ones have distance at least one. Then
$$
 |U_A-gU_B|\le C e/r,\qquad
 |A(x)-gB(x)-\lambda|\le C e                                      \tag{3}
$$
on the disk for some $\lambda\in\Lambda$. The second estimate extends to any fixed enlargement with adjusted constant. Indeed a difference of two positive planar similarities (allowing a zero linear part) has linear part a similarity or zero. For such an affine difference, knowing just that its value is within $e$ of $\Lambda$ on half a disk suffices. If the image has radius $u>0$, the fraction within $e$ is at most $C e^2(1+u)^2/u^2$ by disk packing. This forces $u\le C e$, proving both estimates. The argument works with any fixed positive fraction, balls or squares, using suitable constants.

Write $Q_R(x)=x+[-R,R]^2$, omitting the center when it is zero. For a square $Q$ let
$$
    E(Q)=\inf_A\left(\fint_Q d_\Lambda(\mathcal F(x),[A](x))^2\,dx\right)^{1/2}.
$$
The infimum is attained by compactness, with the translation taken modulo $\Lambda$.

**Theorem 2.** Let $\nu$ be a locally finite positive measure on the plane. Suppose that for every fixed $R_0$ there is a constant $C_0(R_0)$ such that
$$
  E(Q_R(x))\le C_0(R_0)\nu(Q_{40R}(x))\qquad(1\le R\le R_0).        \tag{4}
$$
Then there are a universal $A>0$ and a constant $K$ depending only on the bounds in (4) such that
$$
   E(Q_R(x))\le K\frac{\log^A(2+R)}R\,\nu(Q_{40R}(x))\qquad(R\ge1). \tag{5}
$$
All logarithms are natural. In §5 the input is an elementary bound on any bounded patch.

## 3. From overlapping squares to line estimates

We prove (5) by induction on scales. All constants denoted by $C$ in §§3–4 are absolute and may change. They do not depend on the exponent $A$. Center at zero. For large $R$ put $r=R^{3/4}$, and set
$$
     e=K\log^A(2+R)\nu(Q_{40R})/R,\qquad \lambda=(.8)^A .
$$
Assume $e<1$, since otherwise there is nothing to prove. We take $R$ above an absolute threshold so $r\ge1$, $r/R$ sufficiently small and $\log(2+r)/\log(2+R)\le .8$. The bounded range of radii will be covered by (4). The case $e=0$ follows directly from (4) at this fixed radius.

Tile the plane by half-open squares of side $r/10$, retaining the tiles that meet $Q_{20R}$. For a tile with center $p_i$ take the larger square $Q_i=Q_r(p_i)$. By induction there is an isometry $A_i$ giving mean square discrepancy at most $e_i^2$ on $Q_i$, where
$$
 e_i=K\log^A(2+r)\nu(Q_{40r}(p_i))/r,\qquad
                   r\sum_i e_i\le C\lambda R e .                  \tag{6}
$$
Here the enlarged squares have bounded overlap and are contained in $Q_{40R}$. If two tiles touch, their larger squares overlap in a disk of radius $r/2$. By Chebyshev's inequality and (3), provided $e_i+e_j$ is smaller than an absolute threshold, their rotations can be aligned up to $C(e_i+e_j)/r$ by a unique choice from $\mathcal R$. After this alignment their values differ modulo $\Lambda$ by at most $C(e_i+e_j)$ throughout both tiles.

For any line $l$ let $w(l)$ be the sum of $e_i$ over tiles whose closures meet $l$ inside $Q_{20R}$. In any direction the integral over parallel lines, parametrized by signed perpendicular distance divided by $R$, satisfies
$$
                         \int w\le C\lambda e .                    \tag{7}
$$
Indeed each tile occurs for parameter length $O(r/R)$. For an absolute sufficiently large $C_1$ set $b=C_1\lambda e$. For each direction the set with $w>b$ has length at most $.0001$ in this parameter. The constant also allows a change of parameter by any fixed factor between $1/2$ and $2$. Choose $A$ large enough that $b$ is smaller than all fixed smallness thresholds below.

Choose a horizontal and a vertical line of weight at most $b$ through the middle strip of respective offsets $[-R,R]$. Pick a rotation $U$ of a tile at their intersection. On both lines we may represent all rotations $U_i$ of adjacent tiles within $C b/r$ of $U$. This follows by summing the comparisons along each line, since each tile is convex. At crossings or tile corners all incident tiles have been included. No consistency of the lattice **translations** is needed.

Let $m_1,m_2$ be a basis of the reciprocal lattice $\Lambda^*$ of length $2/s$ at angle $120^\circ$, with $m_3=-m_1-m_2$. Thus any two are a basis. Write $J$ for counterclockwise rotation through $90^\circ$ and introduce the three coordinates
$$
               t_j(x)=m_j\cdot J U x/R .
$$
The lines $t_j(x)=t$ have directions $U^{-1}m_j$. For $|t|\le8$ such a line meets at least one of the two reference lines in $Q_{20R}$. Indeed solve its equation for the variable whose coefficient has larger magnitude. Also, if $t_1+t_2+t_3=0$ and $|t_j|\le8$, the corresponding intersection is in $Q_{20R}$ by the basis angle and length.

Fix a small absolute $\eta>0$. For every such line with $w=w(l)\le\eta$, starting at a reference line and summing along the tiles gives representatives satisfying
$$
                         |U_i-U|\le C(b+w)/r .                     \tag{8}
$$
Use $\eta$ small and $b<\eta$ so all such choices coincide when the same tile occurs on several lines, by uniqueness of the near rotation. The translations of $A_i$ are now fixed modulo $\Lambda$. The phase
$$
            m_j\cdot (A_i(x)-Ux)\pmod1
$$
has oscillation at most $C(b+w)$ along the line inside $Q_{20R}$, using at each $x$ its assigned tile. Indeed the jumps across tile boundaries sum to $O(w)$ by (3). Within tiles its derivative along the unit line direction is
$$
           m_j\cdot(U_iU^{-1}-I)m_j/|m_j|
                  =-\tfrac12 |m_j|\,|U_i-U|^2.
$$
Thus the total change inside tiles is $O(R(b+w)^2/r^2)=O(b+w)$. The use of a quadratic error here permits a power reduction in scale.

## 4. Coupling the three directions and estimating the square error

For $j=1,2,3$ take $G_j$ to be the parameters in $I$ having $w\le b$. Define $f_j(t)$ to be the phase of §3 at the closest point of that line to the origin. This choice is measurable. At any triple of good parameters of sum zero, evaluate the three phases at their common point. They sum to zero modulo one since $m_1+m_2+m_3=0$ and the orientation representative is common. By the oscillation estimate, Lemma 1 applies with error $C b$. It gives $a_j,\omega$ in (2).

For $|t|\le2$ and $w\le\eta$ the phase on the **whole** line in $Q_{20R}$ satisfies
$$
          m_j\cdot(A_i(x)-Ux)=a_j+\omega t+O(b+w)\pmod1 .          \tag{9}
$$
For this, choose a second good parameter in $[-1/2,1/2]$ such that the third is also good. The third lies in $[-3,3]$. Use (2) at the common point and move along the given line. This step controls intermediate weights without discarding all lines with $w>b$.

Choose $a$ with $m_j\cdot a=a_j\bmod1$ and set
$$
               B(x)=Ux+a+(\omega/R)JUx .
$$
For $x\in Q_R$, all three coordinates have magnitude less than two. If at least two weights are at most $\eta$, choose the two smallest. Denote the middle weight by $w_{(2)}(x)$. The basis property and (9) give
$$
              \operatorname{dist}(A_i(x)-B(x),\Lambda)
                    \le C(b+w_{(2)}(x)).                          \tag{10}
$$
On an absolute positive fraction of $Q_R$ all three weights are at most $b$, by (7) and the choice of $C_1$. In fact we can take more than $9/10$. Some whole tile in $Q_R$ has this property on at least half its area, since the tiles meeting its boundary cover area $O(Rr)$. On that tile (10) for these points and the similarity comparison in (3) yield
$$
        |U_i-(I+(\omega/R)J)U|\le C b/r,\qquad |\omega|/R\le C b/r
$$
using (8). Normalize the linear part of $B$ to a rotation to obtain an isometry $A_*$ with the same translation. Its values in $Q_R$ differ from $B$ by $O(R b^2/r^2)=O(b)$. Its rotation differs from $U$ by $O(b/r)$.

By (8) and (10), on the assigned tile at every $x\in Q_R$ we have
$$
          d_\Lambda([A_i](x),[A_*](x))\le C(b+w_{(2)}(x)).
$$
This holds also if $w_{(2)}>\eta$, by truncation of the distance at one. Let $w_j(t)$ denote the line weight in family $j$. The square of the middle weight is bounded by the sum of the three pair products. Each product has integral at most $C R^2\lambda^2 e^2$, by the linear change of variables $x\mapsto(t_j,t_k)$ and (7). Therefore
$$
 \begin{split}
  \int_{Q_R} d_\Lambda(\mathcal F(x),[A_*](x))^2\,dx
    &\le C R^2(b^2+\lambda^2 e^2)+C r^2\sum_i e_i^2\\
    &\le C R^2\lambda^2 e^2                                      \tag{11}
 \end{split}
$$
by (6). Choose $A$ so large that all smallness requirements and $C\lambda^2<1$ hold. Choose $K$ to handle bounded radii by (4). This closes the induction, since repeated reduction $R\mapsto R^{3/4}$ reaches that range. Theorem 2 follows.

## 5. The distortion measure of the reflected packing

We apply the local geometric estimates of Papers IV and V in their original length units. We spell out the dependence on $d$. The input from Paper IV includes its interval verification of the oriented triangle and wall inequalities.

First complete $Y$ to a maximal packing, adding $O(d)$ sites by the upper bound of [SquareSurface](../square/SquareSurface.md). Move the walls out slightly for general position, keeping a square of side $\ell'$ with $\ell\le\ell'\le\ell+\ell^{-3}$ and covering radius less than one. Write $L=2\ell'$. Work relative to the new lower left corner. We assume $d=o(\ell)$, which holds in Theorem 1 since $D\le c\ell$.

The estimates of [SquareSurface §§1–5](../square/SquareSurface.md) give, after choosing the dense and sparse pair of walls, the following bounds.
* The sum over inner triangles of the largest edge excess is $O(d)$.
* The number of exceptional wall steps and the sum of the nonexceptional wall errors of its §5 are $O(d)$.

Indeed in its §§1–2 one still has the preliminary total excess $O(\ell)$. The first comparison now gives $D_1=O(\sqrt\ell+d)$ in its (8), since the only change to the right side is $O(d)$ in bounding $2P-2n'$, with $n'$ the completed population. This is $o(\ell)$. The crossing strip argument in §3 still picks a common sign and bounds the sum of squared orientation errors by $O(\ell+D_1^2)$ including the boundary strip. In §4 the new error is $O(1+D_1^2/\ell)=O(d)$, so its (11) and (6) give the two asserted bounds by the same local wall estimates. All walls are treated by one common interchange of axes.

Project the sites of depth less than $1/4$ to the corresponding walls, in both coordinates at a corner. Reflect and repeat periodically with periods $Le_1,Le_2$, identifying coincident images. Let $\mathcal T$ be a periodic Delaunay triangulation. As in [SurfaceMatching §1](../square/SurfaceMatching.md), we have a fixed positive lower bound on site separation, circumradii bounded by $1+\sqrt2/4$, triangle diameters below three and areas bounded below. In one period,
$$
       \sum_{T\in\mathcal T} b_T\le C d,\qquad
           b_T=\max_{E\subset\partial T}\big||E|-1\big| .          \tag{12}
$$
In fact the proof there is local. The corners, exceptional steps and regions where the sum of errors within fixed distance exceeds a small fixed constant affect $O(d)$ sites by bounded overlap. Elsewhere projection errors and errors in the reflected triangular fans are bounded by a constant times those local sums. The strict empty circles for all such fans make them reflection invariant. In particular the triangulation is respected by both axial reflections off a set of area $O(d)$ per period, even if cocircular polygons were triangulated asymmetrically. The sum of squared projection distances is $O(d)$.

On each triangle choose an orientation-preserving affine map $F_T$ taking the vertices onto a unit elementary triangle of $\Lambda$. Its rotation $U_T$ is the rotation in the polar decomposition of its linear part. Put
$$
  \mathcal F(x)=(U_T,F_T(x))\quad (x\in T^\circ),\qquad
      \nu=\sum_T b_T\delta_{z_T}
$$
where $z_T$ is the centroid. The class does not depend on the chosen image or on the cyclic identification, since positive lattice isometries act transitively on oriented elementary triangles with a marked vertex. Values on edges can be ignored. The field is periodic. For any of the two axial reflections $S$ and a fixed reflection $H$ through a symmetry axis of $\Lambda$ containing zero,
$$
              \mathcal F(Sx)=(H U_T S,H F_T(x))                   \tag{13}
$$
off the exceptional set. This operation on classes is well defined and isometric.

To check (4) on bounded squares, every $F_T$ has derivative within $C b_T$ of $U_T$ by its Gram matrix, using the uniform shape bounds. Along a common edge one can choose the second image triangle to be the one across the image edge from the first, with both vertex images agreeing. The rotations then differ by $O(b_T+b_{T'})$ by evaluating on the edge tangent. Compare on $Q_R$ the first-order isometries given by these rotations at the centroids, passing to classes. The discrepancy for two neighbors is at most $C(R_0)(b_T+b_{T'})$ since the coordinates agree on their edge. The triangles meeting the square are joined by edge paths there, allowing a small enlargement to avoid exceptional vertex crossings. All needed centroids are in $Q_{40R}$. Sum along simple paths and use that the pointwise error from the centroid isometry on $T$ is at most $C b_T$. This proves (4) without any assumption on the degree sequence. The same argument applies after translating the square.

## 6. Period arithmetic and matching

By (5) at radius $2L$ and (12) there is an isometry $A(x)=Ux+a$ with mean square discrepancy $O(E^2)$ in $Q_{2L}$, where $E=D/L$. The constant $c$ in Theorem 1 is chosen so that all the bounds below requiring $E$ small hold. Periodicity gives
$$
                  \operatorname{dist}(L U e_j,\Lambda)\le C E .  \tag{14}
$$
Indeed compare the two isometries at $x,x+L e_j$ for a common typical $x\in Q_L$. The rotations already agree, so the unique near element of $\mathcal R$ is the identity. For a reflection $S$ use (13) to compare the two positive isometries $A(x)$ and $H A(Sx)$ in $Q_L$. On at least half this square the discrepancy is $O(E)$ by (13) and Chebyshev's inequality. Thus (3) gives a linear reflection $H_S\in\mathcal R H$ satisfying
$$
 |U S-H_S U|\le C E/L,\qquad
             \operatorname{dist}(a-H_S a,\Lambda)\le C E .        \tag{15}
$$
Take $S$ to be the horizontal reflection. Its fixed axis is mapped within angle $O(E/L)$ of one of the six lattice mirror axes. Thus $U$ can be replaced by an exact rotation $U_0$ identifying these axes with $|U-U_0|\le C E/L$. The perpendicular lattice mirror axis then corresponds to the other reflection in (15), since the possible axes are separated. This replacement changes pointwise discrepancy on the square by $O(E)$.

After interchanging axes if necessary, $U_0^{-1}\Lambda$ is the triangular lattice with horizontal period one and vertical period $s$. In these axes (14) implies (1), since the nearest lattice vectors to $Le_j$ must lie on the corresponding axes when $E$ is small. For $z=-U_0^{-1}a$, (15) gives $2z_1\in\mathbb Z+O(E)$ and $2z_2\in s\mathbb Z+O(E)$ by the same argument. Therefore the lattice $U_0^{-1}\Lambda+z$ differs by a translation of size $O(E)$ from
$$
              \Lambda_p=\{(i/2,\alpha j): i+j\equiv p\bmod2\}
$$
for some $p$.

The integral estimate implies a vertex estimate. On each triangle in the original square or meeting it, with vertex $v$, compare $F_T$ with $A$ after replacing $U$ by $U_0$. At any interior $x$ with discrepancy $\Delta(x)$ sufficiently small, choose the aligning lattice isometry there. The derivative difference is at most $C b_T+\Delta(x)$. The image of $v$ is a lattice point, so
$$
      \operatorname{dist}(v,\Lambda_p)\le C(E+b_T+\Delta(x)).
$$
For larger discrepancy the same estimate holds by the bounded covering radius. Square and integrate on the triangle, use its area lower bound, (12) and the integral estimate. Restoring the projections and original corner costs $O(d+1)$ in sum of squares. We obtain
$$
               \sum_{y\in Y}\operatorname{dist}(y,\Lambda_p)^2
                             \le C D^2 .
$$
Discard the points farther than $1/10$ from this lattice. The remaining nearest lattice points are distinct and have $0\le i\le M$, $0\le j\le k$, by (1) and the size of the gaps outside this index rectangle. Rescaling the ideal lattice to $X_p$ costs another $O(L^2 E^2)$ in sum of squares. Finally $\#X_p=P(\ell)+O(D)$ by (1) and rounding the parity count. Thus the number of unmatched points on the lattice side is $O(D^2)$ as well. This proves Theorem 1.

## 7. How far the capacity method reaches

For $X\ge2$ and $H\ge1$ let $\mathcal N(X,H)$ consist of the integers $X<n\le2X$ admitting an $\ell>0$ with a unit-separated packing of $n$ sites and $P(\ell)-n\le H$. This is an upper envelope of the populations that could have even one true jump at such a separation. It does not require optimality. Equivalently one may take $\ell=1/T_n$ by monotonicity.

**Corollary.** For all large $X$ and $H\ge H_0$ with $H_0$ a sufficiently large absolute constant,
$$
  c\min(X,H^2)\le\#\mathcal N(X,H)
       \le C\min(X,H^2\log^{2A}(2+X)).                            \tag{16}
$$
The upper estimate holds also for $H\ge1$. In particular for every fixed $0\le\beta<1/2$, at most $O_\beta(X^{2\beta}\log^{2A}(2+X))$ integers in $(X,2X]$ admit **any** feasible spacing $t$ with $P(1/t)-n\le n^\beta$. For the others the count of true jumps in the entire indicated window is zero, even if there are jumps elsewhere.

*Proof.* In the upper bound assume $H\log^A(2+X)\le c_0\sqrt X$, since the other case follows by enlarging the implied constant. Write $B=H\log^A(2+X)$. By the capacity upper bound and the assumed deficit we have $\ell\asymp\sqrt X$. By (1),
$$
      k\asymp \sqrt X,\qquad |sk-M|\le C B/\sqrt X,\qquad
                 |n-(M+1)(k+1)/2|\le C B .
$$
The multiples of $s$ modulo one in this range are separated by $c/\sqrt X$ by taking the integer norm of their differences. Thus there are $O(B)$ pairs $M,k$ for sufficiently small $c_0$, with $O(B)$ possible populations for each.

For the lower bound it suffices to treat $H_0\le H\le c_1\sqrt X$. Take consecutive integers $k$ with $1.2X\le s k^2/2\le1.8 X$ and retain those with $\{s k\}\le c_2 H/\sqrt X$. They number at least $c_3 H$ for all large enough $H_0$. Indeed the largest gap for $m$ consecutive multiples is $O(1/m)$. Take a continued fraction denominator $q\le m$ of order $m$ using bounded partial quotients, and compare the first $q$ multiples to the translated $q$-grid, with error at most $1/q$.

Put $M=\lfloor sk\rfloor$ and $\ell=Mk/\sqrt{M^2+k^2}$. The even grid $X_0(M,k)$ has unit diagonals and horizontal edges of length greater than one. Thus it is feasible. Its size $N=\lceil(M+1)(k+1)/2\rceil$ satisfies $|N-P(\ell)|\le C(1+c_2 H)$ by $2\ell=M+O(c_2 H/\sqrt X)=sk+O(c_2 H/\sqrt X)$. Choose $c_2$ small and $H_0$ large to put this below $H/2$. Delete any number from zero to $\lfloor H/2\rfloor$ of its points. These populations are in the specified shell, and the intervals for successive retained $k$ are disjoint for small $c_1$, since $N$ increases by at least $c_4\sqrt X$ at every step. This proves the lower bound. $\square$

For $\beta=0$, the sharper bounded-deficit theorem of Paper IV gives $O(1)$ per dyadic shell. For $0<\beta<1/2$ the exponent $2\beta$ in (16) cannot be decreased, even without imposing arithmetic restrictions on $\ell$. A proof of divergence of $J(n)$ through **all** integers must handle spacings outside these windows. No inference about upper bounds for the total number of genuine jumps follows from (16).

An equivalent useful restriction on the packing number alone is
$$
 N(\ell)\le P(\ell)+C-
       \frac{c\ell}{\log^A(2+\ell)}
       \big(\|2\ell\|_{\mathbb T}+\|2\ell/s\|_{\mathbb T}\big).     \tag{17}
$$
Indeed if $D$ is small use (1) with $n=N(\ell)$, and otherwise use the bound one on the parenthesis. The absolute constant also absorbs the bounded excess allowed by Paper IV.

## Related work and scope

The use of a rotation estimate with defects is related to [Müller, Scardia and Zeppieri](https://doi.org/10.1512/iumj.2014.63.5330) and [Conti and Garroni](https://doi.org/10.5802/crmath.161) on incompatible fields. For context on planar crystalline defects see [Friedrich, Kreutz and Schmidt](https://doi.org/10.1007/s00205-021-01615-w) on sticky disks and [Fortuna, Garroni and Spadaro](https://doi.org/10.1002/cpa.22245) on grain boundaries. In (5) the quantity estimated includes the coordinate **value modulo translations** as well as the frame modulo rotations. The proof above does not use any of those results as a black box. It also does not extend the complete matching at exact population in Paper IV to unbounded $d$.
