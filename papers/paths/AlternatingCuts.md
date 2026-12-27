# The sharp second-order width at the even records

At one family of transitions in [HoleWidth](HoleWidth.md), **alternating** the sizes of the displacements improves the quadratic gain by a factor of two. We prove the new coefficient is sharp for all high-scoring packings in the regime specified below. No prior labeling of a competitor is assumed. This is a result on the location and structure of a large decrease of the global value. It does not count that decrease as a discontinuity.

The argument has three parts. Pair the two traces at small opposite offsets from a mirror. The two resulting monotone comparisons determine the displacements on intervals between successive cuts up to an alternating constant. Use a horizontal step before entering the shadow of a hole to extend the comparison. Finally a determinant identity bounds the angular gain even on sets where the directions have no uniform pointwise limit.

[The score comparison](CutScore.md) treats both the maximum and its strict right trace at the explicit spacing, in the regime $mg\to\infty$.

[FoldedCuts](FoldedCuts.md) shows why the convergence of the width matters. At fixed positive surplus the same alternating packing admits a continuous improvement of the quadratic coefficient.

## 1. The threshold

Write $s=\sqrt3,\ \alpha=s/2,\ z=1/s$. Use the centered continuous hole, its projected width $W(b)$ in the coordinate $x-zy$ and the deficit $d$ of [HoleWidth §§1–2](HoleWidth.md). Take a sufficiently large **fixed** index $l$ and put
$$
 q+s p=(1+s)(2+s)^l,\qquad D=p-qz,\qquad W(b_*)=D.
$$
In particular $3p^2-q^2=2$, both $p,q$ are odd and coprime, and $b_*=b_{2l}$ in that note. The limiting hole is contained in the disk of radius $.44D$ since all its radii divided by $D$ tend to $\sqrt3/4$ as $l\to\infty$. In all of the following limits $p,q$ are fixed.

Let $m,k$ be positive integers, $k$ even, and take $n,m\to\infty$ with
$$
 b=1-\alpha n/m^2\to b_*,\qquad 0<g=\alpha k-m\le m^{-\epsilon},
 \qquad h=\frac{s g}{p+s q},\qquad L_0=m+q h .                     \tag{1}
$$
Here $0<\epsilon<1$ is fixed. Use the square of side $\ell$ at separation one, rescaling to the unit square for the score and for $F_n(1/\ell)$. As before,
$$
 d=1+\big((\mathcal B_n(\ell)-S(X))/n\big)_+ .
$$

**Theorem 1.** If $m\le\ell\le L_0$ and for a fixed $\theta>0$
$$
                        (d/m)^2\le g\,m^{-\theta},
$$
then every such configuration satisfies
$$
             \ell\ \ge\ L_0-\left(\frac{4pq}{(p+s q)^3}
                                                    +o(1)\right)g^2 . \tag{2}
$$
The same assertion holds with a fixed constant multiplying the deficit bound. At the upper value of the improvement in (2), the displacements in the tubes of §6 have alternating zero and full steps, in the limiting sense of §§4–7.

**Theorem 2.** Suppose in addition $W(b)\ge D$. There is a packing with $d=O(1+mg)$ and
$$
   \ell=L_{\rm alt}=m+q u=\alpha k-p v,\qquad
   v=\alpha-\sqrt{1-(1/2+u)^2},\qquad qu+pv=g ,
$$
where the small positive solution gives
$$
                  L_{\rm alt}=L_0-\frac{4pq}{(p+s q)^3}g^2+O(g^3).
                                                                    \tag{3}
$$
The score estimate also holds if $(D-W(b))_+=O(\sqrt g)$ with a fixed implicit constant. Thus for a sufficiently large fixed $C$ the infimum of sides in $[m,L_0]$ with $d\le C(1+mg)$ is $L_{\rm alt}+o(g^2)$ in this range. Indeed $g\gg1/m$ by the nonzero integer $3k^2-4m^2$, and then $((1+mg)/m)^2=O(g m^{-\epsilon})$.

For comparison, giving all cuts the same increment in [HoleWidth (4)](HoleWidth.md) gives $L_0-2pqg^2/(p+s q)^3+O(g^3)$. The improvement in (3) comes from the same $p,q$ and the same population.

## 2. The construction

Use the possibly inclined cuts, the integer $N=N(x,y)$, $M=2m$, coordinates $x=i/M,\ y=j/k$ and the prescribed grid parity of [HoleWidth §4](HoleWidth.md). In that construction replace $z$ there by the finite slope $k/M$ as specified there. Put
$$
          c=p-q-pq/2,\qquad
          P(r)=\frac{r-c}{2}+\frac{\xi}{4}(-1)^r,
                              \qquad \xi\in\{-1,1\}.              \tag{4}
$$
Since $2c$ is odd, $P(2c-r)=-P(r)$. Furthermore $P(r+2q)=P(r)+q$, $P(r-2p)=P(r)-p$ and successive increments of $P$ alternate between zero and one. Write $P_\pm=P(N(x,\pm y))$ and place the vertices at
$$
              (i/2+u(P_++P_-),\ \alpha j+v(P_+-P_-)).
$$
A unit up-right step leaves $P_+$ fixed and increases $P_-$ by zero or one, and a down-right step interchanges the roles. Along a rightward horizontal step neither decreases. These statements apply off the fixed mesh buffer about the cuts. The diagonal steps have length one and horizontal steps have horizontal projection at least one. All other pairs are safe since the shifts are $O_{p,q}(g)$.

The inversion and **double** periods put the extreme labels on their walls. For instance at $x=1$ the first offset is $qu$, by using $(-1,-y)+(2,0)$, and at $y=1$ the second offset is $-pv$. Interior labels stay inside. The solution near zero exists by strict increase, and $v=u/s+4u^2/(3s)+O(u^3)$ gives $u=h+O(g^2)$ and (3).

Select by potential on the reference mesh, avoiding the cut buffers. The argument of [HoleWidth (9)](HoleWidth.md) gives
$$
              d\le C_{p,q}\big(1+mg+m(D-W(b))_+^2\big).
$$
Only the displacements and mesh errors enter that estimate, through the bounds $O(g)$ in the large square and $O(g/m^2)$ for the unit-square mesh lengths relative to $1/\ell,\alpha/\ell$. This proves Theorem 2.

There is also an interpolation of (3)–(4). For any fixed $-1\le\xi\le1$ let $w_\pm=(1\pm\xi)/2$ and $v(t)=\alpha-\sqrt{1-(1/2+t)^2}$. Solve
$$
             qu+p\big(v(w_+u)+v(w_-u)\big)=g
$$
near zero. Use $uP$ for horizontal offsets. For the vertical offsets use the function on integers with successive increments $v(u(P(r+1)-P(r)))$, odd under $r\mapsto2c-r$. Such a function exists since paired increments are equal, and its change over two steps is $v(w_+u)+v(w_-u)$. The same verification applies. The coefficient in (3) becomes $2pq(1+\xi^2)/(p+s q)^3$.

## 3. The field for an arbitrary competitor

We give the details connecting the lattice arguments to the limiting comparisons, since the behavior **on** thin bands of sites matters at second order.

Take an arbitrary sequence in Theorem 1. By shrinking $\epsilon,\theta$ if necessary, we have the hypotheses on $g,d$ in [ClearChannels §1](ClearChannels.md), with its exponent in the term $m^\theta(d/m)^2$ chosen strictly smaller than both our $\theta$ and the new $\epsilon$. The initial constants there for $a$ are replaced by the present convergence to $1-b_*$ and the bounds on the hole below. In particular its $G$ is $O(g)$. Enlarge the physical square to $\ell'=\ell+O(m^{-4})$, project at the walls and reflect as in [ReflectedFans §1](ReflectedFans.md). We interchange axes as necessary. On any fixed bounded system of periods the physical label is $(i/2,\alpha j)$, $i+j$ of one parity, and the reflected site's displacement from that label is $(U,V)$. Limits of the fields are in the normalized coordinates $(x,y)=(i/M,j/k)$. The centers are $(1/2,1/2)+\mathbb Z^2$.

We will use the following two estimates.

1. On each fixed exterior with positive clearance from the actual limiting holes, remove disks with sum of radii $o(m)$ in large-square units. On retained edges
   $$
                \sum \big|\Delta(U,V)\big|^2=o(mg).               \tag{5}
   $$
   This is [ClearChannels §3, (7)](ClearChannels.md), taking a sufficiently small positive $\nu$ with $3\nu/2<\theta$. Its proof uses only a fixed positive lower bound for the weight in this exterior with buffers. Equivalently apply [ExteriorCoordinates (3)](ExteriorCoordinates.md) with the discarded fraction tending sufficiently slowly to zero. The labels of the power estimates can be used throughout, since their displacements on the retained set are $o(1)$ in large-square units, so labels agree on overlapping exteriors. Take a countable exhaustion if necessary.
2. Where the distance to the centers is greater than $.90D$, remove further disks of total radii $o(m)$. On the remaining vertices $|(U,V)|\le Cg$. Here use [ClearChannels §§3–5](ClearChannels.md) with center radii $.442D,\ .89D,\ .90D$ in place of $.504D,\ 1.012D,\ 1.015D$. To check the change, the initial estimates hold beyond $.442D$ since the holes have radius less than $.44D$ with fixed margin. The mirror paths in the bands of §4.1 there have fixed clearance independent of small $D$. In §4.2 the angular width is at most $2\arcsin(.442/.89)<\pi/3$, so at most one signed direction is obstructed. The exceptional-line estimate and tree of turns use the same exponents, with terminal length $\lfloor10^{-5} Dm\rfloor$ and total length less than $.01 Dm$. This gives the claimed bound for all retained vertices. Filling the removed disks with zeros, cutting off outside the finite system and setting zero on the excluded center disks, the signed telescopes and weak gradient estimate of §6 there give
   $$
      \sum |\Delta(U,V)|^2=O(mg^2),\qquad
           \sum |\Delta(U,V)|=O(mg\log(2+m)).                     \tag{6}
   $$
   Indeed the bound on the number of differences larger than $rg$ is $Cm/r$, with $O(m^2)$ differences in all and maximum $O(g)$. Use the filled field for (6), on smaller exteriors and systems when needed.

By the proof of [HoleWidth §5](HoleWidth.md) with its paired paths and (5), $\ell=L_0+o(g)$. For clarity, starts in a fixed small open disk close to $(1/2-z/2+1.18D,0)$ have both diagonal segments and bridges at positive clearance, as also detailed in §6 below. Only $o(m^2)$ of the starts meet an exclusion, each edge occurs at most $O(m)$ times, so some pair has error $o(g)$ by (5). This gives the lower bound on $\ell$ and the other bound is a hypothesis.

Put
$$
                A=\frac{U+sV}{2h},\qquad B=\frac{U-sV}{2h},
                     \qquad H=A+B=U/h .                          \tag{7}
$$
Use subscripts $+,-,0$ for steps $(1,1),(1,-1),(2,0)$ respectively. Projection of the length tests bounds the negative parts of $\Delta_+ A,\Delta_- B,\Delta_0 H$ by $C|\Delta(U,V)|^2/g$. For horizontal tests omit the horizontal mirror rows and the artificial edges crossing a vertical mirror on the rows of opposite parity to the mirror sites. In particular on rows of full width, meaning $j\equiv i+j\bmod 2$ on the chosen parity, horizontal tests work across all vertical mirrors except at the excluded neighborhoods. These conventions are those of ReflectedFans.

On the open region of part 2 we extract strongly locally $L^1$ convergent fields $A,B$, denoting the limits by the same letters. To see compactness, the three projected differences have total absolute sum $O(m)$ by signed telescoping for the filled fields. Exceptional horizontal steps and the boundaries cost $O(m)$ by boundedness. On each elementary triangle the three projections determine the symmetric gradient of the physical displacement divided by $h$. On scaling the physical coordinates by $1/m$ this gives a bounded integral of the norm of the symmetric gradient of the compactly supported interpolant. This implies $L^1$ compactness directly. For $e=\operatorname{sym}\nabla u$ use $\Delta u_i=2\sum_j\partial_j e_{ij}-\partial_i\operatorname{tr}e$. On a bounded observation set the corresponding derivatives of the planar logarithmic fundamental solution can be truncated at a fixed large radius. Their $L^1$ translation continuity gives uniform translation continuity of the fields. The replacement of the physical scaling by $(i/M,j/k)$ is an affine change tending to the identity. The cellwise constants have the same limit by (6), also when only every second row is used.

We record how we take **line comparisons**. On each fixed buffered exterior in part 1, all but $o(m)$ lines of each family avoid the disks and accumulate $o(1)$ negative error on the scaled projections, by (5) and the sum of radii. In the horizontal family use full-width rows off the horizontal mirrors. When necessary include the part 2 disks for observing endpoints there. Thus a comparison between two open regions with limits can be passed along the segment even if its middle lacks the uniform bound of part 2. One can take the initial endpoint at a varying mesh site and a fixed or independently varying length, rounding to steps. A translation by a fixed rounded number of steps preserves the area count, and the limiting translations are the ones of the continuum lines. Strong $L^1$ convergence on the endpoint regions then gives the comparison almost everywhere by integration. Restricting to full-width rows preserves the limit. The same conclusion applies for almost every pair of endpoints on the lines by integrating also in length. In a concatenation with intermediate sites lacking the bound we use a fixed length for each leg first, so each intermediate site is a translate of the variable initial site. In particular each offending line removes only $O(m)$ choices in a two-dimensional set of starts. Parities and a prescribed full-width row parity for one leg can be enforced by rounding lengths by at most two steps. We use such comparisons only with strict clearance and can exhaust open sets by compact subsets.

Consequently the limit $A$ is nondecreasing along $(z,1)$, $B$ along $(z,-1)$, and $H$ along $(1,0)$ wherever these comparisons apply. The mirror and period formulas include
$$
 \begin{aligned}
 A(x+2,y)&=A(x,y)+q, & A(x,y+2)&=A(x,y)-p,\\
 A(-x,-y)&=-A(x,y),&
 B(x,j+t)&=A(x,j-t)+jp\qquad(j\in\mathbb Z).
 \end{aligned}                                                     \tag{8}
$$
For instance $V$ at mirror $j$ is $j(\ell'-\alpha k)$ and $s(\ell'-\alpha k)/h\to-p$. Reflections are used on retained sites before filling. The discarded areas are $o(1)$ after normalization.

## 4. The intervals on a mirror

Here all slopes are limiting ones. Take the floor formula of HoleWidth without inclining the cut, only as an index on each strip. At integer height $j$ set
$$
 \begin{split}
 a&=x-zy,\\
 N_j(a)&=\sum_{\nu=0}^{q-1}
      \left\lfloor a-\tfrac12-\tfrac D2+z(\tfrac12+j-1-\nu)\right\rfloor
                                                       -(j-1)p,\\
 I_j(r)&=\operatorname{int}\{a:N_j(a)=r\},\qquad r\in\mathbb Z .
 \end{split}                                                       \tag{9}
$$
These are intervals with simple unit jumps, and $I_{j+q}(r)=I_j(r)+D$. In passing from $j$ to $j+1$, the boundary near $a_c=1/2-z(j+1/2)$ modulo one moves from $a_c-D/2$ to $a_c+D/2$. All other boundaries stay put. This follows by removing the last term and inserting the new one in (9). In particular both endpoints of $I_j(r)$ are nondecreasing in $j$. A line $a=\mathrm{const}$ with $a\in I_j(r)\cap I_{j+1}(r)$ clears the hole between the mirrors, since the projected closed interval of that hole has endpoints $a_c\pm D/2$ up to horizontal translation.

For $0<i<q$, $\lceil iz\rceil-iz>2.36D$ by [ClearChannels (5)](ClearChannels.md), or by the preceding record in HoleWidth. Applying this to $q-i$ also gives $\{iz\}>1.36D$, since $(q-i)z=p-D-iz$. Every interval in (9) thus has length greater than $1.36D$. At a given mirror every point in the interior of an interval belongs to at least one of the corresponding intervals on the two adjacent mirrors. In fact the only points lost on either side are in the two projected intervals about successive half levels. Their centers modulo one are separated by at least $1-z$, so they do not overlap. The boundaries at the other mirrors can be ignored in almost-everywhere statements.

**Lemma.** There is a number $-1\le\xi\le1$ such that on a neighborhood of each compact subinterval of $I_j(r)$ at the mirror,
$$
                       A(x,y)=P(r),\qquad x-zy\in I_j(r),          \tag{10}
$$
almost everywhere, with $P$ as in (4). Here the neighborhood can be taken sufficiently small for that subinterval. In particular on an entire clear line between successive mirrors $A=P(r)$ wherever the bounded limit is used, in the almost-everywhere sense.

*Proof.* For small positive $t$ pair the two offsets from the mirror by setting
$$
           T_j(a,t)=\tfrac12\big(A(a+zj,j+t)+A(a+zj,j-t)\big).
$$
With (8) this is $(H(a+zj,j+t)-jp)/2$, hence nondecreasing in $a$. The same $a$ gives $T_{j+1}(a,t)\ge T_j(a,t)$ where $a\in I_j(r)\cap I_{j+1}(r)$ with sufficient margin for the shifts $\pm zt$. Indeed the two individual diagonal comparisons hold by §3. We work on compact subintervals first, choosing $t$ sufficiently small in all finitely many comparisons.

Let $I_j(r)=(L,R)$ and let $[u,v]\subset I_j(r)$ be a short interval with $v-u<D$. There is an open set of $a_*$ satisfying
$$
               \max(v,L+D)<a_*<\min(u+D,R).
$$
By monotonicity of the endpoints, $a_*$ belongs to the same numbered interval at **every** mirror from $j$ through $j+q$. Also $a_*+D$ works from $j+q$ through $j+2q$. Starting inside $[u,v]$, move to $a_*$ at mirror $j$, proceed at constant $a_*$ through $q$ strips, move to $a_*+D$, traverse another $q$ strips, then move to the initial argument plus $2D$. Every comparison is nondecreasing and (8) gives the initial value at the end, since $2D+2qz=2p$. Hence $T_j(\cdot,t)$ is constant on $[u,v]$ almost everywhere, for almost every small $t$. All uses of variable arguments can be made in open intervals with fixed positive margins, so the comparisons on sets of full measure suffice.

Overlapping short intervals give constancy on arbitrary compact subintervals. The constants for the same $r$ on any two neighboring mirrors agree for small $t$ by the same chain, using a compact subinterval of the shared range. Thus both individual diagonal comparisons in their average are equalities on any compact subinterval of $I_j(r)\cap I_{j+1}(r)$. The limit is monotone on each line where observed. For example equality from $j-t$ to $j+1-t$ gives constancy along the line across mirror $j$ in a small neighborhood, and equality from $j+t$ to $j+1+t$ gives this at $j+1$. More precisely fix a sufficiently small positive $t$ for which the equalities hold almost everywhere, and shrink the argument interval by more than $zt$ at each end. On this smaller interval there is a function $f_j(a)$ with $A(x,y)=f_j(x-zy)$ near $j$. One of the two neighboring strips always suffices by the disjointness of the projected intervals just proved. For compact subsets use finitely many such neighborhoods.

Now $2T_j(a,t)=f_j(a-zt)+f_j(a+zt)$ there. Letting $t\downarrow0$ through the full-measure set and using $L^1$ continuity of translations shows $f_j$ is constant. The identical comparisons across the overlapping strips identify its value $C_r$ independent of $j$. This also gives the claim between mirrors by comparing to both ends from the bounded observation set.

By horizontal monotonicity of $T_j$, $C_{r+1}\ge C_r$. The periods in (8) give $C_{r+2q}=C_r+q$ and $C_{r-2p}=C_r-p$. The inversion formula for the floors, $N(-x,-y)+N(x,y)=2c$ off their boundaries at the mirrors, gives $C_{2c-r}=-C_r$. Since $\gcd(p,q)=1$ and $2c$ is odd, $C_r-(r-c)/2$ is two-periodic with opposite values. The monotonicity gives (4) with $|\xi|\le1$. This proves the lemma. $\square$

At the mirrors the same lemma with $x+zy$ in place of $x-zy$, using $N_{-j}$, gives $B=P(N_{-j}(x+zj))$ by (8). Between mirrors only the one clear projection may be known. The next step determines the **other** one in the required tubes.

## 5. Passing the shadow of a hole

Take a strip between two successive mirrors. Translate one of the hole centers to $(0,0)$ and in this paragraph measure both coordinates in units of $D$. Use $a=x-zy,\ b'=x+zy$ in these local coordinates. To avoid confusion with the area parameter write $b'$ only for this local second coordinate. The shadow on each projection is $[-1/2,1/2]$.

Suppose $|a|>1.17$ for the chosen center and its translates. Then $A$ is given by the common index on the bottom and top mirrors. If $b'$ lies outside the shadows, $B$ has the same property in the downward direction. The issue is $|b'|<1/2$ for one center. Consider first $a<-1.17$, so $y>0$. In the downward direction the boundary indexed at $b'=-1/2$ on the upper mirror moves to $b'=1/2$ on the lower one. We prove that $B$ has the **upper** mirror value in this case. It is the value given by extending the upper mirror's constant interval vertically in the coordinate $b'$ up to the half level.

First take $-1.16<a<-1.15$ and $|b'|<1/2$. The point has $y>.65/(2z)>.56$ and distance to the center greater than $.99$ by the normal projection on $a$. Thus the bounded limit exists there, and $A$ is the common mirror value. Call this value $C$. On the top mirror the $a$ interval ending at $1/2$ begins to the left of $-1/2-1.36$, since its right boundary has just moved to the right by one. On the upper mirror the $b'$ interval beginning at $-1/2$ ends to the right of $-1/2+1.36$. Call the latter interval's value $C'$. In particular $B\ge C'$ at our point by the incoming diagonal.

Move horizontally right by $d'$ so $.50<b'+d'<.52$. At the new point
$$
                   -1.16<a+d'<-.13 .
$$
The up-right ray to the upper mirror therefore gives an upper bound $C$ on the first projection. It is already above the entire disk of radius $.44$. The down-right ray to the lower mirror gives an upper bound $C'$ on the second projection, since $b'+d'$ is past the shadow and still in the indicated interval. Both rays stay clear of other centers for sufficiently small $D$. The horizontal comparison now gives
$$
               C+B=H(\text{initial point})\ \le\ C+C'.
$$
For this argument one need not assert convergence at the new point. Take a fixed $d'$ with the strict margins on a small open set. Use one full-width row, then bound the two projections there separately by the two diagonal segments to small neighborhoods of the indicated mirrors, using fixed lengths on a smaller open set. Sum the two bounds at the new point before passing to the limit. This is precisely the concatenation in §3. Since the displacement bound is only proved outside the larger disk, this distinction is useful. A countable cover gives $B=C'$ almost everywhere on the initial region.

For a point farther back on the same downward line, with $a<-1.17$ and still inside this strip, the comparison from the upper mirror gives the lower bound $C'$, and continuation to $-1.16<a<-1.15$ gives the upper bound. This comparison takes place above $y=.56$ and the indicated short range of $a$ is still within the strip. Central inversion about the hole center is not needed. Global inversion $(x,y)\mapsto(-x,-y)$ sends the opposite case $a>1.17$ to the case just proved at the opposite center. Thus in that case $B$ has the lower mirror value.

In summary, where the first projection stays farther than $1.17D$ from all relevant projected centers, $A$ is constant along its clear lines. In the upper half of a strip $B$ is the step function of $x+zy$ from the top mirror, and in the lower half it is the one from the bottom mirror. These definitions agree locally across the half level on this region, since there $b'=a$ in the local coordinates. Values on the boundaries of the steps can be ignored. Reflection in a horizontal mirror interchanges the families. All the comparisons with the limiting hole use either an open margin in its projection or the bound $.44D$ on its radius.

## 6. Energy on the clear tubes

In the original normalized coordinates take starts in a small open disk close to
$$
                         (1/2-z/2+1.18D,\,0).
$$
As in [ClearChannels §2](ClearChannels.md), the next $q$ half levels in either vertical direction have absolute projected offsets greater than $1.17D$. Indeed at the indicated start the offsets modulo one are $1.18D+jz$ for $0\le j<q$, and §4 bounds the other side of the gap by $2.36D$. Shrink and slightly displace the disk to retain strict margins, to have the two diagonal segments miss corners and to have the horizontal bridges miss all mirrors. The bridges of length $D$ go right from the end of each segment. Repeat each traversal twice, so the two bridges for the two signs coincide modulo periods of height two on each repetition. The up-right and down-right segments have limiting directions $(z,1),(z,-1)$, each with vertical range $q$. Their normal clearance is greater than $1.17D/\sqrt{1+z^2}>1.01D$.

On the initial mirror the $a$ values of the bridge translated back by $(p,q)$ lie at offsets $.18D$ through $1.18D$ from the next center's projection, up to the small start perturbation. The boundary at $-D/2$ moves to $D/2$ across that center. The interval beginning at $-D/2$ on the initial mirror has length greater than $2.36D$, because it shrinks by $D$ and the new length is greater than $1.36D$. Thus the bridge has an open buffer with **both** indices fixed by §4, using (8) and the integer period formulas for the indices. This applies to both signs and repetitions. Near the starts and ends displaced from a mirror use (10), so the slightly shifted endpoints cause no extra crossing.

On an open tube about either rising segment, (10) and §5 imply the following local description. $A$ is constant, and $B$ is a step function of $x+zy$ with nonnegative jumps $w_+,w_-$ in alternation, allowing zero. Along the segment the second index increases by one at each crossing. At a half level there is no extra change by §5. At an integer mirror the neighboring descriptions agree. Over two rising segments the total increase in that index is $4pq$, by the end translation $(2p,2q)$ in $N(x,-y)$ and the constant indices on the bridges. Thus the total sum of the squared jumps crossed is
$$
                     2pq(w_+^2+w_-^2)=pq(1+\xi^2).               \tag{11}
$$
The descending segments have the reflected description. Only finitely many local rectangles with compact buffers are needed for these statements over the closed support of a sufficiently small start disk.

### 6.1 Projected variations

Use again the discrete fields of §3 including the zero filling. On compact subsets of the rising tubes, with the same convention for the constant bridge tubes,
$$
               \sum (|\Delta_+ A|+|\Delta_- B|)=o(m).              \tag{12}
$$
Indeed the negative parts cost $o(m)$ by (5) and the $o(m)$ edges crossing the exceptional disk boundaries. The signed sums against smooth compactly supported tests, divided by $m$, tend to zero by summation by parts and strong convergence, since the respective directional derivatives of the limiting fields vanish. Use a nonnegative cutoff equal to one on the compact subset. In this argument $k/(2m)\to z$.

On the same compact sets
$$
                         \sum(\Delta_0 H)_-=o(m).                  \tag{13}
$$
Besides the ordinary edges as in (12), we must account for the artificial steps across a vertical mirror and all horizontal steps on the horizontal mirrors. The mirrors are transverse to the step lines $x+zy=\mathrm{const}$, so neighborhoods of arbitrarily small total length on the mirrors cover the finitely many intersections. These cost at most $C$ times that length times $m$, plus $O(1)$ by boundedness. Elsewhere the limiting fields are locally constant. On such a patch the discrete $A$ at vertices on or immediately next to a mirror converges in mean there to its limiting constant, using (12). Indeed move each of these vertices along its $+$ line to any of a fixed positive fraction of $m$ successive vertices within the patch. Each line is used with bounded multiplicity because it is transverse to the mirror. Averaging the endpoint error costs $o(m)$ by the strong area convergence, and the sum of the variations on the lines costs $o(m)$ by (12). Use $-$ for $B$. This proves (13) by taking the lengths to zero.

### 6.2 The determinant

For a smooth test function $\phi$ supported in these tubes one has
$$
 \sum\phi\,(\Delta_0 H)^2
      =\sum\phi\big((\Delta_- A)^2+(\Delta_+ B)^2\big)+o(m).        \tag{14}
$$
On the elementary parallelogram of the steps $+,-$ based at a vertex, the two routes to its far corner show
$$
      \Delta_0 A=\Delta_- A+e,\qquad
      \Delta_0 B=\Delta_+ B+e',
$$
where each difference on the right may be taken on **either** of the two parallel edges, with sums of absolute errors $o(m)$ by (12). Since the fields are bounded, it remains to show $\sum\phi\,\Delta_0 A\Delta_0 B=o(m)$.

Interpolate $(A,B)$ on the two triangles cut by the diagonal joining the two near neighbors of the base. Use lattice coordinates in the ordered basis of the $+,-$ steps. On either triangle the determinant of the gradient is
$$
          (\Delta_+ A)(\Delta_- B)-(\Delta_- A)(\Delta_+ B),
$$
using differences on its own sides. Thus its integral on the parallelogram equals $-\Delta_0 A\Delta_0 B$ up to summably $o(m)$ errors. The integral of $\phi$ times the determinant is $o(m)$ by integrating $d(A\,dB)$ by parts. More explicitly the derivative of the rescaled test in lattice coordinates is $O(1/m)$, the field is bounded, and the integral of the gradient norm on the patch is $O(m\log(2+m))$ by (6). Interior edge integrals cancel because the tangential traces agree. Changing the test to the base value in each parallelogram has the same error bound, using bounded gradients. This proves (14).

### 6.3 The size of one step

In a rectangle with one limiting step of height $w$ or no step ($w=0$), for nonnegative smooth compactly supported $\phi$ in a smaller rectangle,
$$
 \limsup\frac1m\sum\phi\,(\Delta_0 H)^2
                \le 2z\,w^2\int_{\rm step}\phi(x(y),y)\,dy .       \tag{15}
$$
Use rectangles whose two vertical sides are in the constant regions, taking the right side beyond the step on every row. Almost every row in the counting sense, apart from $o(m)$ rows, has a point with error $o(1)$ in each of two fixed narrow end strips, by strong convergence. We can require total negative variation $o(1)$ on each of those rows by (13). Between those points each positive increment is at most $w+o(1)$. On the omitted rows the whole sum of squares in the rectangle is $o(m)$ by boundedness, (13) and telescoping the signed changes on each row. Negative increments on all rows contribute $o(m)$ as well. Now
$$
             m^{-1}\sum\phi\,\Delta_0 H\ \longrightarrow\
                         2z\,w\int_{\rm step}\phi(x(y),y)\,dy
$$
by summation by parts using $k/m\to2z$. This proves (15), including the constant case. Partitions of unity give the corresponding sum over steps for arbitrary compact tests in the tubes.

It follows from (12), (14) and (15) that
$$
 \limsup\frac1m\sum\phi\,\frac{|\Delta_+(U,V)|^2}{h^2}
             \ \le\ \frac43\,2z\sum_{\rm steps}w^2
                                       \int\phi(x(y),y)\,dy .      \tag{16}
$$
In fact $U/h=A+B,\ V/h=(A-B)/s$. The $+$ difference of $A$ costs $o(m)$, so the factor of $(\Delta_+ B)^2$ is $1+1/s^2$. The nonnegative other term in (14) can be discarded. On a bridge tube the left side with $\Delta_0$ is zero in the limit, by (12), the two routes used in (14), and (14)–(15) with $w=0$. This is why convergence in area by itself would not suffice for the quadratic coefficient.

## 7. Averaging the complete traversals

Use a smooth nonnegative density $f$ of integral one supported in the small start disk of §6. On the matching parity of mesh vertices choose a start with probabilities proportional to $f$. A traversal consists of $qk$ diagonal steps, then $(pM-qk)/2$ horizontal steps. Repeat once for each sign. The two signs use the same start. The sum of the radii of the exceptional disks is $o(m)$, so the probability that either repeated path hits a disk is $o(1)$ by the parallel-line count of HoleWidth. In computing upper bounds on the expected squared changes we use the filled field and include all starts, with nonnegative squared costs.

For a rising segment the limit of the averaging test in (16) is of the form
$$
                     \phi(x,y)=\int_0^q f(x-zt,y-t)\,dt ,
$$
translated for the repetition. Indeed the normalization of the discrete probabilities is $mk(1+o(1))$, and division by $k$ in the sum of the translated start weights gives a uniformly converging Riemann sum. Uniform test errors are harmless by (6). Inserting this test in (16), the factor $2z$ cancels the Jacobian for each crossing of $x+zy=\mathrm{const}$ by the segment of direction $(z,1)$. Thus the expected sum of $|\Delta_+(U,V)|^2/h^2$ over both rising traversals is at most
$$
                           \tfrac43 pq(1+\xi^2)+o(1)
$$
by (11). The descending bound is identical. The horizontal sums contribute $o(1)$, since there are $O(m)$ offsets and the normalized squared costs in the bridge tubes sum to $o(m)$. Conditioning on avoidance of all disks changes these upper bounds by at most $o(1)$. We may therefore take a pair of repeated paths with total normalized squared error at most $\tfrac83pq(1+\xi^2)+o(1)$.

For a physical vector $e+w$ with unit reference vector $e$ and length at least one use $e\cdot w\ge-|w|^2/2$. Take dot products along the two repeated paths with $(1/2,\alpha)$ and $(1/2,-\alpha)$, respectively. The common bridges use the sum $(1,0)$ since the paths agree modulo their physical periods on these steps. The net displacement changes for the two paths are $(2p(\ell'-m),\pm 2q(\ell'-\alpha k))$. Consequently
$$
         2(p+s q)(L_0-\ell')\le
                        \left(\tfrac43 pq(1+\xi^2)+o(1)\right)h^2 .
$$
The perturbation $O(m^{-4})$ is $o(g^2)$. Using $h=s g/(p+s q)$ gives the more precise bound
$$
            \frac{L_0-\ell}{g^2}
                 \le \frac{2pq(1+\xi^2)}{(p+s q)^3}+o(1).         \tag{17}
$$
This holds after any extraction giving the limiting fields. In particular (2) follows by subsequence contradiction. Equality to leading order requires $|\xi|=1$ on each such extraction. This completes the proof of Theorem 1. $\square$

## 8. Consequences for every large population

For any fixed $0<\eta<\epsilon/2$ there exist numbers $\omega_n\downarrow0$ such that for every large $n$ and every $1\le r\le n^{(1-\epsilon)/2}$ there are $r$ disjoint interior intervals of the form
$$
          \left[\frac1{L_{\rm alt}},\
             \frac1{L_{\rm alt}-\omega_n g^2}\right]               \tag{18}
$$
each with decrease at least $c\,n^{5/4-\eta/2}\sqrt{r\log n}$. Here the $m$ are distinct, $m\asymp\sqrt n$, $g\asymp r\log n/m$, $W(b)>D$ and $b\to b_*$. All variables in an interval refer to its own $m,k$. In particular the width of each interval is $o(r^2\log^2 n/n^2)$. No rate of decay in the little-oh is asserted.

Indeed take
$$
                        b_*+1/\log n\le b\le b_*+2/\log n
$$
and divide the $\asymp m/\log n$ integers into $r$ consecutive blocks. The translated grid argument of [ClearChannels §7](ClearChannels.md) in each block gives an $m$ with the stated size of $g$, taking $k=2\lceil m/s\rceil$. Use Theorem 1 with a smaller exponent than $\epsilon$ and with $\theta=2\eta$. At the right end of (18) no packing has $d\le m^{1-\eta}\sqrt g$ if $\omega_n$ tends to zero sufficiently slowly. This follows uniformly by contradiction from (2)–(3), by taking a decreasing majorant of the positive part of the worst normalized excess beyond (3) and adding $1/\log n$.

The left end has $d=O(1+mg)=o(m^{1-\eta}\sqrt g)$ by Theorem 2. As in [HoleWidth §6](HoleWidth.md) the bulk term cannot increase, and any increase of the surface term is $O(ng^2)$ by the local Lipschitz bounds at this fixed $b_*>0$. Thus the decrease is $\gg nm^{1-\eta}\sqrt g$ as claimed. Since the intervals have distinct nearby integer reciprocal sides they are disjoint. Strict feasibility follows from $b_*>0$ by translation averaging on a slightly dilated lattice.

The bound is on the sum of jump and continuous losses. Even equality in (17) leaves the possibility of continuous changes very near the limiting cuts. No count of right drops follows from (18).

## 9. Checks

From the repository root run

~~~sh
python3 scripts/weighted_flux/alternating.py
~~~

The script uses integer and rational arithmetic. It checks the intervals on the mirrors, the twofold repetitions, the step counts with both choices of alternating phase, and the diagonal and horizontal increments on finite grids with an inclined cut. The limiting passage and the energy inequalities in §§3–7 are analytic.
