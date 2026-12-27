# The first-order threshold for a tall grid as a function of hole width

In the negative mismatch case of [DiagonalChannels](DiagonalChannels.md), the leading coefficient of the critical side is selected by the **projected width** of the hole. We give its entire sequence of steps near saturation. The arithmetic includes both families of upper records of the rotation by $1/\sqrt3$. The comparison uses the original distance sum and tests all competitors. A discontinuity in the coefficient as a function of the limiting **area fraction** is distinct from a right drop of $F_n$ at fixed $n$.

[Alternating cuts](AlternatingCuts.md) improves the construction at the even records and proves a sharp second order estimate as the projected width approaches the lower endpoint of a step.

## 1. The coefficient and the score comparison

Put $s=\sqrt3,\ \alpha=s/2,\ z_0=1/s$. In the centered unit square use the unique continuous optimal density of [WeightedSurface §1](WeightedSurface.md) with cap $1/A$. Uniqueness also follows by averaging two optimizers, since their average must saturate the cap on a set and vanish elsewhere. Write $K_A$ for its closed convex central hole. With $b=1-A$ let
$$
             W(b)=2\max_{(x,y)\in K_{1-b}}(x-z_0 y).
$$
The hole has all square symmetries. For all sufficiently small $b>0$ the function $W$ is continuous and strictly increasing, and
$$
                         W(b)\sim \frac4{\sqrt{3\pi}}\sqrt b .     \tag{1}
$$

For positive integers $j$ set $d_j=\lceil j z_0\rceil-jz_0$ and list the successive strict lower records as $D_i=p_i-q_i z_0$, starting at $i=0$. Explicitly
$$
 \begin{aligned}
 q_{2l}+s p_{2l}&=(1+s)(2+s)^l,\\
 q_{2l+1}+s p_{2l+1}&=(3+2s)(2+s)^l .
 \end{aligned}                                                    \tag{2}
$$
For sufficiently large $i$ let $b_i$ solve $W(b_i)=D_i$. Define
$$
  \beta_i=\frac{s q_i}{p_i+s q_i}
          =\frac{3}{4+s D_i/q_i},
        \qquad  \beta(b)=\beta_i\quad(b_i<b<b_{i-1}).              \tag{3}
$$

Take positive integers $m,k$ with $k$ even, $g=\alpha k-m>0$ small, and a population $n$ with
$$
               b=1-\alpha n/m^2,\qquad L_0=m+\beta_i g .
$$
Measure separations as $1/\ell$ in the unit square. Use the reference $\mathcal B_n(\ell)$ of [OuterResonance](OuterResonance.md), and
$$
                    d(X,\ell)=1+((\mathcal B_n(\ell)-S(X))/n)_+.
$$

**Theorem.** Fix a sufficiently large $i$ and take $b$ in a compact subinterval of $(b_i,b_{i-1})$. For all large enough $m$ and $0<g\le g_0$ the following hold uniformly, with constants allowed to depend on the interval and $i$.

* There are configurations of separation at least $1/L_*$ with $d(X,L_*)\le C(1+mg)$, where, writing $p=p_i,\ q=q_i$,
$$
 \begin{gathered}
 v=\alpha-\sqrt{1-(1/2+u)^2},\qquad 2qu+2pv=g,
                    \qquad L_*=m+2qu=\alpha k-2pv,\\
 L_0-L_*=\frac{8pq}{3(p+s q)}u^2+O(u^3).                          \tag{4}
 \end{gathered}
$$
* For $m\le\ell\le m+g$ every configuration $X$ of separation at least $1/\ell$ satisfies
$$
                       \ell\ge L_0-C(d(X,\ell)/m)^2 .             \tag{5}
$$

In particular for a fixed sufficiently large $C_0$ the infimum of sides in $[m,m+g]$ admitting $d\le C_0(1+mg)$ lies **strictly below** $L_0$ by $\Theta(g^2)$. Here $g\gg1/m$ by the nonzero integer $3k^2-4m^2$. This gives a leading coefficient for the high-score threshold without a monotonicity assumption on the deficit. More generally when $g\to0$ even $d=o(m\sqrt g)$ requires $\ell\ge L_0-o(g)$. A statement about the loss of the global value follows in §6.

## 2. The width really increases

We record the dependence of the continuous optimization on $b$. Write $V_j$ for the two potentials at $0\le b_1'<b_2'\ll1$, $r_j(\omega)$ for the radial functions of the corresponding holes, and $t_j$ for the threshold minus the potential at zero. Use $D$ for the area of the symmetric difference of the holes and $d_0'=b_2'-b_1'$. The $L^1$ difference of the densities is at most $C D$ since $d_0'\le D$. Thus
$$
                  \|\nabla V_2-\nabla V_1\|_\infty\le C D .
$$
Their Hessians converge uniformly to the Hessian of the uniform-square potential as $b_2'\to0$, by splitting the integral at a small fixed distance from the test point and using the integrable inverse-distance bound. The limiting Hessian at zero is $\kappa I$ with $\kappa>0$. In a disk containing the holes, of radius $O(\sqrt{b_2'})$ by strong convexity, all radial derivatives at radius $r$ are $(\kappa+o(1))r$. This first gives $r_j(\omega)=(1+o(1))\sqrt{b_j'/\pi}$, uniformly, by integrating the squared radii (at zero take the point hole). It proves (1).

For monotonicity compare the two levels on a common ray, subtracting the values at zero. With $B(\omega)=r_2(\omega)^2-r_1(\omega)^2$ we get
$$
           \left|\frac{\kappa}{2} B(\omega)-(t_2-t_1)\right|
                \le o(1)|B(\omega)|+C\sqrt{b_2'}\,D .
$$
Indeed use the first potential for the difference of the two radii and the gradient comparison at the second radius. Since $\int B=2d_0'$ and $\int|B|=2D$ over the unit circle, integration gives $(t_2-t_1)=\kappa d_0'/(2\pi)+o(D)$. Substituting and integrating the absolute values yields $D\le d_0'+o(D)$, hence
$$
              B(\omega)=(1+o(1))\,d_0'/\pi                         \tag{6}
$$
uniformly, even when the two parameters are arbitrarily close. In particular the holes are strictly nested with uniform continuity of their radial functions for all small $b$. This proves the width assertions and also gives local Lipschitz bounds for the radius, thresholds and potentials away from $b=0$.

## 3. The records

The deficits of (2) start with $D_0=1-1/s$ and $D_1=2-s$, and $D_{i+2}=(2-s)D_i$. At even positive $i$ the quotient $D_{i-1}/D_i$ is $(3+s)/2$, and at odd $i$ it is $1+1/s$. In particular all deficits are positive, strictly decreasing and below one. Write $v_i=(p_i,q_i)$. The first two have determinant one and
$$
               v_{i+1}=\lceil D_{i-1}/D_i\rceil v_i-v_{i-1},
                                  \quad i\ge1 ,
$$
by (2). The $q_i$ strictly increase. No record occurs at $j=2$.

If a pair $(p,q)=a v_i+b'v_{i-1}$ has $q>0$ and $0<p-qz_0<D_i$, the coefficients are integers and $0<a+b'D_{i-1}/D_i<1$. Thus $b'$ must be negative (a positive $b'$ gives $a\le-b'$ and $q<0$). With $h=-b'\ge1$ we have $a\ge\lceil D_{i-1}/D_i\rceil+h-1$. Hence $q\ge q_{i+1}+(h-1)(q_i-q_{i-1})$. This proves the record classification. In (3) the coefficients $\beta_i$ strictly increase to $3/4$, so the step function has infinitely many changes. The step scales satisfy
$$
      b_i\sim 3\pi D_i^2/16,\qquad
   \frac{3/4-\beta_i}{b_i}\longrightarrow
       \begin{cases}3/\pi & (i\text{ even}),\\ 2/\pi &(i\text{ odd}).\end{cases}
$$
Indeed $q_iD_i$ tends to $1/s$ and $3/(2s)$ respectively by the norms $3p_i^2-q_i^2=2,3$.

## 4. A cut that fits inside the hole

We use only the lower width condition $D_i<W(b)$ with a fixed margin. Work in coordinates $x=I/M,\ y=J/k$ on the periodic lift, with $M=2m$, $z=k/M$, $\Delta=p-qz$. Reference physical sites are $(I/2,\alpha J)$ with $I+J$ of a fixed parity. The hole centers are now $(1/2,1/2)+\mathbb Z^2$. We have $z=z_0+O(g/m)$ and $\Delta=D_i+O_q(g/m)>0$ for large $m$. Put $A_*=\alpha n/L_*^2$.

Because of the strict lower width condition and (6), there is a chord $[-a,a]$ in the interior of $K_{A_*}$ with
$$
                           a_x-z a_y=\Delta/2.
$$
It has uniform positive clearance from the boundary, by scaling an extremal point towards zero and using the inradius. The cut will be this chord and its translates at hole centers. It may be inclined. Reflection in the horizontal axis gives the cut for the other diagonal family.

Start with the formulas of DiagonalChannels §2
$$
 N_0(x,y)=\sum_{l=0}^{q-1}
              \left\lfloor x-\tfrac12-\tfrac{\Delta}2
                                          -z(y-\tfrac12+l)\right\rfloor ,
 \qquad N_j(x,y)=N_0(x,y-j)-jp .
$$
We want $N_j$ on $1/2+j\le y<3/2+j$. Across $y=1/2+j$ the formulas on the two sides agree except where
$$
          |w|<\Delta/2,\qquad
           w=x-\tfrac12-h-z(y-\tfrac12-j),\quad h\in\mathbb Z.     \tag{7}
$$
In fact the difference (new minus old) is $\lfloor w-\Delta/2\rfloor-\lfloor w+\Delta/2\rfloor$. We work on the parity of $I+J$ opposite to that of $(M-k+pM-qk)/2$. Thus there are no integer floor arguments and the endpoints in (7) cannot occur, even on the reflected grids.

In $|y-1/2-j|<1/4$ where (7) holds choose the new formula for
$$
                     y-\tfrac12-j> (2a_y/\Delta)w
$$
and the old one for the opposite sign. The equality lies on the cut and is discarded. Elsewhere use the initial rule. These neighborhoods are disjoint for different $j$ and the change ends strictly inside them since $|a_y|<1/8$ for our range. Call the resulting function $N$. It has $N(x+1,y)=N(x,y)+q$, $N(x,y+1)=N(x,y)-p$. We also have
$$
                      N(-x,-y)+N(x,y)=2p-2q-pq .
$$
Indeed using $(1-x,2-y)$ in the fundamental slab pairs the terms $l,q-1-l$ of $N_0$ with arguments summing to $-p$. For adjacent slabs inversion exchanges old and new, and $(w,y-1/2-j)$ changes to its negative at the corresponding center. This proves the identity with the modified choice. Define $D=N-(p-q-pq/2)$ and $D_\pm=D(x,\pm y)$.

For adjacent reference labels avoiding a fixed $C/m$ neighborhood of the cuts, with $C$ sufficiently large, **one common slab formula** can be used at both points for each family separately. Indeed if only one point is in (7), the formulas agree at the other. If both are in that strip, opposite choices across the inclined line would make the joining segment meet the cut. Near the edges of the vertical neighborhood the initial choices already agree. Consequently along an up-right elementary diagonal, $D_+$ stays fixed and $D_-$ increases by zero or one. The change in each of its $q$ arguments is $2/M$ and the fractional shifts by $lz$ remain uniformly separated since $q$ is fixed. The down-right step exchanges the roles. On a rightward horizontal step neither function decreases.

Choose the physical sites
$$
       (I/2+u(D_++D_-),\ \alpha J+v(D_+-D_-)),                    \tag{8}
$$
using (4). The mirror and period rules put the extreme labels on their respective walls, and the shifts are $O_q(g)$, so all other sites fit for small $g_0$. The diagonal vectors are $(1/2,\pm\alpha)$ or $(1/2+u,\pm(\alpha-v))$ with length one. Horizontal steps have horizontal length at least one. Pairs with original distance at least $\sqrt3$ are safe by taking $g_0$ small. The solution in (4) is unique near zero by differentiation and the displayed expansion follows from $v=u/s+4u^2/(3s)+O(u^3)$.

Select the $n$ highest values of the reference potential $V_{A_*}$ on the rectangular mesh before deformation and use (8) on those labels. All cuts have positive clearance inside the hole, so the selection avoids them with room to spare. The score bound follows by [OuterResonance §4](OuterResonance.md) as in DiagonalChannels §2. Indeed the two mesh sizes differ from $1/L_*,\alpha/L_*$ by $O_q(g/m^2)$, so the main terms in the trapezoidal estimate differ by $O_q(mg)$, including the rescaling of the test. Convex sublevels have count error $O_q(m)$ and the $O_q(m)$ site corrections have levels within $O_q(1/m)$ of the threshold. The centered-cell argument gives quadratic discrepancy $O_q(n)$ in the score and the moves in (8) cost $O_q(nmg)$. This proves the construction.

**A tolerance for the lower width condition.** In a fixed small interval about $b_i$, even when $W(b)\le D_i$ the same construction gives
$$
              d(X,L_*)\le C_i\big(1+mg+
                                  m(D_i-W(b))_+^2\big).           \tag{9}
$$
Choose $a$ now by scaling an extremal point of the actual hole for the functional $x-zy$, allowing the scale factor to exceed one. Write $e_0=(D_i-W(b))_++1/m$. Its overshoot beyond one is $O_i(e_0)$ by (6) and the perturbations of $A_*,z$. Forcibly omit every site within $C/m$ of the two cuts in the original cell. Only $O_i(1+m e_0)$ among the former selection are lost. Indeed any part of a cut more than $C_i'/m$ inwards from the extremal segment endpoints along that radius lies in the hole below the selection band, by uniform positive radial derivative there and bounded gradient. The remaining pieces have total length $O_i(e_0)$ and a tube of width $O_i(1/m)$ meets $O_i(1+m e_0)$ mesh points by covering with mesh-sized disks. Each removed point has potential surplus at most $O_i(e_0)$. Restore the population using the highest available remaining labels, which are within a band of width $O_i(1/m)$ by the same count as before, since in total only $O_i(m)$ points were forbidden. This changes the raw potential estimate by $O_i(1+m e_0^2)$. The discrepancy estimate still applies because only $O_i(m)$ choices changed. This proves (9). In particular (4)–(5) with the stated orders persist when $|b-b_i|\le C'\sqrt g$, for fixed $C'$, by the strict upper margin at $b_i$ in the next section.

## 5. The converse from a preceding record

We need only $W(b)<D_{i-1}$ with a fixed margin. Take
$$
                      x_0=\tfrac12-z_0/2+D_{i-1}/2.
$$
Start at $(x_0,0)$, go for $q$ vertical periods along $(z_0,1)$ or $(z_0,-1)$ and then to the right by $D_i$. At the $q$ half levels crossed the horizontal offsets from the hole centers, modulo one, are
$$
                 D_{i-1}/2+jz_0,\qquad 0\le j<q .
$$
Each has distance at least $D_{i-1}/2$ from the integers by §3. Since the projection of a hole onto $x\mp z_0y$ has width $W(b)$, both segments have positive clearance. Other half levels have vertical distance at least $1/2$. The bridges are near a horizontal mirror and at positive distance from vertical ones. As in DiagonalChannels §1, a small open set of starts displaced from the mirror works for both signs, with bridges away from both kinds of mirrors and all diagonals away from corners. All clearance margins can be fixed uniformly. Replacing $z_0,D_i$ by $z,\Delta$ and the hole fraction $b$ by $1-\alpha n/\ell^2$ preserves the estimates by (6).

We may work on the exterior of a fixed convex hole slightly enlarged with both symmetries. For example take the largest required hole in the compact range, with a small disk added. The strict upper margin allows this, and the weight $f_{\alpha n/\ell^2}$ has a uniform positive lower bound throughout the needed buffered exterior. Suppose first $d=d(X,\ell)\le c_\eta m$ for the constant of [ExteriorCoordinates](ExteriorCoordinates.md). Take $g_0$ small enough for (1) there. Use the reflected labels and the exceptional disks in that result. No labeling of the original configuration is assumed.

Take all starts of the given parity in a still smaller open disk. For each sign use $qk$ diagonal steps followed by $(pM-qk)/2$ horizontal steps, then repeat once. As in DiagonalChannels §4 the net label shifts are $(2pM,\pm2qk)$ and the bridges coincide for the two signs modulo periods. There are $\gg m^2$ starts. A disk of radius $R\ge1$ rules out at most $C_i m R$ by counting parallel lines and offsets, so a fixed small enough $\eta$ leaves $\gg m^2$ pairs. Each edge occurs with multiplicity $O_i(m)$ among these paths, by subtracting the offsets of the steps. ExteriorCoordinates (3) gives a pair with total squared edge changes $O_i(d^2/m^2)$, including both repetitions.

On each diagonal with unit direction $e$ and actual step $a'$, use $e\cdot a'\ge1-|a'-e|^2/2$. On the common horizontal bridges the two projections add to the horizontal component, to which we apply the same estimate. The real period rules give, after dividing by two for the repetitions,
$$
          (p+s q)\ell'\ge 2qk+(pM-qk)/2-O_i(d^2/m^2)
                         =(p+s q)L_0-O_i(d^2/m^2).
$$
Here $\ell'-\ell=O(m^{-4})$ is absorbed since $d\ge1$. If $d>c_\eta m$ enlarge the constant in (5) and use $0\le L_0-m\le g_0$. This proves (5).

## 6. Distinct intervals for one population

Fix finitely many of the open steps in (3), and a nondegenerate compact subinterval inside each. For every sufficiently large $n$ and every integer $1\le r\le c\sqrt n$ there are $r$ distinct choices of $m$ **in each of these ranges**, with $g\asymp r/m$. The constants may depend on the chosen finite list. Indeed there are $\asymp\sqrt n$ consecutive integers $m$ in each range. Divide them into $r$ blocks and use a translated convergent grid of the rotation by $1/s$, of denominator comparable with the block length. The largest gap is at most a fixed multiple of its reciprocal. Choose $m/s$ just below an integer with distance bounded above and below by fixed positive multiples of that reciprocal, using $k=2\lceil m/s\rceil$. Take $c$ small enough throughout.

For any fixed $0<\kappa<\beta_i$ on a chosen step there is a constant $c'>0$ such that
$$
       F_n(1/L_*)-F_n(1/(L_0-\kappa g))
                                      \ge c' n^{5/4}\sqrt r .      \tag{10}
$$
Indeed at the second side (5) forces $d\gg m\sqrt g$. At the first side $d\ll1+mg$. Upon reducing $c$ the latter can be made a sufficiently small fraction of the former. The bulk part of the reference score cannot increase when decreasing the side, and the surface term changes by $O_i(ng)$ by (6) and the Lipschitz bounds there, since the area fraction changes by $O(g/m)$. This proves (10), including $r=1$. All intervals are strictly feasible by averaging over translates of a slightly dilated triangular lattice, since the area fraction stays below one. They are disjoint as $g_0$ is small and the integer $m$ differs. Each width is of order $r/n^{3/2}$. For the smaller width $O(r^2/n^2)$ on one subrange see [ClearChannels](ClearChannels.md), which uses a further improvement of the angular error there.

Thus infinitely many different rational ratios $p_i/q_i$ occur in the first-order comparison, and any fixed finite list can be tested at one and the same large population. The change of $\beta$ describes the limiting critical side when the reference area fraction varies. At fixed population (10) includes continuous loss. A jump count would require control in the much smaller layer left by (4) and (5).


[hole_width.py](../../scripts/weighted_flux/hole_width.py) checks all upper records through $q=10^6$ and verifies the inclined cuts on three grids with projected mismatch $\Delta$. Each test disk has radius $.47\Delta$, so the horizontal cut of length $\Delta$ would not fit. The uniform arguments are in §§2–5.
