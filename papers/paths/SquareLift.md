# The maximizing field of a full triangular array in a slightly larger square

We consider the side of a square in which the triangular labels fit without any compression. This is a step towards ruling out jumps on the **whole** feasible spacing interval for some populations. Here the control on a shrinking horizontal band will be much stronger than weak convergence of the displacement. It is used in [CentralWork](CentralWork.md) to test genuine jumps.

## 1. Coordinates and conclusion

Let $s=\sqrt3,\ \alpha=s/2,\ m=M/2,\ h_*=\alpha k$ for positive integers $M,k$. Work at separation one in the square of side $L$, centered at the origin. Put
$$
 \begin{gathered}
 A=k(L-m)/2,\qquad b=k(L-h_*)/2,\qquad B=s b,\qquad
                   c_0\le A\le C_0,\quad 0\le b\le C_0,\\
 n=\lceil(M+1)(k+1)/2\rceil,\qquad
 x=i/M-1/2,\quad y=j/k-1/2 .
 \end{gathered}                                                     \tag{1}
$$
Here $c_0>0,C_0<\infty$ are fixed and $k\to\infty$. The labels have $0\le i\le M,\ 0\le j\le k,\ i+j$ of one parity. By [FullCount](FullCount.md), after symmetry **every** packing has all these labels for some parity of size $n$, with coordinates
$$
       (mx,h_*y)+k^{-1}(U,V),\qquad |U|+|V|\le C .
                                                                    \tag{2}
$$
Indeed $\mathcal P(L)-n=O(1)$ and the indicated dimensions give the nearest integers. We write $Z=sV$, $P=U+Z$, $R=U-Z$. These letters refer to fields on the labels. A step going to the right has index difference $(2,0),(1,1)$ or $(1,-1)$. Its divided projected change is $\Delta U,\Delta P/2$ or $\Delta R/2$, respectively.

On the centered unit square $Q$ put
$$
 \Psi(z)=\int_Q|z-t|\,dt,\qquad
 c(x,y)=\Psi_x(x,y),\qquad g(x,y)=\Psi_y(x,y)/s,\qquad
                  h(y)=(1/2-y)/s .
$$
Define a field $(U_*,Z_*)$ on the open upper right quarter as follows.
$$
 (U_*,Z_*)=
 \begin{cases}
   (0,B+A), & x<h(y),\quad c(x,y)<g(x,y),\\
   (A,B),   & \text{otherwise}.
 \end{cases}                                                       \tag{3}
$$
Extend to the other quarters by ordinary vector reflection in the axes. Values on dividing curves are immaterial for integrals.

**Theorem 1.** For a maximizer of the distance sum under (1), the following conclusions hold uniformly.

1. In the linearized score one has
$$
       \sum (c U+gZ)
            = n\int_Q(c U_*+gZ_*)+O(k).                           \tag{4}
$$
In particular if $A,b$ converge, $(U,Z)$ converge in measure in normalized coordinates to (3) with the limiting constants, i.e. the fraction of labels with error greater than any fixed tolerance tends to zero.
2. On each compact subinterval $I$ of $0<x<1/2$ there is a $\delta>0$ such that for the portions of all rows $|y|\le\delta$ in $I$,
$$
        \sum_j\left(\max_I|U-A|+\operatorname{var}_I U\right)
                               \le C_I .                           \tag{5}
$$
On the left use $-A$. The sum includes rows whose height tends to zero on the unit scale. There is also uniform convergence on compact sets of either open half of this strip to $(A,\pm B)$, with the corresponding reflection on the left.

The rate in (4) is essential in the proof of (5). In particular one cannot just identify a limiting linear program, or assume that the wall trace is monotone at finite size. A displaced wall row can have an order-one error in the divided coordinates.

## 2. Total errors and wall inequalities

Throughout this note the sum of the negative parts of the three divided projected changes, taken over all steps, is bounded. In fact the separation condition gives a bound $|\Delta(U,V)|^2/(2k)$ for each. Extend the divided field by zero off the labels, interpolate affinely on the elementary triangles and telescope the signed changes in each direction. Boundary terms cost $O(k)$ by boundedness. The integral of the norm of the symmetric gradient is at most a constant times the sum of the absolute projections, by the three directions on each triangle. Since the gradient is bounded, the squared integral of its norm is bounded by a constant times this same sum. Here we use $\int|\nabla W|^2\le2\int|\operatorname{sym}\nabla W|^2$ by integration by parts for compactly supported fields. Thus, writing $E=\sum|\Delta(U,V)|^2$ on the original steps, we get $E\le C(k+E/k)$ and $E=O(k)$. This proves the assertion. We may use errors of bounded **total** for all three inequalities
$$
        U\ \nearrow\ \text{right},\quad
        P\ \nearrow\ \text{up-right},\quad
        R\ \nearrow\ \text{down-right}.                           \tag{6}
$$
On each row the total horizontal variation of $U$ is bounded by the endpoint values and twice its negative variation.

We need
$$
                      \sum (|U|-A)_+\le C k .                      \tag{7}
$$
On rows with a right wall label the upper bound follows by (6) from $U\le A$ there. On an intervening row, at any index $i$ use the two-step path from $(i+1,j-1)$ to $(i+1,j+1)$ through $(i,j)$. If the upper and lower values at $i+1$ are denoted by primes and unprimed letters, then
$$
           Z'-Z\ge 2U_{ij}-U'-U-\mathrm{err}.
$$
The positive parts of the left side over all such tests sum to $O(k)$. Indeed the signed sum telescopes to $O(k)$ and the path via $(i+2,j)$ gives the additional lower bound $U'+U-2U_{i+2,j}-\mathrm{err}$. Averaging the bounds controls the negative part by horizontal variation in the intervening row and errors. Omit missing paths next to the wall or on the first and last rows, at cost $O(k)$. This proves the upper half of (7), and reflection proves the other half.

### 2.1 Clipping the top trace

Write
$$
                  f_i=\max(-A,\min(A,U_{i,k}))
$$
on the top row. It has bounded variation. We claim that the following upper estimates hold for $x,y>0$, up to nonnegative errors summing to $O(k)$:
$$
 \begin{split}
       P&\le B+f^{\rm ext}_{i+d},\\
      -R&\le B-f_{i-d},\qquad d=k-j,
 \end{split}                                                       \tag{8}
$$
where $f^{\rm ext}_r=2A-f_{2M-r}$ for $r>M$, and $f^{\rm ext}_r=f_r$ otherwise. Here $i-d\ge0$ for large $k$. At a mirror with no label on the top row the extension never needs a value at the mirror itself. The other quarters have the reflected estimates with their own traces.

We prove the claim first on direct incoming rays towards the top in direction $(1,1)$. For each endpoint $r$ pay the sum of the projection errors on its entire diagonal, and the sum on the entire down-right ray starting at $r$ on the top. Write these costs as $e_r^+,e_r^-$, respectively, their total over $r$ being $O(1)$. The upper estimate $P\le B+U_{r,k}+e_r^+$ follows from (6). Each endpoint has $O(k)$ origins. The issue is the upper clipping to $A$.

Call the depths $t$ with $(M,k-t)$ present the right wall depths. For those $t$ take $q_t$ to be the sum of the negative horizontal changes on the row. Then $U\le A+q_t$ everywhere on that row, and $\sum q_t=O(1)$. For an origin at depth $d$ with endpoint $r$ and any earlier top label $r'=r-2t$ with $0<t\le d$ a right wall depth, the two rays meet at $(r-t,k-t)$. At that point $P+R=2U$, whence
$$
          P_{\rm origin}
              \le 2A+2q_t+B-U_{r',k}+e_r^++e_{r'}^- .              \tag{9}
$$

Here are the counting details that keep the error linear. Discard the first top label at a cost $O(k)$, and put
$$
           e_r=e_r^++e_r^-+e_{r-2}^-+|U_{r,k}-U_{r-2,k}|.
$$
The sum of these costs is bounded. For a level $z>0$ mark the remaining top labels with $U_{r,k}> A+e_r+z$. Each such mark and its immediate predecessor have $U_{i,k}\ge A+e_i^-$. If
$$
                   P_{\rm origin}>A+B+2e_r+z ,
$$
then $r$ is marked. For each earlier mark $u$ with $u\ge r-2d+2$ choose $r'=u$ or $u-2$ so $(r-r')/2$ is a right wall depth. By (9) this depth must have $2q_t>z$. At most two marks give the same depth. Consequently, with
$$
                  D_z=2+2\#\{t:2q_t>z\},
$$
the number of such origins summed over all $r$ is $O(k D_z)$. Indeed, in the ordered list of marks, after the first $D_z$ each possible $d$ is bounded by a constant plus the distance to the mark $D_z$ places earlier. The sum of these distances is at most $M D_z$ by telescoping. For the initial marks use the full range of depths. Integrate over the bounded range of possible positive excesses. The integral of $D_z$ is bounded, as $\sum q_t=O(1)$. Adding the $O(k)$ cost of the $e_r$ proves the claim for these rays. Reflection proves it for incoming rays going left.

If an up-right ray from the quarter crosses the right wall, continue up-left from the mirror label, which exists at the crossing. There $P\le2A-R$ by the wall constraint. Apply the leftward argument to the remaining ray from the mirror. One detail changes in the count. For a given top endpoint there can be $O(k)$ original starting sites, all using the same remaining ray. But this remaining depth equals the whole index distance to the right wall. Every earlier mark in the reflected order is thus in range of the test (9), except at most the first one. So there are only $O(D_z)$ possible endpoints above level $z$, and the cost is again $O(k)$ after integration. The errors on the segments before reflection sum with multiplicity $O(k)$. This proves (8). $\square$

## 3. The top coefficients in the linearized score

In the upper right quarter define
$$
        H(x,y)=\tfrac12(g-c)_+,\qquad F(x,y)=g-H(x,y).
$$
From (7)–(8) we have
$$
 \begin{split}
    cU+gZ
       &= (c-g)_+ U+F P+H(-R)\\
       &\le (c-g)_+ A+gB+F f^{\rm ext}_{i+d}-H f_{i-d}
                         +\mathrm{err}.                           \tag{10}
 \end{split}
$$
The errors have sum $O(k)$ and we may take them to be exactly the positive violations of each bound times its coefficient. Thus the corresponding weighted slacks are available if the final estimate is attained to $O(k)$.

Take $f(r)$ on $[-1/2,1/2]$ to be the piecewise constant interpolation of the top values at $r=i/M-1/2$. Extend this function to the right by $2A-f(1-r)$. The reflected estimate on the left uses $-f(-r)$ and its own extension. In units of $n$ the sum of the right sides in the upper half differs from the corresponding integrals with $f^{\rm ext}(x+h(y)), f(x-h(y))$ by $O(1/k)$. In fact the mesh diameter is $O(1/k)$ and $d/M=h(y)+O(1/k^2)$. The coefficients are Lipschitz. The integrated oscillation of a bounded variation function over intervals of radii $C/k$ is $O(1/k)$ by integrating its variation measure. This also handles a switch at a mirror, and boundary and axis cells cost $O(1/k)$ in total. One can use the same comparison on any fixed subrectangle. The lower half uses the bottom trace independently.

**Claim.** In this upper-half integral the unique maximizing clipped trace up to null sets is
$$
                         f(r)=A\operatorname{sgn}(r).
$$
The difference from the maximum is the integral of
$$
            \omega(r)\big(2A-f(r)+f(-r)\big),\qquad 0<r<1/2 ,
                                                                    \tag{11}
$$
where $\omega$ is continuous and strictly positive on that open interval, independent of $A,B$.

To see this define
$$
  D(x,y)=
   \begin{cases}
       F(x,y),&0\le x\le1/2,\\
       H(-x,y),&-1/2\le x<0,\\
       0,&|x|>1/2.
   \end{cases}
$$
Changing variables in (10) and adding the left contribution gives
$$
       \omega(r)=\int_0^{1/2}
        \big[D(r-h,y)-D(-r-h,y)-D(1-r-h,y)\big]\,dy .             \tag{12}
$$
This is continuous by dominated convergence. For the signs we give explicit bounds.

The formula
$$
  c(x,y)=\int_{y-1/2}^{y+1/2}
       \frac{2x\,dt}{\sqrt{(x+1/2)^2+t^2}+\sqrt{(x-1/2)^2+t^2}}
$$
shows, for $0\le x,y\le1/2$, that
$$
            1.29 x\le c(x,y)\le1.77x,\qquad
                   .74y\le g(x,y)\le1.023 y .                     \tag{13}
$$
The ratio for $c$ is decreasing in both arguments by convexity of the denominator in $x$, and centering of an even decreasing integrand in $t$. Its extremal values are $\sqrt2+\log(1+\sqrt2)-1$ and $2\log(1+\sqrt2)$. In particular $g$ decreases with $x$, and $c$ increases with $x$ by strict convexity of $\Psi$. We have $H=0$ whenever $x\ge .8y$.

The first two terms of (12) have nonnegative sum. For $r<h$ this follows by monotonicity of $H$, and for $r\ge h$ use $F(r-h,y)\ge g(r-h,y)/2$ and $H(r+h,y)\le g(r+h,y)/2$ when present. The third term is present only for $r+h\ge1/2$, so $r\ge1/2-h\ge y$. If also $r-h\ge .8y$, then $F(r-h,y)=g(r-h,y)$, $D(-r-h,y)$ vanishes almost everywhere in this case, and monotonicity of $g$ again gives a nonnegative integrand. Therefore any negative contribution requires
$$
    y<.25,\qquad .21<r<.345 .
$$
Indeed $1/2-2h\ge .8y$ for $y\ge .25$, and otherwise use $1/2-h\le r<h+.8y$. Its integral in absolute value is at most $1.023(.25)^2/2$.

For $.21\le r\le .345$ and $.30\le y\le1/2$, the last term of (12) vanishes and $0<r-h<r+h\le1/2$ apart from the endpoint $h=0$. By (13) and the monotonicity of $g$, the difference between the first two terms is at least
$$
       \tfrac12\Big[\min\{.74y,1.29(r-h)\}+\min\{.74y,1.29(r+h)\}\Big]
                > .17 .
$$
This contributes at least $.034$, more than the possible negative part. For any other $0<r<1/2$ take $y$ sufficiently close to $1/2$ that $h<\min(r,1/2-r)$ to get strict positivity by the same minimum formula. This proves the claim.

## 4. Attainment and the strong estimates

For the maximizing trace, the upper right integrand in (10) is precisely $cU_*+gZ_*$. In fact $P_*=A+B$ throughout the quarter, and for $H>0$ the sign of $x-h$ determines the bound on $-R_*$. When $c>g$ we have $U_*=A$.

The field (3) itself gives a packing to the required accuracy. We give details since attaining the integral with error $o(k^2)$ alone would be insufficient. Keep $y$ unchanged and use
$$
                h_k(y)=(1/2-y)k/M
$$
in the first test of (3). The continuous field is defined away from the dividing curves, and take values on the axes or curves by averaging nearby generic evaluations with a common infinitesimal translation of the arguments. At the top and bottom use the inside values or continue the rule with the first case empty beyond the side. Here is a direct justification of (6) with zero error for these values.

In the open upper right quarter the first case is $0<x<w(y)$, where $w$ is the minimum of $h_k$ and the positive solution of $c=g$ in $x$. The solution is increasing in $y$. Indeed $c$ decreases in $y$, $g$ increases there, and (13) puts the solution strictly inside for $y>0$. Thus $w(y')\ge w(y)-(y'-y)k/M$ for $y'\ge y$. Extend by zero past $1/2$. Horizontal monotonicity follows at once. For the up-right inequality, $P_*$ is constant in the upper right and lower left. In the upper left it is $B-A$ outside the wedge and $B+A$ inside. A ray moving up-right cannot leave this wedge to the left while in that quarter, by the slope bound. In the lower right the values are $A-B$ outside and $-A-B$ inside, and a ray cannot enter the wedge from the right. Across axes the changes are nonnegative because $A,B\ge0$. Reflection gives the down-right test. Thus a common small generic translation followed by averaging and taking the limit preserves all these linear inequalities. The varied $x$ used for this prescription may extend a little beyond the sides with the outer value retained. The limiting normal components meet the wall bounds, including at the top and bottom since $w$ shrinks to zero there. At a site exactly at the tip of a top or bottom wedge choose the translation with horizontal magnitude larger than twice its vertical magnitude, so that the limiting value there is the outer one. At all other sites separated from these tips this restriction is immaterial. One can fix such a generic direction separately at each finite size and use opposite translations along it.

Each actual nearest-neighbor length is therefore at least one after the displacement of (2), by projecting onto its original direction. Other distances and wall bounds off wall labels have fixed slack. This discrete field gives (4) to $O(k)$ by Riemann sums. The threshold curve is monotone and the line test changes by $O(1/k^2)$, so their boundary cells and those of the axes and square cost only $O(k)$ sites.

To pass to the actual distance sum, take the first variation at the centered rectangular labels before displacing them, computing in the square of side $L$. The force at a label divided by $n$ is $(c,sg)+O(1/k)$ uniformly. For example away from the nearest cells the derivative bound for the unit vector kernel is inverse distance in normalized units, whose mesh average is bounded uniformly by annular summation. Boundary cells cost $O(1/k)$ and replacing $(mx/L,h_*y/L)$ by $(x,y)$ costs $O(1/k^2)$ on the same estimate. The self term is omitted. The second-order remainder in the distance sum is bounded by $C k^{-2}\sum_{a\ne a'}|a-a'|^{-1}=O(k)$ for physical labels $a,a'$. The linear term is $n/k$ times $\sum(cU+gZ)$ up to $O(n)$ error. Hence a true optimizer attains (4), by the upper bound and this trial field.

All weighted slacks in (10) now sum to $O(k)$, and both trace deficits (11) are $O(1/k)$. By strict positivity the traces converge in integral norm to the stated sign profiles, using boundedness near their endpoints and zero. Their evaluations along (8) consequently converge in mean on the mesh to the ideal inputs. In the upper right $F>0$ away from the horizontal axis, so $P$ tends in measure to $A+B$. Where $c>g$, $U$ tends to $A$. Where $c<g$, the bound on $-R$ is attained in measure. These statements follow by first restricting the weights to be bounded below and then taking the bound to zero. The equality curve has area zero. This proves convergence in measure in all quarters.

For (5) enlarge $I$ slightly on each side within $0<x<1/2$, and take $\delta$ so $c-g$ on the enlarged upper strip is bounded below by a positive constant, with the reflected statement below it. By (7) and the weighted slack on $U$, the sum of $|U-A|$ on this enlarged strip is $O_I(k)$. Axis labels omitted in the comparison have the same cost by boundedness. For each row choose one site in each side buffer with error no more than the respective buffer mean. The sum over rows of these two absolute errors is $O_I(1)$. Negative horizontal changes have bounded total. This bounds both variation and maximum error in between, proving (5).

Finally on an open set where the limiting field is constant, convergence is locally uniform. At a site with a fixed deviation choose a direction with a positive projection of the deviation. Propagate it for a small fixed fraction of $k$ steps by (6), using the **per-step** lower error $O(1/k)$. From each site of the latter half of this segment one of the two directions turned by $60^\circ$ carries at least half the surviving projection. On at least a fixed fraction of the sites this direction is the same. A further small fraction of $k$ steps on the disjoint parallel lines then contradicts convergence in measure. This proves the last assertion of the theorem. $\square$
