# A jump-free interval with a growing capacity deficit

This note extends [CentralWork](CentralWork.md) quantitatively. It uses the complete matching of [FullCount](FullCount.md). For the orbit $3k^2-M^2=2$, combine the result with [DiagonalWork](DiagonalWork.md) to reach **all the way** to the packing endpoint.

## 1. Statement

Use the notation of [SquareLift](SquareLift.md), with $m=M/2,\ h_*=\sqrt3 k/2$ and $n=\lceil(M+1)(k+1)/2\rceil$. Suppose $k|m-h_*|\le C$ for a fixed constant $C$. Take a square of side $L$ at unit separation.

**Theorem 1.** For any fixed $c_0,C_0>0$, for all sufficiently large $k$, at every side satisfying
$$
          L\ge h_*,\qquad
             c_0\le k(L-m)\le C_0 k^{1/25},                       \tag{1}
$$
each distance-sum maximizer admits a velocity strictly opening all contacts within the walls. In particular the corresponding spacings $1/L$ are free of genuine jumps.

**Corollary 2.** For the population
$$
  M+\sqrt3 k=(1+\sqrt3)(2+\sqrt3)^j,\qquad n=(M+1)(k+1)/2
$$
and every fixed $C_1>0$, for all sufficiently large $j$ we have
$$
             F_n\text{ continuous on }
                       [T_n-C_1 n^{-37/25},\,T_n].                \tag{2}
$$
That is, at any sequence of jumps on this orbit,
$$
           n^{37/25}(T_n-t)\to\infty,\qquad
        \frac{\mathcal P(1/t)-n}{n^{1/50}}\to\infty .             \tag{3}
$$
Indeed $T_n=1/\ell$ in the notation of DiagonalWork, $h_*-\ell=O(1/k)$, $k(h_*-m)\to 1/(2\sqrt3)$ and $n\asymp k^2$. The whole segment $\ell<L\le h_*$ is covered by Corollary 2 there. For $T_n-t\le C_1 n^{-37/25}$ we have $L-\ell=O_{C_1}(k^{-1+1/25})$, covered by the two results together. The capacity assertion follows by $\mathcal P'(\ell)\asymp k$, $\mathcal P(\ell)-n=O(1)$. Left continuity up to and including the endpoint follows by compactness.

The exponent here is chosen for convenience. The interval is still only an endpoint interval. In particular the proof below cannot be continued to an arbitrary macroscopic $t\sqrt n$ just by taking $C_1$ large.

## 2. Two quantitative consequences of the linearized score

It suffices by CentralWork to take a sequence with
$$
        a=(L-m)/2,\qquad D=k a\to\infty,\qquad
        b=(L-h_*)/(2a)\to1,\qquad B=s b,\quad s=\sqrt3 .
$$
Write $R=k^{1/250}$. Thus $D=O(R^{10})$. All fields here are divided by $a$, so the horizontal allowance is one. We use $R$ only as a growth parameter and write $U-sV$ in full for the projection. Since $1+(\mathcal P(L)-n)_+=O(D)$, FullCount gives on every packing, after symmetry,
$$
          X_{ij}=(m x,h_* y)+aW_{ij},\quad
          W=(U,V),\quad |W|\le C,\qquad
          x=i/M-1/2,\quad y=j/k-1/2.
$$
Use the force components $c=\Psi_x,\ g=\Psi_y/s$ of SquareLift, the latter a function on the centered square. Write $W_*=(U_*,Z_*/s)$ for (3) there with $A=1$.

We establish the following estimates for maximizers, with absolute constants allowed to depend on the bounds in (1):
$$
 \begin{split}
       k^{-2}\sum |W-W_*| &\le C(D/k)^{1/2}\le C R^{-120},\\
     \sum_{x,y>0}(c-g)_+(1-U)_+
                         +\sum_{\rm all}(|U|-1)_+ &\le C kD .
 \end{split}                                                       \tag{4}
$$
The second estimate holds with both signs reflected as in SquareLift. Any bounded definition of $W_*$ on the dividing curves works.

Here are the details of the rates. The negative projected change per original step is at most $a|\Delta W|^2/2$. In the zero-extension gradient estimate of SquareLift §2 the resulting total squared change satisfies $E\le C(k+a E)$, hence $E=O(k)$. All three negative changes have sum $O(D)$. Consequently (7) there has right side $CkD$, by the same two zigzags. The clipped trace in (8) there has variation $O(D)$. In (9) there the errors $e_r^\pm,q_t$ have total $O(D)$, so the integral of the mark count bound $D_z$ is $O(D)$ and the cost of clipping is $O(kD)$, also on folded rays. The Riemann comparison costs $O(D/k)$ after dividing by $n$, by the trace variation. Thus (10) there holds with summed errors $O(kD)$.

For the score lower bound the same trial field with the adjusted discrete slope works, now multiplied by $a$. The force approximation still costs $O(1/k)$ per divided force. In physical units the quadratic Taylor remainder is $O(k^3 a^2)$ and the linear score multiplier is $na$. After division this costs $O(k a)=O(D)$ in the sum of the linear scores. The force error costs $O(k)$. Thus the weighted slacks in (10) of SquareLift sum to $O(kD)$, proving the second line of (4), and the integral (11) there is $O(D/k)$.

For the trace rate observe that the coefficient in (12) there satisfies
$$
                \omega(r)\ge c_1\min(r,1/2-r)
                                  \qquad(0<r<1/2).                \tag{5}
$$
Use the strict positivity on compact subsets proved there. At small $r$ the integrand is everywhere nonnegative. Restrict $y$ to $[.43,.45]$, where for all sufficiently small $r$ the difference is $H(h-r,y)-H(h+r,y)$ and both $H$ use the strictly positive branch. This follows from (13) there. The derivative in $x$ of $H$ is bounded above there by a negative constant by strict positivity of $\Psi_{xx}$ and $\Psi_{xy}\le0$. Near $1/2$ again the integrand is nonnegative, and on $0<h<(1/2-r)/2$ it has a fixed positive lower bound from the same estimates in SquareLift. This proves (5).

Omitting intervals of length $\zeta=(D/k)^{1/2}$ at both ends now gives integral trace error $O(\zeta)$, and the same mean error on the mesh for its evaluations by the variation bound. Omit $|y|\le\zeta$ and $|c-g|\le\zeta$ in the upper right quarter. These regions contain $O(k^2\zeta+k)$ labels since $\partial_x(c-g)$ has a uniform positive lower bound. For example in the integral defining $\Psi_{xx}$, restrict to points at vertical distance at least $1/4$, using the bounded diameter. The change of $g$ in $x$ is nonpositive. On the remainder, $F$ in SquareLift (10) and the relevant one of $(c-g)_+,H$ are at least a constant times $\zeta$. Dividing their weighted slacks by this lower bound gives mean error $O(D/(k\zeta))$. The same bounds apply in the remaining quarters and prove the first line of (4).

We will use the two lengths
$$
                    \eta=R^{-11},\qquad r=R^{-55}.                 \tag{6}
$$
For any site at distance at least $r$ from all walls and dividing curves (including the axes), we have
$$
                            |W-W_*|\le C R^{-10}.                 \tag{7}
$$
Use the projection argument at the end of SquareLift on a disk of radius $r/2$. The one-step cost is $O(a)$, so the loss on each of the two successive segments of small length comparable to $kr$ is $O(D r)$. If the error is larger than a suitable constant times this quantity, order $(kr)^2$ sites have error at least a fixed multiple of that error. Apply (4) to get $O(D r+R^{-120}/r^2)=O(R^{-10})$. At the top and bottom within $r$ of the wall, with $\eta\le |x|\le1/2-\eta$, the same bound holds. Use both diagonal projections from distance $4r$ below the top, first to the wall row where $V\le b$, then back to the row in question exactly as in CentralWork §1. On these neighborhoods the interior field is constant since the wedge has width $O(r)$ there. The cost of all these steps is $O(Dr)$. Reflect at the bottom.

## 3. A quantitative angle bound for the dividing curve

Let $x=\psi(y)$ be the solution of $c=g$ in the upper right quarter. The actual wedge boundary is $w(y)=\min(\psi(y),(1/2-y)/s)$. The two entries cross at a unique $y_0\in(0,.30)$ by monotonicity and (13) of SquareLift. We claim
$$
                  \psi'(y)-1/s\ge c_2 y^2
                              \quad(0<y\le .30) .                 \tag{8}
$$
All differentiations are a fixed distance from the sides of $Q$, since $.4y<\psi(y)<.8y$. The claim also gives an elementary alternative to the analytic tangency argument of CentralWork.

Write $u_\pm=1/2\pm x,\ v_\pm=1/2\pm y$. We give two inequalities for the Hessian on $.4y\le x\le .8y,\ 0<y\le .30$. First, rationalizing the four corner distances in the formula for $\Psi_{xy}$ gives
$$
          -\Psi_{xy}\ \ge\ \frac{xy}{(1/2+x^2+y^2)^{3/2}}
                              \ \ge\ 1.9 xy .                     \tag{9}
$$
Indeed put $l_{ij}=(u_i^2+v_j^2)^{1/2}$, $H_j=l_{+j}+l_{-j}$ and $V_i=l_{i+}+l_{i-}$. Then $-\Psi_{xy}=2x(H_+-H_-)/(H_+H_-)$ and $H_+-H_-=2y(1/V_++1/V_-)$. The mean of the four $l_{ij}$ is at most $(1/2+x^2+y^2)^{1/2}$. Apply the arithmetic and geometric mean and the reciprocal-sum bounds.

Second, put $T=\Psi_{xx}-\Psi_{yy}$. We show
$$
                          T(x,y)\le 9.21 y^4 .                    \tag{10}
$$
By integrating on the sides,
$$
  T=\sum_{i,j=\pm} p(u_i,v_j),\qquad
  p(u,v)=u\,\operatorname{arsinh}(v/u)-v\,\operatorname{arsinh}(u/v).
$$
In particular
$$
 p_{uu}=(u-v)u^{-2}q(v/u),\quad
 p_{vv}=(u-v)v^{-2}q(u/v),\qquad
              q(t)=\frac{t(1+t)}{(1+t^2)^{3/2}} .
$$
Here $q(1/t)=q(t)$, $q$ increases up to $1$ with maximum $1/\sqrt2$, and its logarithmic derivative $tq'(t)/q(t)$ is at most $3/2$ on $0<t\le1$.

For $0<x\le y\le.30$ let $K_{ij}=u_i^{-2}q(v_j/u_i)$, $Q_{ij}=q(v_j/u_i)$ and $E=u_-^{-2}-u_+^{-2}$. Then
$$
 \begin{split}
       T_{xx}&=(y-x)(K_{--}-K_{++})-(y+x)(K_{-+}-K_{+-})\\
              &\le E\big((y-x)Q_{++}-(y+x)Q_{-+}\big)\le0.
 \end{split}
$$
For the first inequality use $Q_{--}\le Q_{++}$ and $Q_{+-}\le Q_{-+}$ from $v_-v_+\le u_-u_+$. For the second,
$$
       \frac{Q_{++}}{Q_{-+}}\le (u_+/u_-)^{3/2}
                               \le (y+x)/(y-x)
$$
for $x<y$. The first bound uses $q$ at $u_+/v_+,u_-/v_+$. For the other bound take logarithms and use $\operatorname{artanh}(x/y)\ge(1/(2y))\operatorname{artanh}(2x)$ by convexity, with $1/(2y)\ge3/2$. The case $x=y$ is immediate. By symmetry about $x=0$, $T(x,y)\le T(0,y)$. At $x=0$ the $p_{vv}$ formula gives, for $0\le t\le y$,
$$
  T_{yy}(0,t)\le\sqrt2\,t\big((1/2-t)^{-2}-(1/2+t)^{-2}\big)
                     = \frac{2\sqrt2\,t^2}{(1/4-t^2)^2}.
$$
Indeed $q((1/2-t)/(1/2))\le q((1/2)/(1/2+t))$. Integrate twice from zero, using $T(0,0)=T_y(0,0)=0$ and $1/4-t^2\ge .16$, to obtain (10).

Finally
$$
       (\partial_x+s\partial_y)(c-g)=T+(2/s)\Psi_{xy}
             \le (9.21(.30)^2-2\cdot1.9\cdot .4/s)y^2
             \le -.04 y^2 .
$$
Implicit differentiation, using bounded positive $\partial_x(c-g)$, proves (8).

## 4. Estimating work outside the central band

Suppose along a subsequence there is a nonnegative self-stress at a maximizer. Use the force normalization of CentralWork, with $\sum l=L$. All direction errors are $O(a)$, the forces on opposite walls are equal, $B_x+B_y=1,\ B_x\ge1/4-o(1)$ and the contact work is now
$$
                   \frac a2\sum l|\Delta W|^2=2B_x+2b B_y.          \tag{11}
$$
A mass fraction $\omega$ of the load contributes at most $O(D\omega)$, so here qualitative convergence away from a singularity would not suffice.

We use a strip estimate for the two graphs $x=\psi(y)$ on $[0,.30]$ and $x=(1/2-y)/s$. Extend each smoothly with bounded first and second derivatives, and put $f=x-\psi(y)$ or $f=x-(1/2-y)/s$. For every fixed $C$,
$$
        \frac1L\sum_{|f|\le C r} l\, |d\cdot\nabla f|^2
                              \le C' r,                            \tag{12}
$$
where $d$ is the actual contact direction and the test of the strip and gradient may be at the normalized reference midpoint. In fact in the normalized actual square test equilibrium with $T(f)\nabla f$, with $T$ increasing, derivative one on $[-(C+1)r,(C+1)r]$, constant outside a slightly larger interval and $|T|\le C''r$. The wall terms cost $O(r)$. Integration along each edge gives a nonnegative term from $T'$ and the Hessian term costs $O(r)$ in total by normalization. For the indicated edges the full segment is in the interval of unit derivative since $1/k=o(r)$. The gradient difference to its midpoint value is $O(1/k)$. This proves (12), including for the reflected curves in the other quarters.

By the cut bounds of CentralWork drop all contacts with midpoint $|x|<2\eta$ or $|x|>1/2-2\eta$, and all diagonals with $|y|<2\eta$ or $\big||y|-y_0\big|<2\eta$. The work dropped is $O(D\eta)=o(1)$. We retain horizontal contacts in the band $|y|\le 10r$ for §5, using row coordinates. We verify that all other work is $o(1)$.

* At distance greater than $2r$ from the wedge boundary, (7) and its top and bottom extension apply at both endpoints, with the same constant field. This costs $O(D R^{-20})$.
* Within distance $2r$ of the curved portion use (12), with $C$ large enough by bounded slope. Horizontal directions are uniformly transverse. On the remaining diagonals $|d\cdot\nabla f|\ge c_3\eta^2$ by (8), since $a=o(\eta^2)$, and the down-right direction already has a fixed lower bound. Hence this work is $O(D r/\eta^4)=O(R^{-1})$.
* Near the straight portion use (12) in the same way on the horizontal and transverse diagonal directions. For the tangent diagonal direction consider the upper right quarter. Here $P=U+sV$ is $1+B$ in both ideal regions. For a site within distance $3r$ of the straight portion away from the omitted strips, move in both directions on the up-right diagonal a fixed multiple of $kr$ steps, large enough to reach distance $>r$ from the boundary. The straight portion is separated from its ends by the omitted strips, since $r=o(\eta)$. Applying (7) at the two endpoints and using the projected comparisons gives $P=1+B+O(R^{-10}+D r)$ at the original site. On a tangent contact this gives $\Delta W=O(R^{-10}+D r+a)$ since $d\cdot\Delta W=O(a)$ and the two projections are independent. The work is again $o(1)$. Reflection handles the other quarters.

These arguments use the actual wedge boundary, so away from the central band there is no need to exclude contacts on the continuations of the two defining graphs outside their active parts.

## 5. Combining the central band estimates with a growing error budget

In this section the inner intervals are $2\eta\le |x|\le 1/2-2\eta$ and the outer ones $3\eta/2\le |x|\le1/2-3\eta/2$. Take the first and last rows of $|y|\le 10r$ as the cuts. On the outer intervals there the actual field is $(\operatorname{sgn}x,\pm b)+O(R^{-10})$ by (7), since $|x|\gg r$.

For all band rows in one outer interval put $s_j=\sup|U-\operatorname{sgn}x|$ there. By (4) and the horizontal argument for (5) in SquareLift,
$$
                 \sum_j(s_j+\operatorname{var}_j U)
                       \le C D/\eta^2=O(R^{32}).                  \tag{13}
$$
Indeed use the enlarged interval $\eta\le |x|\le 1/2-\eta$. On the right $c-g\ge c_4\eta$ in the upper part by (13) of SquareLift, and likewise by reflection on all other parts. Sum the endpoint errors obtained by taking a mean on each buffer of length $\eta/2$, and add the total negative horizontal variation $O(D)$. A possible single row at $y=0$ costs only $O(1+D)$.

Decompose the vertical forces as in CentralWork §2. Now
$$
           \int N\,d\mathfrak p\le C D,\qquad
           \tfrac12\int H\,d\mathfrak p
               =\frac a2\sum_{\rm retained\ horiz}l|\Delta W|^2+o(1).
$$
Here $H$ counts increases of $V$ on the inner intervals through the band, and $N$ counts horizontal moves anywhere on the path. The second formula uses $|\Delta U|\le C a$ on horizontal contacts and $Da^2=o(1)$. Each upward diagonal of sign $\varepsilon$ gives
$$
                 s\Delta V\ge-\varepsilon\Delta U-O(a)
$$
with equality up to $O(a)$ on contacts. The sum of the error terms through the band is $O(Dr)$, and the sum of absolute diagonal changes of $V$ on a path portion in an outer interval is $O(R^{32})$ by (13). Thus $H$ on such a portion is $O(R^{32})$ by telescoping. As in the proof of (6) of CentralWork there are at most $1+C N/(k\eta)$ relevant portions since $r=o(\eta)$. Paths with $N>R^{44}$ contribute in total at most
$$
              C R^{32}\big(D/R^{44}+D/(k\eta)\big)=o(1).
$$

Each remaining path contributing to $H$ stays in one outer interval, since $R^{44}/k=o(r)$. Mark one counted horizontal move and write $x_0$ for its midpoint abscissa. Define
$$
                E(x_0)=\sum_j\operatorname{osc}_{|x-x_0|\le C_5 r}
                                                      U(\cdot,j)
$$
on the band rows, within the corresponding outer interval. Take $C_5$ sufficiently large to include the band path and the comparison path below. A choice of one row value $u_j$ in each of these windows gives
$$
                \frac1s\sum_j |u_{j+1}-u_j|
                       \le 2 b + C(R^{-10}+Dr+E(x_0)).
$$
Indeed start on the lower cut near $x_0$ and choose the sign of each upward lattice step to make $-\varepsilon(u_{j+1}-u_j)$ positive or zero. The endpoint values and diagonal inequalities give the bound, and all steps are inside the assigned windows. On the actual path the same estimate with the signs reversed bounds the total possible diagonal decrease. As horizontal changes in the flow are positive, this yields
$$
                   H\le 4 b+C(R^{-10}+Dr+E(x_0)).
$$
The mass marked in each abscissa bin of width $1/k$ is $O(a)$ by the vertical cut estimate on horizontal contacts and their vertical component bound. Thus by charging each elementary horizontal change in (13) to $O(kr)$ bins,
$$
                     \int E(x_0)\,d\mathfrak p
                                   \le C Dr R^{32}=o(1)
$$
over paths marked as above. This averaging is needed since the number of exceptional rows can grow.

Combining all bounds, the work in (11) is at most $2 b B_y+o(1)$. This contradicts $B_x\ge1/4-o(1)$, proving the theorem by the same linear alternative as in CentralWork. $\square$

### Unaccounted spacings

For comparison the [midpoint theorem](../square/MidpointTransition.md) gives a different exclusion at the other end of the feasible interval. If $t_j$ are any genuine jumps for the populations of Corollary 2, one must have both
$$
   \alpha n t_j^2>a_*-C n^{-1/2}\log n,\qquad
                     n^{37/25}(T_n-t_j)\longrightarrow\infty .
$$
This leaves a substantial range, including spacings with $t_j\sqrt n$ approaching any fixed number strictly between $\sqrt{a_*/\alpha}$ and $1/\sqrt{\alpha}$. Excluding more and more terms of an asymptotic expansion at the packing endpoint alone would not resolve that range.
