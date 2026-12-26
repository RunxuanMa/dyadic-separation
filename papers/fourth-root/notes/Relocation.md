# A one-site relocation bound at any positive deletion depth

Let $X$ maximize the total pairwise distance on the right trace at spacing $s>0$ in the unit square. Suppose $X$ admits a nonzero balanced stress, as it must at any positive deletion depth. Put

$$
A=\frac{1+\sqrt2-\sqrt5}{2},\qquad
B=\frac{\sqrt5-1}{2},\qquad
C=\frac{2}{\sqrt5}+\frac{1}{\sqrt2},\qquad
c_0=\frac{AB}{C}.
$$

Then

$$
\boxed{\displaystyle s\ge\frac{c_0}{2\sqrt{n-1}+c_0}.}
$$

In particular every positive-depth global transition has spacing $\Omega(n^{-1/2})$, without any restriction on the stressed directions.

## Midpoint estimate

For any probability distribution on the unit square let $V(p)$ be the mean distance from $p$ to a point sampled from that distribution. Write $M$ for the largest of the four corner values of $V$. We claim that $V(1/2,0)\le M-c_0$.

Fix a source point $(u,y)$ and write $f_y(t)=\sqrt{t^2+y^2}$. The mean distance to the two bottom corners exceeds the distance to the bottom midpoint by

$$
D=\frac{f_y(u)+f_y(1-u)}2-f_y(u-1/2).
$$

This is minimized at $u=0$ or $1$. Indeed for $r=|u-1/2|\le 1/2$ and $y>0$, its derivative in $r$ is

$$
\frac12\left(\frac{1/2+r}{f_y(1/2+r)}-\frac{1/2-r}{f_y(1/2-r)}\right)-\frac{r}{f_y(r)}
\le \frac{r}{f_y(1/2+r)}-\frac{r}{f_y(r)}\le0.
$$

Continuity gives the case $y=0$. At the minimizing endpoint, for $y>0$ the ratio is

$$
\frac{D}{y}
=\frac12-\frac{3/2}{\sqrt{1+y^{-2}}+\sqrt{4+y^{-2}}}
\ge A,
$$

since the expression is decreasing and its value at $y=1$ is $A$. Thus $D\ge Ay$.

The mean distance to the two top corners is at least $\sqrt{1/4+(1-y)^2}$ by convexity in $u$, hence at least $\sqrt5/2-(2/\sqrt5)y$ by the tangent at $y=0$. The bottom-corner mean is at most $1/2+y/\sqrt2$ by the chord in $y$ and maximization at an endpoint in $u$. Therefore the top-corner mean minus the bottom-corner mean is at least $B-Cy$.

Take a mixture of the two corner means with top weight $\lambda=A/C\in(0,1)$. Its excess above the midpoint distance is at least $Ay+\lambda(B-Cy)=c_0$. Integrating proves the claim.

## From a spanning path to relocation

Reflection gives the same bound at the top midpoint. Convexity in the vertical coordinate and interpolation along each horizontal side yield

$$
V(x,y)\le M-2\min\{x,1-x\}c_0.
$$

The positive stress contains a path between opposite walls, by directing each nonzero coordinate force along its increasing coordinate. After a symmetry take a left-to-right path. Its steps have length $s$, so one of its sites $p$ satisfies $|p_x-1/2|\le s/2$. Use the empirical distribution of the other $n-1$ sites to define $V$. For $s<1$ we have $V(p)\le M-(1-s)c_0$. For $s\ge1$ the asserted spacing bound is automatic.

If $2s\sqrt{n-1}<(1-s)c_0$, choose $r$ strictly between these quantities. Since $r<1$, the quarter-disk of radius $r$ at a maximizing corner has area $\pi r^2/4>(n-1)\pi s^2$. Some point $q$ of this quarter-disk is strictly farther than $s$ from each of the other sites. The function $V$ is 1-Lipschitz, hence $V(q)\ge M-r>V(p)$. Replacing $p$ by $q$ strictly improves the score.

This replacement remains in the right trace. Take any sequence of configurations with minimum separation strictly above $s$ converging to $X$, and replace the same label by $q$. Its strict clearance from the remaining limiting sites ensures that every sufficiently late replacement still has minimum separation above $s$. This contradicts maximality on the right trace, proving the bound.
