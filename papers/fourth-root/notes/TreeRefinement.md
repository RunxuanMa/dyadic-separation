# Additional estimate for the wall-to-wall tree

This note supplements the geometric tree argument in §7 of the report. It uses the same assumptions and is a paper calculation, without Lean verification. It does not settle the unrestricted exponent question.

## Claim

With the definitions and preliminary geometric lemmas of §7, one obtains the refinement

$$
n-1-2L\ge 2-\sqrt2,\qquad
s\ge \frac{2}{n-3+\sqrt2}.
$$

Work in contact units and retain the notation $L=1/s$, $v=|V(S)|$, $m=n-v\ge1$ and $k=|E(R)|$. The tree $S$ is a minimum-edge tree of fixed vertices meeting the four geometric walls, with minimum overlap $k$ of its two opposite-wall paths. Their common segment is $R$ when $k>0$. Write $\delta=\sqrt2-1$ and $\alpha=1-2\delta=3-2\sqrt2$. Set $D=n-1-2L$.

The original projection bound gives $D\ge m-\delta k$. Each internal vertex of $R$ selects an external neighbor as in §7, and no external neighbor is selected more than twice. If a nonfixed site is selected twice, the projection saving $\sqrt2$ of §7 yields $D\ge m-\delta(2m+1)+\sqrt2=\alpha m+1$. Hence we can assume that no nonfixed site is selected twice. This gives $k\le2m$.

If $k\le2m-1$ then $D\ge\alpha m+\delta\ge2-\sqrt2$. If $k=2m$ and $m\ge4$ then $D\ge 4\alpha>2-\sqrt2$. It remains to treat $k=2m$ with $m=1,2,3$.

## The one nonfixed neighbor

There are $2m-1$ selections and $m$ external sites. Exactly one external site is selected once, and the others are selected twice. The former is the unique nonfixed site $y$. Write $p$ for the internal vertex of $R$ selecting it. All supported rows at $y$ have their local normals collinear. Otherwise the fixed velocities of all other sites would force the velocity of $y$ to be zero. Positive equilibrium leaves two possibilities.

* There is a second supported pair incident to $y$, with opposite ray to some fixed $z$. Thus $y$ is the midpoint of $p,z$, at distance one from each.
* The reaction of a supported wall balances the incident pair. The site $y$ is the perpendicular foot of $p$ on that wall, at distance one.

The needed savings from the ordinary projection bound are

| $m$ | $k$ | Required saving $2-\sqrt2-m\alpha$ |
|---:|---:|---:|
| 1 | 2 | $\sqrt2-1$ |
| 2 | 4 | $3\sqrt2-4$ |
| 3 | 6 | $5\sqrt2-7$ |

The positive savings obtained below are compared with this table separately. There is no addition of savings from intersecting segments.

## Two opposite pair rays

Suppose $|z-p|=2$.

**If $z$ lies on $R$**, the corresponding path length is at least three. Two unit steps between points at distance two would put the intermediate point at $y$. The projection bound saves at least $\sqrt2$.

**If $z$ lies on a tree arm outside $R$**, the path from $p$ to $z$ has $r\ge1$ common steps and $d\ge1$ arm steps, with $r+d\ge3$ by the same midpoint argument. Orient the two wall paths and choose signed axes so the sum contributed by these steps is $Z_x+U_y$, where $Z=z-p$ and $U$ is the displacement of the $r$ common steps. Thus $|Z|=2$, $|U|\le r$, $|Z-U|\le d$. The initial bound is $\sqrt2\,r+d$.

* For $r=1$, $d\ge2$, use $Z_x+U_y\le 2+r$, saving at least $\sqrt2-1$.
* For $r\ge3$ use $Z_x+U_y\le 2\sqrt2+d$, saving at least $\sqrt2$.
* For $r=2,d\ge2$ use $2+r$, saving at least $2\sqrt2-2$.
* For $r=2,d=1$ the identity
  $$
  (Z_x+U_y)^2+(Z_y-U_x)^2
  =|Z|^2+|U|^2+2\det(Z,U)
  $$
  gives a bound $\sqrt{12}$ on the contribution, because $|\det(Z,U)|=|\det(Z-U,U)|\le2$. The saving $2\sqrt2+1-\sqrt{12}$ exceeds $3\sqrt2-4$, and $r=2$ requires $k\ge4$ since $p$ is internal.

**If $z$ is external**, it is selected twice, say by $u,q$. Neither selecting vertex can be one index from $p$ on $R$, since it would be the midpoint $y$ of $p,z$. The farther index distance is therefore at least three when both vertices are on the same side of $p$. If they are on opposite sides, their mutual index distance is at least four, impossible because the fixed $z$ would shorten $R$ by its two incident edges. Write $q$ for the farther one. For index distance at least four, $|p-q|\le3$ saves at least $\sqrt2$. For index distance three, the nearer index distance is two, so $|p-u|\le2$ and $|q-u|=1$. With $e=(p-z)/2$ the first inequality gives $e\cdot(u-z)\ge1/4$. Thus $e\cdot(q-z)\ge-3/4$ and $|p-q|^2\le8$. This saves at least $3\sqrt2-4$ and the case requires $k\ge4$.

## A wall reaction

Follow the appropriate wall path from $p$ toward the wall in question, taking $r\ge1$ common steps and $d\ge0$ arm steps. The displacement along that wall's normal is one. Thus the total contribution is at most $1+r$, saving $\delta r+d-1$. This suffices if $d\ge1$, or if $d=0,r\ge3$, since in the latter case $k\ge4$. For $d=0,r=1$ the endpoint would be $y$, impossible.

For $d=0,r=2$ the other projection is at most $\sqrt3$ by the length bound two, so the saving is at least $2\sqrt2-1-\sqrt3$. This exceeds $5\sqrt2-7$ and handles $k=6$. For $k=4$, $p$ is the middle vertex. The two other internal vertices share an external neighbor $w$ because the sole remaining external site is selected twice. They are also both adjacent to $p$. The common-neighbor formula for two unit circles, together with $|p-w|\ge1$, bounds their separation by $\sqrt3$. Consequently their two-step subpath saves $\sqrt2(2-\sqrt3)>3\sqrt2-4$. This completes the estimate.
