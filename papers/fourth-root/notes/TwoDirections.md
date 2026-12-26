# A second-round stress requires at least three contact directions

Use the notation of *Two obstructions to a fourth root in the square*. The maximal positive stress support $G$ is the union of the supports of all nonnegative dependencies of the original contact and wall rows. A pair survives the first deletion if and only if its relative velocity vanishes on the common kernel of the rows of $G$. This follows from the linear span lemma in that note. A residual stress is a nonzero nonnegative dependence among the surviving rows. A supported component using both axes has paths between both pairs of opposite walls by coordinate flow. On any such component of a residual stress, all velocities in $\ker G$ vanish, since they are common along the surviving edges and have both normal components zero at the walls.

**Theorem.** Suppose $0<s<1$ and $X$ belongs to the right trace for the square. For each component $H$ of any residual stress, the component $G_0$ of $G$ containing $H$ uses at least three distinct *unoriented pair directions*. This assertion holds without an optimality assumption.

**Proof.** Normalize the contact length to one, so the square side is $L=1/s>1$. First suppose that $H$ uses only a horizontal chain spanning the square, the vertical case being identical by symmetry. Each chain vertex needs a supported nonhorizontal edge in $G_0$, since in its absence vertical balance excludes a supported horizontal wall reaction there and an individual vertical velocity in $\ker G$ would disprove retention. If the nonhorizontal direction is oblique, reflect so that its upward vector points right. When the chain lies below the top wall, vertical balance requires an upward edge at its right endpoint, impossible. On the top wall, the left endpoint cannot have a downward edge. If instead the other direction is vertical, each vertex must be on a complete supported vertical chain by vertical balance. This gives the whole square grid. Its row and column inequalities force every velocity to vanish, a rigid core.

Hence $H$ uses both axes, and all its vertices must be fixed on $\ker G$. If $G_0$ has only horizontal and vertical contacts, a path across the square in $H$ itself gives a surviving chain, a contradiction.

### One axial direction

Suppose the two directions are horizontal and oblique. Reflecting if necessary, the upward oblique unit vector is $(a,b)$ with $a,b>0$. A vertical flow path of $H$ must consist of $k=L/b\ge2$ identical oblique steps. Every intermediate vertex lies in the interior and must have a supported horizontal edge in $G_0$, since otherwise a motion of that point alone perpendicular to the oblique direction lies in $\ker G$. At each interior vertex the two independent directions balance separately. Hence a horizontal edge continues straight to both vertical sides. It follows that $L$ and the horizontal coordinates of the intermediate vertices are integers. If $k=2$, then $1<L=2b<2$, impossible. If $k\ge3$, consecutive intermediate vertices have horizontal difference $a\in(0,1)$, again impossible.

### Two oblique directions

At an interior vertex the positive stresses balance separately in each direction. At a noncorner wall vertex exactly two rays, one in each direction, must balance tangentially. At a corner there is at most one incident edge if the directions have opposite slopes. If the slopes have the same sign, no noncorner wall vertex is possible. Straight continuation from any interior point would then force every edge to lie on the same corner diagonal. This reduces to the one-direction case, in which a transverse motion at an intermediate point rules out retention since $L>1$.

With opposite slopes, pair incident edges by straight continuation in the interior and by their unique turn on an open wall. This decomposes the edges of $G_0$ into trajectories joining corners or closed trajectories. A positive stress on a subgraph must follow the same continuation. Consequently any edge of $H$ carries its entire trajectory into $H$.

No closed trajectory can occur in $H$. Orient it and choose a stress $\lambda$ positive throughout $G_0$. Prescribe the projection of velocity on the oriented unit direction of each edge $e$ of the trajectory to be $1/\lambda_e$ at both endpoints. Set the projections on the other trajectories to zero. At an interior vertex the prescriptions agree along a straight continuation by stress balance and the two line directions are independent. At a wall with incoming unit direction $u$, outgoing unit direction $v$ and wall tangent $t$, equilibrium gives
$$
\lambda_{\rm in}(u\cdot t)=\lambda_{\rm out}(v\cdot t).
$$
Thus a velocity tangent to the wall realizes both projections. This gives a vector in $\ker G$ which is nonzero along the selected trajectory. Self-intersections in the interior cause no conflict, since the two directions are independent. At a noncorner wall only two supported rays meet, so crossings there are impossible. Unsupported contacts may impose further inequalities on cone velocities but do not restrict its linear span, by the linear span lemma. A residual component using both axes would require all these velocities to vanish.

After a symmetry, a corner trajectory of $H$ starts at $(0,0)$ with first step $(a,b)$, and the other unoriented direction is $(c,-d)$, where $a,b,c,d>0$. The first neighbor $(a,b)$ is interior. Its velocity is fixed, so both neighbors $(a,b)\pm(c,-d)$ in the second direction are necessary by the same single-site transverse test and positive equilibrium. Hence $a\ge c$ and $b\ge d$. Since both directions have unit length this forces $a=c,\ b=d$.

### Completing the reflected grid

Now every edge has projections of absolute values $a,b$. The coordinate flow paths give integers $r=L/a$ and $t=L/b$, both at least two. All vertices in the component are $(ia,jb)$ with $0\le i\le r$, $0\le j\le t$ and $i+j$ even, by connectedness to the origin.

Put $g=\gcd(r,t)$ and $f(k)=\sin(\pi k/g)$. The assignment
$$
v_x=b\big(f(i-j)+f(i+j)\big),\qquad
v_y=a\big(f(i-j)-f(i+j)\big)
$$
on this component, and zero elsewhere, belongs to $\ker G$. The projections along the two directions are constant along their own edges, and on each wall the normal component vanishes. Since $(a,b)$ is fixed, $f(2)=0$, so $g\le2$.

Consider the full potential grid of even index parity, with all diagonal unit steps. Every trajectory in this grid reaches a corner. Indeed, unfold the reflections in the walls. From $(i,j)$ in the signed index direction $(\epsilon,\eta)$ a corner is reached when
$$
k\equiv-\epsilon i\pmod r,\qquad
k\equiv-\eta j\pmod t .
$$
These congruences are compatible by $g\le2$ and even parity. Thus the whole grid has at most two trajectories, since each available corner has degree one. If $g=1$ there are precisely two even-parity corners and one trajectory. If $g=2$, all four corners are available. In the latter case the two directions through $(1,1)$ lie on different trajectories. The residue $i-j\bmod 4$ for a same-sign step and $i+j\bmod 4$ for an opposite-sign step agree through reflections, since $r,t$ are even and $i+j$ is even. At $(1,1)$ these two residues are $0$ and $2$.

The first trajectory and the required crossing at $(1,1)$ therefore exhaust all trajectories. The continuation rule forces $G_0$ to contain the entire grid. Each corner has both wall reactions positive, so its velocity is zero. Zero longitudinal velocity propagates along each trajectory by the same straight and wall rules. At every interior vertex both directions are present, and at each noncorner boundary vertex its wall normal and a contact suffice to force zero velocity. The positive stress thus makes the whole grid a rigid core. This contradicts membership in the right trace and proves the theorem.

### A related divisibility test with axes allowed

Suppose all directions in $G_0$ are among the axes and $(a,\pm b)$ with $a,b>0$, and $L$ is irrational. Every horizontal flow path has $m$ horizontal and $r$ oblique steps and every vertical one has $n$ vertical and $t$ oblique steps, where
$$
L=m+ra=n+tb .
$$
Here $r,t>0$ and $a,b$ are irrational, so the counts are unique. Every vertex has coordinates $(p+ia,q+jb)$ with nonnegative integer indices bounded by $(m,r,n,t)$ in this order. This follows from the respective flow paths, transferring a missing coordinate along edges of zero projection if needed. Axial edges preserve $i,j$ by irrationality, while oblique edges take unit index steps. The same sine velocity works and vanishes on $H$. Thus $g$ divides $2i$ for each vertex of $H$. Its horizontal path visits $i=1$, so $\gcd(r,t)\le2$. The divisibility test alone does not settle the cases of three and four directions.
