# Opening a full-height front takes two rounds

The fourth root in [SecondBend](SecondBend.md) also occurs in an exact **finite** problem. This time the quantity to minimize is the size of a displacement permitting an increase of separation, with the labels fixed. We allow arbitrary missing sites inside a central box. No extremality hypothesis is needed.

## 1. Statement

Use $s=\sqrt3$, large integers $m,N$, and
$$
 0<g=m-sN\le 1/100,\quad \sigma=1-\sqrt{1-(g-\sigma)^2},
 \quad \Delta=g-\sigma,\quad c=1-\sigma,\quad \ell=m-\sigma .
$$
Here $\sigma$ is the unique solution in $(0,g)$ by monotonicity. The grid has $k=2N$ and even label parity. Its undeformed sites are $(x,sh)$ with $0\le x\le m$, $0\le h\le N$, both coordinates $x,h$ integral or both half-integral. Call integer $h$ a full row. For an integer $0\le a\le .001m$ put $b=m-N-a$. There are two types of sites.

* Below and including $h=N/2$ the sites $x\le h+a$ have type A and the rest type B.
* Above $h=N/2$ the sites $x\ge h+b$ have type B and the rest type A.

Move type A by $(0,\Delta)$ and B by $(-\sigma,0)$. Optionally remove any labels in
$$
          |x-m/2|\le .001m,\qquad |h-N/2|\le .001m.                \tag{1}
$$
The resulting configuration $Y$ in $[0,\ell]^2$ has minimum distance one. Adjacent horizontal sites are in contact even at the step from A to B since $c^2+\Delta^2=1$. Nearest diagonals within a type are contacts, and those changing type go from B to A upwards with a positive length gain. The opposite change is excluded by the expanding intervals on the two sides of the middle. All other pairs have a fixed margin.

**Theorem.** Define
$$
 \Omega_Y(r)=\max\{\delta(Z)-1:\ Z\in[0,\ell]^{|Y|}\times[0,\ell]^{|Y|},
                              \ \max_i |Z_i-Y_i|\le r\},
$$
where the two blocks of coordinates specify the planar sites. With absolute positive constants, for $0<r\le c_0 g$,
$$
               \frac{c_1 r^4}{m g^2}\ \le\ \Omega_Y(r)
                                     \ \le\ C m^2 r^4/g^2 .           \tag{2}
$$
Consequently for each such finite packing the opening power is exactly four. The contact deletion depth in [Paper II, component structure and local opening rate](../polytopes/SeparationPolytopes.tex) is two, also after rescaling into the unit square. Neither estimate in (2) is asserted to have optimal dependence on $m,g$.

To see the lower bound use §5 of SecondBend with main width $a/m$ in place of $w_m$ and keep $w_m=m^{-1/2}$ in the two small islands. All the strict margins used there still hold. The main interval contains the leftmost site also for $a=0$, since at half-integral times $h\ge1/2$. The mirrored assertion holds for the upper rows. For $0<\rho\le .01$ use the unique $\sigma'$ in $(0,g)$ satisfying
$$
     2\sigma'-(\sigma')^2=(1+\rho^2)(g-\sigma')^2 .
$$
We have $\sigma'-\sigma\asymp g^2\rho^2$ by the mean value theorem and $g-\sigma'\asymp g$. The heights change by $O(g\sqrt\rho)$, the horizontal components by $O(g^2\rho)$ by the capped subtractions, and the final dilation back to side $\ell$ moves the sites by $O(g^2\rho^2)$. Remove exactly the same sites as before. The new separation is at least $\ell/(m-\sigma')$. Take $\rho$ a sufficiently small constant times $(r/g)^2$.

## 2. A system of approximate linear inequalities

Let $(U,V)$ be vectors at the sites, satisfying the inward inequalities at active walls. Suppose on each contact with unit direction $e$, oriented from the first site to the second,
$$
                     e\cdot(\Delta U,\Delta V)\ge-\eta .          \tag{3}
$$
In (3) the differences are second minus first. Here $\eta\ge0$ is arbitrary. Use the projections
$$
                        P=U+sV,\qquad Q=-U+sV .
$$
Along a right-up diagonal of one type $P$ is nondecreasing up to $2\eta$ per edge, and along a left-up one the same holds for $Q$. Write $R=m\eta$, $R_*=R/\Delta$. All constants below are absolute. We say a site is controlled if $|U|+|V|\le C R_*$.

Use the two outer bands $|h-N/2|>.002m$. In these bands, on every full row $U$ is bounded below by $-R$ on A and above by $R$ on B by summation from the respective vertical wall. Let $M$ be the maximum of $|U|$ over the full rows in these bands. In fact on both full and intermediate rows there we have
$$
             P,Q\le M+O(R)\text{ on A},\qquad
             P,Q\ge-M-O(R)\text{ on B}.                           \tag{4}
$$

Indeed go from A up and right to the top. This stays in A. From below, $x-h\le a$, so at the middle this path is to the left of (1), and at the top $x\le N+a<m-a$. From above use $x-h<b$. For $Q$ go up and left and on reaching $x=0$ reflect up and right, using $Q\le P$ there. The portion after reflection satisfies $x\le h$. The boundary $x=0$ is reached on a full row if reached at all. At the top $V\le0$, giving the claims. For B reverse the paths by central inversion, negating the vectors. Throughout the proof this inversion interchanges the two conventions at $h=N/2$. Every use across that row has clearance from both transition positions or stays in the same type for both conventions.

At each step from A to B in a full row of the bands,
$$
              c(U_A-U_B)\le \Delta(V_A-V_B)+\eta.                 \tag{5}
$$
By (4), $s(V_A-V_B)\le 2M+O(R)$. Using horizontal monotonicity on each side and the wall signs as above gives
$$
                         M\le \frac{2\Delta}{sc}M+O(R).
$$
Thus $M=O(R)$. By (4) we have $sV\le-|U|+O(R)$ on A, $sV\ge|U|-O(R)$ on B. At a step (5) also gives $V_A-V_B\ge-O(R/\Delta)$. Thus both ends of every full-row step in the bands are controlled. The factor $1/\Delta$ is kept in this estimate because the contact is nearly horizontal.

## 3. Propagating control with a bounded number of turns

On the full rows in the bands a controlled A site controls the full-row endpoints of any straight upward diagonal in A remaining there. Indeed one projection has a lower bound $-O(R_*)$ at the endpoint by transport. The other bounds follow from $U=O(R)$ on that row and (4). One can change diagonal direction a bounded number of times on full rows. The reversed assertion holds downwards for B. In particular the constants in this argument do not grow with the number of rows traversed.

We record the parity detail of propagation. Suppose the upward cone from a controlled full-row site of type A at abscissa $x_0$, up to $j\le .28m$ rows, lies in A in one band, truncating the cone at the vertical walls. For $j\ge3$ it controls **all** integer sites of that row at distance at most $j$ from $x_0$. For displacements of parity $j$ take steps $+1,-1$ with at most one turn. Order the two runs to stay inside the square, going first towards the farther wall. To change parity, after two rows we control $x_0$ and whichever of $x_0\pm2$ lie in the square. For two such controlled sites $z,z+2$ at distance two, transport $P$ to $z+1/2$ and $Q$ to $z+3/2$ half a row higher. By (4) the first $U$ is at least $-O(R_*)$ and the second at most $O(R_*)$. Horizontal comparison gives both bounds at both sites, hence control of both projections. This gives control at the original two columns one row higher by the opposite diagonals. So at row three we may start at any of $x_0,x_0\pm2$ present in the square. The remaining runs reach every desired displacement of parity $j-1$ and magnitude at most $j-1$. For magnitude at least two first choose the shift by two in its direction. For smaller magnitude start at $x_0$. This proves the assertion, also for B in reverse.

Let
$$
                d=\lfloor .01m\rfloor,\qquad L=\lfloor .27m\rfloor,
          \qquad H=N-L,\qquad D=\lfloor .22m\rfloor .
$$
We now show that all sites on rows $d,N-d$ are controlled, as well as B on row zero and A on row $N$. Inversion reduces this to rows $0,d$. For the lower rows use the following intervals.

1. On A the seed at $(a,0)$ controls the whole A part at integer heights $a+3\le h\le L$ by the cone just proved.
2. The B seed at $(a+1+L,L)$ controls
$$
                a+1+h\le x\le a+1+2L-h
$$
at $h=0,d$ by the reverse cone.
3. On row $H$ the first part of item 1 after inversion controls the B interval $b+H\le x\le m$. Follow leftward diagonals down to $D$. Even at the middle $x\ge h+b$, so (1) is avoided. At the endpoints use (4) and $U=O(R)$ to obtain control on $b+D\le x\le m-H+D$. Now use downward cones within the lower band. For $h=0,d$ they cover $b+h\le x\le m$ since $2D-H-h>0$. This overlaps item 2 since $a+1+2L-h>b+h$.

Consider the following two paths, with bends on full rows, and their images by inversion.

* From A at $(d+a,d)$ go up and left to the wall, then up and right to row $N-d$, then up and left to the top.
* From B at $(d+a+1,d)$ go down and right to the bottom.

**Every vertex of the paths is controlled.** Here is a check that includes the half rows and the passage through the middle. For the second path both diagonal neighbors below and both above each intermediate vertex are in the controlled B intervals of item 2, which apply also between zero and $d$. Both projections are trapped between bounds from those neighbors. For the first path the first leg lies in the full A triangle of item 1. The intermediate vertices have both diagonal neighbors on both adjacent full rows in that triangle, including at the half step from the tip and near the left wall.

On the long rightward leg $x=h-2d-a$, and on the final leg $-4d-a\le x-h\le-2d-a$. For full rows $h\ge L$ outside the middle band, all sites
$$
                              h-L\le x\le h+a
$$
are controlled by straight rightward transport of $P$ from row $L$, since these paths in A avoid (1) and $U=O(R)$ at their endpoints. This and item 1 cover both neighboring full rows for intermediate vertices away from the middle as above. For $|h-N/2|\le .002m+2$, take the nearest full rows on either side of the middle band, strictly outside this enlarged range. From the vertex in question follow the two straight diagonal lines in both directions to these rows. The change of $x-h$ is at most $.008m+12$, leaving both columns inside the displayed interval at both ends, and the entire traversal is in A with clearance from (1). Trapping both projections now proves control. Inversion gives the other two paths.

## 4. A second application of the inequalities

Keep just the horizontal contacts on rows $d,N-d$, on the B segment of row zero and on the A segment of row $N$, and the four paths in §3. Keep the wall inequalities at their sites. Suppose now (3) holds on this smaller system with tolerance $\zeta$ in place of $\eta$. We show that the horizontal edge projections on row $d$ are at most $O(m\zeta)$ and their sum is at most $O(m\zeta)$.

Write $M'$ for the maximum absolute horizontal component on $d,N-d$. We have $U\ge-O(m\zeta)$ on their A parts and $U\le O(m\zeta)$ on B. The same one-sided bounds hold on the retained outer segments. Thus $Q\le O(m\zeta)$ on the retained top and $Q\ge-O(m\zeta)$ on the retained bottom. From the A tip follow the first path, transporting $Q$, then $P$, then $Q$. At the wall $Q\le P$. At row $N-d$ we have $P\le Q+2M'$. From the B tip follow the second path. We obtain
$$
             Q_A\le2M'+O(m\zeta),\qquad Q_B\ge-O(m\zeta).
$$
Consequently $s(V_A-V_B)\le4M'+O(m\zeta)$. The same estimate holds at the other tip by inversion. As in (5) this gives $M'\le 4\Delta M'/(sc)+O(m\zeta)$, hence $M'=O(m\zeta)$. Sum the horizontal projections by telescoping, allowing for the altered direction at the step. The correction is
$$
                       (c-1)(U_B-U_A)+\Delta(V_A-V_B),
$$
bounded above by $O(m\zeta)$. This proves the sum estimate and, since each projection is at least $-\zeta$, the individual assertion. Using both inner rows avoids any need to fix the A segment of row zero or the B segment of the top.

For the nonlinear problem let a displacement of maximum norm $r$ gain separation $\lambda\ge0$. For each original contact with relative displacement $z$,
$$
                     e\cdot z\ge\lambda-|z|^2/2 .
$$
Apply §§2–3 with $\eta=2r^2$. On every site of the smaller system the displacement is $O(mr^2/\Delta)$. We can therefore take $\zeta=C m^2 r^4/\Delta^2$ in §4. Summing the nonlinear bound over the $m$ horizontal edges on row $d$ gives $m(\lambda-\zeta)\le O(m\zeta)$. This proves (2). The depth assertion follows by norm equivalence at each fixed grid size and the opening theorem of Paper II. Equivalently, at zero tolerance all pairs in the smaller system survive the first deletion and row $d$ remains blocked in the second test. The deformation in §1 shows no further round is needed. $\square$

## 5. What this gives for the global problem

In the application in [BendingScore §1](BendingScore.md) take $k$ even, using the translated grid of multiples of $1/\sqrt3$ instead of $2/\sqrt3$. The same bounded partial quotient argument applies. Use $a=0$ or $a=o(m)$ here. At the critical separation $1/\ell$ the $n$ highest-potential selection in BendingScore §6 omits only sites in (1) for all sufficiently large $n$. Indeed the sublevel area tends to zero, the limiting potential has its unique minimum at the center, and the selection changes only a vanishing level band, uniformly by that section. Therefore for every $0<\epsilon<1$ and every sufficiently large $n$ there are
$$
                        \gg_\epsilon n^{(1-\epsilon)/2}/\log n
$$
different interior separations having configurations $X=Y/\ell$ of depth exactly two with $F_n(1/\ell)-S(X)=o(nmg)$. Here $g\asymp n^{-\epsilon/2}$ and $m\asymp\sqrt n$. This is an approximation on the scale of the front loss, by the case $E=1$ there. It does not establish that any of these configurations attains $F_n$ exactly.

In particular a sequence of near optimizers can realize the full limiting front and have no rigid core even after a macroscopic central region has been opened. The [local maximum theorem](FrontMaxima.md) shows that a particular choice of central deletions yields sharp local maxima of the distance sum. At fixed $n$ a continuous vertical turn of the global value would require further information on exact maximizers and their alternatives. An arithmetic test of the path indices is in [front_depth.py](../../scripts/weighted_flux/front_depth.py).
