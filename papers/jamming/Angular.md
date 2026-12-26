# Rigidity of the extended frame

The entry point is [AngularStress](lean/Jammed/AngularStress.lean), theorem `Jammed.Plane.Angular.Net.UnitStruts.zero`. It proves the infinite-plane part of the rigidity argument, including the conversion of one-sided contact inequalities to bar equations. The lengths of the inserted strips are arbitrary nonnegative integers. No numerical rank test, finite sample or generic-position hypothesis enters this proof.

## Input and conclusion

All lengths are in disk diameters. In the rotated coordinates $u=(x+y)/\sqrt2$ and $v=(x-y)/\sqrt2$, write $r=\sqrt3$, $H=2+r$, $h=H/2$ and $a=(1+r)/2$. Here $r$ denotes the quadratic surd. The physical radius plays no role in the plane argument. The definitions reuse `Pt`, `dot`, `cross` and `r` from [Surd](lean/Jammed/Surd.lean) and `H` from [Tile](lean/Jammed/Tile.lean). In the older coordinate units the unexpanded tile has side `W` equal to $4H$, hence $W/\sqrt8=\sqrt2 H$ in diameters.

[AngularNet](lean/Jammed/AngularNet.lean) defines `Net` by four functions. The positions $c_i$ and stretches $s_i$ are indexed by $i\in\mathbb Z$. The predicate `full i j` and the phase $b_{ij}$ are indexed by $(i,j)\in\mathbb Z^2$. The predicate `Site` includes all of the following points, translated by $(c_i,c_j)$.

* The twelve offsets in [AngularRim](lean/Jammed/AngularRim.lean) start at $(h,1/2)$ and proceed counterclockwise through $(a,a)$ and $(1/2,h)$. Rim indices run from $0$ to $11$ modulo $12$.
* The northeast patch has vertices $(a+p,a+q)$ for $0\le p\le s_i+1$ and $0\le q\le s_j+1$.
* The horizontal band has vertices $(h+p,-1/2+q)$ for $0\le p\le s_i$ and $q\in\{0,1\}$. The vertical band has vertices $(-1/2+p,h+q)$ for $p\in\{0,1\}$ and $0\le q\le s_j$.
* At a full site include the hub and the six unit vectors with angles $(k+1)\pi/6$ for $k\bmod2=b_{ij}$. [AngularWedge](lean/Jammed/AngularWedge.lean) gives their exact offsets, their two adjacent rim vertices, and all unit and determinant identities used below.

Each velocity is sampled from a single function $V:\mathbb R^2\to\mathbb R^2$ of position. Coincident descriptions of a point therefore agree automatically, including the facing sides of a zero-width band. [AngularFrame](lean/Jammed/AngularFrame.lean) records the twelve identifications of grid corners with rim vertices.

The main hypotheses are as follows.

| Lean predicate | Mathematical meaning |
| --- | --- |
| `d.Pitch` | $c_{i+1}=c_i+H+s_i$ for every integer $i$. |
| `d.Phases` | At every full site $b_{ij}\in\{0,1\}$. |
| `Covering d.full` | Every site on $i+j=1$ is full, and every elementary lattice square has at least one full corner. |
| `d.UnitStruts V` | For any two sites at unit distance, $\langle y-x,V(y)-V(x)\rangle\ge0$. |
| `d.Periodic n V` and $n>0$ | $s_{i+n}=s_i$ and some $U$ satisfies $c_{i+n}=c_i+U$ for every $i$. Translation by either $(U,0)$ or $(0,U)$ preserves $V$ everywhere. The mask and phases require no periodicity. |
| `d.Normals V` | At the rim of $(0,0)$ the velocity components agree at vertex $1$ and sum to zero at vertex $10$. If $c_0=0$, these are the normal conditions on $u=v$ and $u=-v$. |

The conclusion is $V(x)=0$ at every site. [AngularStruts](lean/Jammed/AngularStruts.lean) contains the one-sided and period interfaces. The proof separates into two implications. `UnitStruts.localBars` needs neither the covering condition nor the wall normals. `Local.zero` in [AngularFreeze](lean/Jammed/AngularFreeze.lean) needs only the specified grid, strip and wheel bars, the pitch, covering, the two normals and equality of velocities at vertex $1$ of $(0,0)$ and $(n,n)$. `UnitBars.zero` supplies the same conclusion when all unit contacts are known to be bars.

## From struts to bars

For an oriented unit edge $e$ whose ends have velocities $p,q$, set
$$
D_e=\langle e,q-p\rangle,\qquad F_e=\det(p+q,e).
$$
Reversal preserves $D_e$ and negates $F_e$. The sum of $F_e$ around a polygon is twice the first variation of its signed area. [AngularFlow](lean/Jammed/AngularFlow.lean) uses `Tight x P` for the pair of conclusions $x\ge0$ and $x=0\Rightarrow P$. This lets a zero sum of nonnegative contributions recover every relevant contact equation. [AngularWeak](lean/Jammed/AngularWeak.lean) and [AngularWeakGeometry](lean/Jammed/AngularWeakGeometry.lean) obtain the local inequalities directly from `UnitStruts`. [AngularIncidences](lean/Jammed/AngularIncidences.lean) performs the analogous unit-length checks for the direct bar interface.

For counterclockwise triangles, squares and regular dodecagons the boundary flux is respectively $1/r$, $1$ and $H$ times the sum of contact derivatives. These identities appear in [AngularTriangleStress](lean/Jammed/AngularTriangleStress.lean), [AngularGridStress](lean/Jammed/AngularGridStress.lean) and [AngularRimStress](lean/Jammed/AngularRimStress.lean). The first two give all grid and triangle-strip contributions by cancellation of internal edges. [AngularStripStress](lean/Jammed/AngularStripStress.lean) includes strips reduced to a single triangle. [AngularFaces](lean/Jammed/AngularFaces.lean) treats every rim as empty in this step. A zero-width band inherits its only transverse bar from the rim.

Assign the rim, the two outward bands, the northeast patch and its four strips to $(i,j)$. The sum $S_{ij}$ of these eight counterclockwise boundary fluxes is nonnegative. Let $E_k$ denote rim flux $k$ at $(i,j)$, $B_x$ the flux along the bottom of its horizontal band from left to right, and $B_y$ the flux along the left of its vertical band from bottom to top. Set
$$
X_{ij}=-B_y+\sum_{k=3}^{7} E_k,\qquad
Y_{ij}=B_x+\sum_{k=8}^{10} E_k + E_6(i+1,j)+E_7(i+1,j).
$$
[AngularDivergence](lean/Jammed/AngularDivergence.lean) checks every incidence and sign in
$$
S_{ij}=X_{ij}-X_{i+1,j}+Y_{ij}-Y_{i,j+1}.
$$
By periodicity $X_{i+n,j}=X_{ij}$ and $Y_{i,j+n}=Y_{ij}$. [AngularTorus](lean/Jammed/AngularTorus.lean) sums over an $n\times n$ rectangle starting at any pair of indices. The sum is zero, so all frame derivatives vanish.

It remains to recover the interior bars of each full wheel. Write $e_k$ for the rim edge vector, $v_k$ for the rim velocity, $w_k$ for the chosen tip velocity and $o$ for the hub velocity. Put
$$
P_k=\langle e_{k-1},r v_k-w_k-(r-1)o\rangle.
$$
At a selected $k$, the two tip-to-rim derivatives, $r-1$ times the spoke derivative and the derivative between tips $k$ and $k+2$ sum to
$$
P_k-P_{k+2}+2D_{e_k}+rD_{e_{k+1}}.
$$
The two rim derivatives already vanish. All four coefficients on the left are positive. Taking the six selected tips in cyclic order forces equality. [AngularWheelStress](lean/Jammed/AngularWheelStress.lean) proves this identity and the result for both phases, independently at each wheel.

## From bars to a common translation

For each bar $e$ the velocity difference has the form $\lambda_e Je$ with $J(u,v)=(-v,u)$. [AngularBasic](lean/Jammed/AngularBasic.lean) proves uniqueness of this rate on unit edges and equality of rates on triangle sides and opposite parallelogram sides. [AngularGrid](lean/Jammed/AngularGrid.lean) propagates these equations through every grid and strip.

Let $\alpha_{ij},\beta_{ij}$ be the horizontal and vertical rates on the northeast patch. Let $\xi_{ij}$ be the rate on the right edge of the rim and $\eta_{ij}$ that on its top edge. The strips and bands determine all twelve rim rates, in order,
$$
\begin{aligned}
&\alpha_{ij},\ \beta_{ij},\ \eta_{ij},\
\beta_{i-1,j},\ \alpha_{i-1,j},\ \xi_{i-1,j},\\
&\alpha_{i-1,j-1},\ \beta_{i-1,j-1},\ \eta_{i,j-1},\
\beta_{i,j-1},\ \alpha_{i,j-1},\ \xi_{ij}.
\end{aligned}
$$
[AngularTracks](lean/Jammed/AngularTracks.lean) derives this list directly from the local bars. The two components of the sum of the twelve velocity differences give the line invariants
$$
C_i=\eta_{ij}+\tfrac12(U_{ij}+U_{i-1,j}),\qquad
D_j=\xi_{ij}+\tfrac12(Z_{ij}+Z_{i,j-1}),\qquad
U=\alpha+r\beta,\quad Z=r\alpha+\beta.
$$
[AngularClosure](lean/Jammed/AngularClosure.lean) proves independence of $j$ in $C_i$ and of $i$ in $D_j$.

[AngularWheel](lean/Jammed/AngularWheel.lean) shows that the rim of a full wheel has a common rate $A$ on the even edges and $B$ on the odd ones. Its four adjacent patches have pair $(A,B)$, whence
$$
C_i=2A+rB,\qquad D_j=rA+2B.
$$
Successive full wheels along $i+j=1$ share a patch. This diagonal meets every row and column. The two line invariants thus have a single pair of values everywhere. Since $4-r^2=1$, every full wheel has the same pair of rates. The covering condition gives that pair on every patch. [AngularConsensus](lean/Jammed/AngularConsensus.lean) also proves that the covering condition follows from the full diagonal and the requirement that diagonally adjacent odd-sum sites cannot both be open.

[AngularPeriod](lean/Jammed/AngularPeriod.lean) finishes by using only the velocity at rim vertex $1$. Write it as $(x_{ij},y_{ij})$. Its increments for one horizontal and one vertical index step are respectively
$$
(0,(s_i+2)A+rB),\qquad (-(s_j+2)B-rA,0).
$$
Consequently one step from $(i,i)$ to $(i+1,i+1)$ increases $y-x$ by $(s_i+2+r)(A+B)$ and $y+x$ by $(s_i+2-r)(A-B)$. Both coefficients are positive. Equality of the two endpoint velocities after $n>0$ diagonal steps forces $A=B=0$. All rim, grid, strip, band and wheel velocities now coincide. The two normal conditions kill this translation.

## Extending a finite velocity

[Reflect](lean/Jammed/Reflect.lean), theorem `Jammed.Plane.Reflect.lift`, works with an arbitrary plane point set $S$. Its [interface](lean/Jammed/ReflectBase.lean) assumes invariance under interchange of $u,v$, simultaneous negation, and translations by $(2T,2T)$ and $(2T,-2T)$ in both directions. Write $A=u+v$, $B=u-v$. The finite cut $K$ contains exactly the points of $S$ with $A,B\in[0,2T]$. Each of these two scalar coordinates is either on an endpoint or at least one away from it, separately for each endpoint. For each wall incident with a point there is a unit neighbour in $K$ off that wall. These assumptions concern the actual cut, including its full wheels.

At either endpoint of a wall coordinate, replace that velocity component by zero. For the coordinate $a$ at one end of an edge and $b$ at the other, let $v$ be the original component at $a$ and $\tilde v$ its projection. The gain in twice the contact derivative from this term is $(b-a)(v-\tilde v)\ge0$ by the inward sign in `PlayUV`. If the projected velocity vanishes everywhere on $K$, all these gains vanish on every contact. Taking the designated neighbour with $b\ne a$ recovers the original zero normal velocity. [ReflectAxes](lean/Jammed/ReflectAxes.lean) gives the coordinate identities and [ReflectProjection](lean/Jammed/ReflectProjection.lean) proves both implications.

[ReflectScalar](lean/Jammed/ReflectScalar.lean) folds each real coordinate into $[0,2T]$ by alternating the orientation of consecutive intervals of length $2T$. Transport the projected component with the same sign. Both orientations agree on a shared endpoint. [ReflectSymmetry](lean/Jammed/ReflectSymmetry.lean) sends every site into $K$. For two sites at distance one the absolute difference of either scalar coordinate is at most $\sqrt2<2$. The gap conditions exclude crossing a wall with both endpoints strictly off it. [ReflectContact](lean/Jammed/ReflectContact.lean) proves that both scalar values lie in one closed interval of the fold. Thus the distance and the projected contact derivative are preserved. [ReflectPeriod](lean/Jammed/ReflectPeriod.lean) and [ReflectField](lean/Jammed/ReflectField.lean) prove both periods $(4T,0)$, $(0,4T)$ and tangency on $u=v$ and $u=-v$.

## The square cut and the theorem with no geometric hypotheses

[ExpandedSheet](lean/Jammed/ExpandedSheet.lean) uses a pitch sequence of nonnegative integers and a centre sequence with odd symmetry, half-period reflection and full-period translation. [ExpandedLine](lean/Jammed/ExpandedLine.lean) proves the three-product description, separation from the centres and the count
$$
16m^2+16mp+2p^2+4m+2p
$$
in the diamond, starting with these one-dimensional conditions. [ExpandedWall](lean/Jammed/ExpandedWall.lean) supplies the wall gaps and inward neighbours. [ExpandedMask](lean/Jammed/ExpandedMask.lean) folds the checkerboard choice and both possible orientations of each compulsory wheel across every seam. [ExpandedSockets](lean/Jammed/ExpandedSockets.lean) matches this mask with the two finite sets of cavity addresses. [ExpandedPack](lean/Jammed/ExpandedPack.lean) proves separation and exact recovery of the compulsory word. [ExpandedCut](lean/Jammed/ExpandedCut.lean) identifies the restriction of the infinite array, including every prescribed wheel, and supplies each boundary witness for the reflection lemma.

[ExpandedInfinite](lean/Jammed/ExpandedInfinite.lean) feeds the reflected vector field to the angular theorem with period $4m$ in each index. [Expanded](lean/Jammed/Expanded.lean) combines the resulting zero-motion statement with the location, clearance and separation of all optional cavities. The lemma `realized` proves the empty-site interface for every $m\ge3$ and $0\le p\le m$. [ExpandedLineExist](lean/Jammed/ExpandedLineExist.lean) places all $p$ extra units in the last of the first $m$ gaps. The proof of the mesh needs only one realization per pair of parameters. The pitch, stress and angular results allow nonuniform sequences. The formal construction uses the specified checkerboard, while the text allows other masks satisfying the covering condition.

[Linear](lean/Jammed/Linear.lean) exports `Jammed.Plane.Expanded.inventory`, `band` and `many_radii`. The first gives the coefficient lower bound at the physical radius with symmetry removed. The last two prove the open-band assertions for the unit square, with positive constants uniform in the population. Their statements do not assume an array, a projection or a putative geometry. The [closed-band theorem](lean/Jammed/Spectrum.lean) uses a separate local transfer proof. All of these modules enter the [same kernel replay](README.md#reproduction).
