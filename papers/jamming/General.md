# Fixed-cube rigidity and upper bounds

The two Lean entry points are [Jammed.GeneralGraph](lean/Jammed/GeneralGraph.lean) and [Jammed.GeneralCounting](lean/Jammed/GeneralCounting.lean). The former includes the continuous path criterion, the rigid subpacking theorem and geometric restrictions on the named contact graph. The latter proves an exponential bound in every fixed positive dimension independently of planar graph enumeration. The mathematical antecedents and the external inputs to the sharper planar estimate are reviewed in [the literature audit](refs/Fixed.md).

## Variables and contact conventions

Let $I$ be the finite set of labels and $A$ the finite set of coordinates. Write $n=|I|$ and $d=|A|$. In [General](lean/Jammed/General.lean), `Feasible W q x` means $x_i\in[0,W]^A$ with $\|x_i-x_j\|^2\ge q$ for distinct labels. In particular $q$ is a **squared** distance. The function `Motion` requires one inward sign on each active wall and
$$
\langle x_i-x_j,v_i-v_j\rangle\ge 0
$$
on each active pair. The predicate `Rigid` means that every such $v$ vanishes on every label. Feasibility is a separate hypothesis throughout.

[GeneralPhysicalBox](lean/Jammed/GeneralPhysicalBox.lean) instead uses actual centres in the unit cube and physical radius $r$. Its predicate `Physical.Packing` imposes the wall bounds $r\le x_{ia}\le 1-r$ and squared separation $(2r)^2$. Subtracting $r$ in every coordinate identifies this fibre with $W=1-2r$, $q=(2r)^2$. In the diameter-one convention this same packing has centre-box width $(1-2r)/(2r)$ for $r>0$.

The weak and strict predicates quantify over a neighbourhood of the labelled centres. At a weak maximum there is no nearby packing at a larger radius. At a strict maximum every nearby packing of at least this radius has the same centres and radius. The walls stay fixed and each ball is retained. This definition gives no assertion about deforming the container.

## Isolation, paths and weak maxima

* [GeneralTopology](lean/Jammed/GeneralTopology.lean) and [GeneralIsolation](lean/Jammed/GeneralIsolation.lean) prove `Jammed.rigid_iff_isolated`. The exact squared-distance expansion has a nonnegative quadratic term, so a nonzero admissible velocity gives a short feasible straight motion. Conversely, normalize secants from distinct nearby feasible points to unit sup norm and pass to a convergent subsequence. Dividing the contact expansion by the step length yields a nonzero admissible velocity. Pair distances remain Euclidean throughout.
* [GeneralPaths](lean/Jammed/GeneralPaths.lean) proves `rigid_iff_pathFixed` and `Physical.strictMaximum_iff_pathFixed`. An isolated point has clopen preimage along a continuous feasible path starting there. In the converse direction a short straight motion can be parametrized by the closed unit interval. No differentiability assumption on paths is used.
* [GeneralEdges](lean/Jammed/GeneralEdges.lean), [GeneralMinimal](lean/Jammed/GeneralMinimal.lean) and [GeneralCore](lean/Jammed/GeneralCore.lean) prove `weakMax_iff_exists_core` for a positive centre-box width and $d>0$. In an open neighbourhood retaining all strict inequalities and excluding any better spacing, minimize the number of active ordered pairs at the fixed spacing. At least one remains. On every remaining pair all admissible velocities agree at its ends, since differing velocities would open it. A motion on the set of pair endpoints extends by zero. If an endpoint moves with nonzero velocity $v$, maximize $x_i\cdot v$ over endpoints with that same velocity. Moving just this endpoint with velocity $v$ preserves all first-order signs and contradicts agreement on its incident pairs. Thus all pair endpoints form a rigid subpacking. The active-list comparison below returns them to their **original positions**.
* The physical version uses a small contraction toward the centre of the cube to convert strictly improved pair separation into room for a larger radius. [GeneralPhysical](lean/Jammed/GeneralPhysical.lean) proves `Physical.localMaximum_iff_subpacking`. For $0\le r<1/2$, a weakly maximizing packing contains a nonempty strictly maximizing subpacking at radius $r$, and conversely. For nonempty families in positive dimension `Physical.strictMaximum_iff` identifies strict maximality with rigidity of the translated family in the same range. The counting proof handles $r=1/2$ separately by the wall inequalities.

## Named contact graph

In the centre-box convention suppose every tight pair or wall at $(W,q,x)$ also occurs at $(U,p,y)$. The walls keep their names. If $W\le U$ and $p\le q$, the reversed displacement $v=x-y$ has the required wall signs. On an active pair, with $D$ denoting the difference between its two entries,
$$
2\langle Dx,Dv\rangle=q-p+\|Dv\|^2.
$$
Consequently `Rigid.eq_of_activeLE` gives $x=y$ as soon as the first packing is rigid. [GeneralContacts](lean/Jammed/GeneralContacts.lean) proves uniqueness of the width at fixed squared separation and uniqueness of the squared separation at fixed positive width for two rigid realizations of one labelled graph. [GeneralGraph](lean/Jammed/GeneralGraph.lean) gives the physical versions `Physical.radius_of_graph` and `Physical.unique_of_graph`. Two weak maxima of positive centre-box width with the same labelled graph have equal radius. If one is strict the positions also coincide.

The remaining graph results are in `Jammed.WallGraph`. The vertices are balls and the $2d$ named walls. Two walls are adjacent exactly when their axes differ. This gives the outer four-cycle in the plane.

* `endomorphism_eq_id` shows that every adjacency-preserving map on the balls fixing the walls is the identity for a feasible rigid packing with $q>0$. In particular no two labellings of the same centre set give the same graph.
* [GeneralRows](lean/Jammed/GeneralRows.lean), `rows_bound`, counts each active pair once using an order on the labels. There are at least $nd+1$ active rows for $n,d>0$. The map of velocities to row rates is injective. With only $nd$ rows it would be onto and could realize all rates equal to one.
* [GeneralSegments](lean/Jammed/GeneralSegments.lean) proves that a point on a contact chord lies within $\sqrt q/2$ of an endpoint and at distance at least $\sqrt{3q}/2$ from every third centre. Chords with distinct endpoints are disjoint, and two incident chords can meet only at their common endpoint.
* [GeneralTriangles](lean/Jammed/GeneralTriangles.lean), `missing_neighbour` and `no_double_triangle`, assumes $W,q>0$. For each neighbour of a ball there is another neighbour nonadjacent to the first one. Otherwise the ball could move directly away from the first neighbour. A degree-three ball is therefore in at most one graph triangle.
* [GeneralProjection](lean/Jammed/GeneralProjection.lean), [GeneralPlane](lean/Jammed/GeneralPlane.lean), [GeneralWallClosure](lean/Jammed/GeneralWallClosure.lean) and [GeneralConnectivity](lean/Jammed/GeneralConnectivity.lean) give `connected_after_deletion`. For $d\ge2$ and $n>0$, any two surviving vertices are joined by a path after deleting at most $d$ vertices. In particular `square_connected_after_deletion` gives the planar three-connectivity test.

Here is the dimension-independent projection argument. If no ball is deleted, each nonempty group closed under ball contacts reaches every wall by the translation test. If some balls are deleted, at most $d-1$ walls are deleted, and the surviving wall graph is connected. Impose $u\cdot x_i=s$ on each deleted ball and $u_a=0$ on each deleted wall of axis $a$. There are at most $d$ homogeneous equations on $d+1$ variables. A nonzero solution has $u\ne0$ since at least one ball was deleted. Suppose a component misses all surviving walls. Reverse the signs of $u,s$ if necessary so its maximum projection on $u$ is at least $s$. At a maximizing ball the velocity $u$ respects all incident wall signs. Rigidity requires a touching ball strictly farther along $u$, which could neither be in this component nor be a deleted ball.

## Exponential upper bound for all sizes together

The wall names remain fixed. Forgetting all ball labels leaves the positive **physical radius and unordered centre set**. Let
$$
C_d=2^{2d+2(2d+3)^d}.
$$
For $d>0$, `Counting.fullUpTo_bound` proves that the family of all such strict maxima with between one and $n$ balls is finite and has size at most $C_d^n$. The same estimate for the number of weakly maximizing **radii** over these populations is `Counting.weakRadii_bound`. Indeed `Counting.weakRadii_eq_image` identifies that set with the radius projection of the strict maxima, using the subpacking result. This equality concerns the union over sizes. A weak maximum for exactly $n$ balls can yield a strict subpacking of smaller size.

For exactly $n>0$, [GeneralCountingFull](lean/Jammed/GeneralCountingFull.lean) gives `Counting.full_bound` and `Counting.full_image_bound`. The latter applies to any further identification, including quotienting by cube symmetries.

1. [GeneralCountingGrid](lean/Jammed/GeneralCountingGrid.lean) assigns each ball the integer key $\lfloor (d+1)x_i/(2r)\rfloor$ coordinatewise. Coincidence of keys would force squared distance at most $d$ in the scaled coordinates, where separation squared is at least $(d+1)^2$. Each contact changes the key by an offset in $[-d-1,d+1]^d\cap\mathbb Z^d$.
2. [GeneralCountingShift](lean/Jammed/GeneralCountingShift.lean) translates keys so a chosen root is at zero and every key is reachable by these bounded offsets. If some keys are unreachable, choose a coordinate and translate the entire unreachable set to put its minimum just beyond the reachable maximum, with the two extreme keys at an allowed offset. The strict coordinate gap preserves injectivity. No actual contact joins the two sets, so all contact offsets are preserved. This increases reachability. Only auxiliary keys move.
3. [GeneralCountingExplore](lean/Jammed/GeneralCountingExplore.lean) and [GeneralCountingCode](lean/Jammed/GeneralCountingCode.lean) use one letter per key. The letter contains two bits per coordinate for walls and two bits per offset for occupancy and contact. From the origin the decoder repeatedly queries an unread occupied neighbour by a fixed choice rule on the records acquired so far. The occupancy mask permits discovery even if the physical contact graph is disconnected. The contact mask recovers the actual graph. Two encodings giving the same word yield the same radius and centre set by the reversed displacement comparison. The decoder uses classical choice and serves a counting proof.
4. [GeneralCountingPad](lean/Jammed/GeneralCountingPad.lean) and [GeneralCounting](lean/Jammed/GeneralCounting.lean) encode shorter words without enlarging the alphabet. The first letter of every represented nonempty word records occupation at offset zero. Reverse the word and pad it with all-false letters. The final nonblank slot now recovers the length.

## Verification boundary

The dimension-dependent bound above is proved directly in Lean with the displayed constant. The sharper planar bound additionally uses a plane embedding of the wall incidences, rooted map enumeration, face insertion and asymptotic estimates. These steps are mathematical arguments in the article. The graph lemmas here verify the geometric restrictions used by those arguments. No map enumeration theorem is assumed by the Lean files. These modules make no claim that the number of weakly maximizing **positions** is finite.
