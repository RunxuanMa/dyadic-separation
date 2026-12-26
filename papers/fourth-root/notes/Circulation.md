# A graph obstruction independent of the number of contact angles

Let $G_0$ be a connected component of the maximal positive stress support in the square at a spacing $s<1/2$. Consider the edges in $G_0$ only. Extra contacts outside the support are permitted. Suppose that

1. each interior vertex has either a pair of opposite rays, three noncollinear rays, or two complete opposite pairs,
2. each noncorner boundary vertex has two rays, and
3. every edge at a corner is oblique and there is no other supported direction with the same absolute projections as that edge.

Then no residual stress supported in $G_0$ can use both axes. Combined with the axial obstruction, this excludes a residual stress in $G_0$ on the right trace.

## Proof

Choose a stress positive throughout $G_0$ and write $\lambda_e$ for its edge weights. Split each four-ray vertex into two through vertices, one per opposite pair. Split each corner into one leaf per incident ray. Keep all the original edges. The resulting abstract graph has degree one, two or three at each vertex.

In this graph, any nonnegative equilibrium stress containing an edge must contain the edge's entire connected component. At a through vertex the two weights match. At a three-ray vertex a positive dependence is unique up to scale and has full support. At a noncorner wall vertex the tangential components are of opposite signs, so either both weights are positive or both vanish. To justify the last claim, if one tangential component were zero, so would the other, impossible for two distinct inward unit rays. These observations also apply to the pair part of a residual stress.

A cycle of this graph gives a velocity in the common kernel of all maximal support rows. Orient the cycle and prescribe at both endpoints the scalar projection along each oriented edge $e$ of the cycle to be $1/\lambda_e$. Prescribe zero projection on every other edge. At a through vertex these projections match, and at a split crossing the two line directions are independent. At a trivalent vertex let $u_e$ be the unit rays pointing out of the vertex. The local map $v\mapsto (u_e\cdot v)_e$ has rank two. Its only compatibility equation is that the weighted sum with weights $\lambda_e$ vanishes, which holds because the cycle has one incoming and one outgoing edge. At a noncorner wall the local map from the tangent line has rank one and the same compatibility equation on its two projections. At a corner all prescribed projections vanish and we take zero velocity. Set velocities outside $G_0$ to zero. Unsupported inequalities need not hold for this vector, since the common kernel of the supported rows is the linear span of the first cone.

A residual stress component using both axes has zero velocities throughout on this common kernel, by equality along retained pairs and the two wall normals. It therefore cannot contain any cycle in the split graph. Select one connected component of the split graph used by this residual stress. It is a finite tree containing an edge. Its leaves are at corners.

In units of the contact length, the side is $L>2$. After reflecting the square, a leaf edge joins $(0,0)$ to $(a,b)$ with $a,b>0$ and $a^2+b^2=1$. This neighbor is interior. A single through pair there would admit a transverse motion supported on this one point in the common kernel, contradicting its fixed velocity. If there are two through pairs, the other direction $(c,d)$ gives both neighbors $(a,b)\pm(c,d)$. Hence $|c|\le a$ and $|d|\le b$, with equality for both since the lengths are one. This contradicts hypothesis 3. Thus the first neighbor of every leaf must be trivalent. Different leaves have distinct first neighbors, since distinct corners are more than two contact lengths apart and two edges from one corner have distinct endpoints. But a tree with degrees one, two and three has exactly two fewer trivalent vertices than leaves. This contradiction proves the claim.

## A consequence for triples of directions

Suppose all edges in $G_0$ are oblique and use exactly three unoriented directions, with no reflected pair. Arrange their angles on a circle of circumference $180^\circ$. If two consecutive gaps are strictly below $60^\circ$, the preceding hypotheses hold.

Indeed a noncorner wall cannot have three rays. Their directions would lie in the inward semicircle and the two successive gaps would both need to be at least $60^\circ$ by unit clearance. A four-ray interior vertex must have an opposite pair. Unless the other two form their own opposite pair, they would represent the two other line directions, each making an acute or right angle of at least $60^\circ$ with the first line. This is impossible because every line has at least one gap below $60^\circ$ to another. The same argument excludes five or six rays. The remaining cases are precisely the interior vertices in hypothesis 1, by equilibrium. The reflected-pair restriction at corners holds by assumption.

## A cycle bound with unrestricted vertices and directions

The argument gives a local test even without hypotheses 1–3 or the spacing bound. Splitting independent interior crossings and corner leaves as above is permitted. Let $F$ be any subgraph consisting of supported edges whose endpoint velocities vanish on the common kernel, in particular any subset of a residual stress component using both axes. Take just the vertices incident to $F$. At each such vertex $i$, let $d_i$ count its incident edges in $F$. Allow local velocities which annihilate the supported walls and the projections along all supported edges outside $F$. Let $r_i$ be the rank of their map to projections along the $d_i$ incident edges in $F$. At split crossings one treats each line independently. At a split corner with two incident nonparallel edges both wall reactions are positive and the velocity is fixed. A corner with one edge has its projection fixed by equilibrium alone.

Write $c(F)$ for the component count and $\beta(F)=|E(F)|-|V(F)|+c(F)$. Then

$$
\beta(F)\ \le\ \sum_{i\in V(F)}(d_i-r_i-1).
$$

To prove this, orient the edges of $F$ and give each a scalar projection variable multiplied by its positive stress weight. At vertex $i$ local compatibility requires $d_i-r_i$ independent homogeneous equations on the incident variables. One equation is conservation of the signed projections, by the positive stress at that vertex with projections on the other edges zero. These conservation equations have at least one dependence per connected component. Hence the global rank is at most $\sum_i(d_i-r_i)-c(F)$. Every solution gives actual kernel velocities: choose local preimages at the vertices, combine the independent line projections at split crossings, and use zero at every other vertex. The assumed vanishing forces every variable to be zero. The rank is thus $|E(F)|$, yielding the claimed inequality.

For an ordinary interior trivalent vertex, a straight through vertex, a two-ray noncorner wall turn, or a split leaf, the summand vanishes. In particular a cycle consisting entirely of such vertices is impossible, even when more complex vertices are present elsewhere.
