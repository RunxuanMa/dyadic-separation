# Exponential decay away from a finite lattice alteration

Consider the unit triangular lattice
$$
 \Lambda=\{i e_1+j e_2:i,j\in\mathbb Z\},\qquad
 e_1=(1,0),\quad e_2=(1/2,\sqrt3/2),\quad e_3=e_2-e_1.
$$
Write $h(i e_1+j e_2)=\max(|i|,|j|,|i+j|)$, using the same norm on the plane. This is the graph radius on the lattice.

**Theorem.** Suppose outside some finite set of lattice vertices there is a vector field $u_x\in\mathbb R^2$ with
$$
   \sum |u_x|^2<\infty,\qquad
   |(y+u_y)-(x+u_x)|\ge1
              \quad\text{for nearest neighbors in its domain}.
$$
Then for constants $c,C>0$ depending on the field,
$$
                      \sum_{h(x)>R}|u_x|^2\le C e^{-cR}.           \tag{1}
$$
The power one of the radius in the exponent cannot be increased. There is a full-plane packing obtained from the lattice by omitting two sites and using square-summable displacements, with strictly greater than unit distances between every pair, for which the sum in (1) is at least $e^{-C'R}$ for all sufficiently large $R$.

Thus the square-summable tails permitted in the local problems of [VacancyLocation](../square/VacancyLocation.md) and [VacancyDegrees](../square/VacancyDegrees.md) have a quantitative restriction even without stationarity or optimality. This does not prove that a one-vacancy tail must vanish. We use a discrete projection argument on full lines, followed by a symmetric-gradient estimate on the outside of a selected hexagon.

## 1. Projections on lines

Take integers $R$ large enough that all missing labels are in $h<R$. Write
$$
 A_R=\sum_{h(x)>R}|u_x|^2,\qquad
 E_R=\sum_{\{x,y\}:h(x),h(y)>R,\ |x-y|=1}|u_y-u_x|^2 .
$$
Then $E_R\le12 A_R$. A line in one of the three lattice directions has fixed index $j,i$ or $i+j$, respectively. A line whose index has absolute value greater than $R$ lies entirely outside the hexagon. Let $b_l$ be the sum of the squared differences along such a line $l$ of direction $e$. The scalar projection $p_x=e\cdot u_x$ satisfies
$$
           p_{x+e}-p_x\ge -|u_{x+e}-u_x|^2/2 .                     \tag{2}
$$
Since it tends to zero at both ends, $|p_x|\le b_l/2$, by summing from one end and towards the other. The sum of all these $b_l$ in all three directions is at most $E_R$.

If $h(x)>2R$, at least two of the three line indices have absolute value greater than $R$. The two corresponding projections control the vector, giving
$$
          \sup_{h(x)>2R}|u_x|\le C E_R,\qquad
                         A_{2R}\le C(R+1)E_R^2 .                  \tag{3}
$$
For the second assertion first take vertices with all three indices outside. The square of the second smallest line bound controls $|u_x|^2$ up to a constant, and is at most the sum of the three pair products. Summing costs $O(E_R^2)$ since two nonparallel lines meet at most once. For vertices with exactly two available lines use instead the sum of their squares. On each available line the third index can be in $[-R,R]$ at at most $2(2R+1)$ vertices, allowing either other family. This gives the stated factor. The second bound in (3) can be iterated once the tail is below a constant times $1/R$.

## 2. Getting below the iteration threshold

There is a radius $r$ between $2R+1$ and $3R$ for which
$$
                       \sum_{h(x)=r}|u_x|\le C\sqrt{A_R}.          \tag{4}
$$
Indeed average over these $R$ rings and use Cauchy–Schwarz on $O(R^2)$ sites. Take also integers $L\to\infty$ with $\sum_{h(x)=L}|u_x|\to0$ by the same argument farther out.

On the closed hexagonal annulus $r\le h\le L$ interpolate the displacements by affine maps on the original elementary triangles. In each of the three directions sum the absolute projected changes over the lattice edges in the annulus. Each negative change is charged to half of its squared vector change by (2). The signed sums telescope on each connected interval of collinear edges and the endpoints are on the boundary rings, with bounded multiplicity. Consequently
$$
       \int_{r\le h\le L}|\operatorname{sym}\nabla u|
        \le C\left(E_R+\sum_{h(x)=r,L}|u_x|\right).               \tag{5}
$$
Here the last sum denotes both rings. Indeed the three projected changes in a triangle are the values of the symmetric form on the unit edge directions and determine it linearly. Also $\sup|\nabla u|\le C E_R$ throughout the annulus by (3).

Write $u=(U,V)$. The elementary identity
$$
   |\nabla u|^2=(U_x-V_y)^2+(U_y+V_x)^2+2\det\nabla u
$$
uses the Frobenius norm. The determinant integral is the oriented boundary integral of $U\,dV$, by cancellation on internal edges. Its magnitude is at most $C E_R$ times the sum of $|u|$ on the boundary rings, since each difference along a boundary edge is bounded by $C E_R$. Multiplying (5) by the derivative supremum to bound the first two square terms, and sending $L$ to infinity along the selected sequence, gives
$$
               E_{3R}\le C E_R\big(E_R+\sqrt{A_R}\big).            \tag{6}
$$
In passing from the integral to the edge sum use the fixed triangle areas and the bound of each edge difference by the affine gradient. In particular $E_{3R}\le E_R/9$ for all sufficiently large $R$, so $E_R=O(R^{-2})$ by monotonicity between successive triples. Hence $A_R=O(R^{-3})$ by (3).

## 3. Doubling the radius

By (3) and $E_R\le12 A_R$ there is an absolute $K$ such that $B_R=K R A_R$ satisfies $B_{2R}\le B_R^2$ for all large $R$. Start where $B_{R_0}\le1/2$, using §2. Thus $B_{2^j R_0}\le2^{-2^j}$, and monotonicity of $A_R$ between doubling radii proves (1).

For sharpness keep all the moves in [TwoVacancies, Lemma 1](TwoVacancies.md) on each successive triangle, with the same two omitted labels. New moves are assigned only to previously unchanged labels. The triangles exhaust the plane. The sum of the lengths of all moves is at most $1/10$, so the squared sum is finite. Each pair has final distance greater than one by applying the finite construction after both labels have received their last, and only, move. In a wing added to a triangle of side $L=2^j$, the move at the new apex has length at least $2^{-30L}/20$. Its distance from the common centroid is $2L/\sqrt3$. For each large $R$ take the first dyadic $L\ge2R$. This gives a term of squared size at least $e^{-C'R}$ beyond the radius $R$, proving sharpness. $\square$

The example has no active contacts. In particular it is not a local maximizer of the sum of distances in a finite square with all these interior positions free. It proves sharpness for the geometric decay statement. The constant $c$ in (1) depends on the tail and need not reach the specific rate required by the replacement in TwoVacancies. Exponential decay alone therefore does not give that replacement for an arbitrary infinite alteration.
