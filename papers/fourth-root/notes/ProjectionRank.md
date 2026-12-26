# A rank obstruction with no restriction on contact angles

Use the notation of *Two obstructions to a fourth root in the square*. Let $G_0$ be a connected component of the maximal stress support using both pairs of opposite walls. Let $H$ be a connected component of a residual stress in $G_0$, also using both pairs of opposite walls. We require no optimality hypothesis.

Group the pair edges of $G_0$ by their vector of absolute projections $(a,b)=(|x_i-x_j|,|y_i-y_j|)$ and let $d$ be the number of types. Let $p,q$ be the dimensions over $\mathbb Q$ of the spans of the horizontal and vertical projections. Write $p_H,q_H$ for the corresponding ranks on $H$. Aggregate a nonnegative stress on $G_0$ by adding its pair weights within each type and omitting the wall weights. Use pair rows $(X_i-X_j)\cdot(v_i-v_j)$ without row-dependent rescaling. Let $k$ be the dimension over $\mathbb R$ of the span of all such aggregate vectors.

**Theorem.** With these definitions,

$$
p_H+q_H+\max\{p-p_H,q-q_H\}+k\ \le\ d+2.
$$

In particular $p_H+q_H\le d+1$. If any type of $G_0$ is missing from $H$, then $k\ge2$, so $p_H+q_H\le d$.

**Proof.** Denote the projection spaces of $G_0$ by $U,V$. Each contains the side length $L$, by summing along a spanning path in $H$. Every site coordinate in $G_0$ belongs to the corresponding projection space, by summing from a wall incidence. Take $\mathbb Q$-linear maps $f:U\to\mathbb R$ and $g:V\to\mathbb R$ with $f(L)=g(L)=0$. This is a real vector space $W$ of dimension $p+q-2$. Associate the velocities $(f(x_i),g(y_i))$ on $G_0$ and zero elsewhere. All supported wall rows vanish. A supported pair row has value $a f(a)+b g(b)$, independent of the signs in its difference vector. Thus the type values define a linear map $T:W\to\mathbb R^d$.

Every aggregate vector annihilates $\operatorname{im} T$, by the stress equations. Hence $\operatorname{rank} T\le d-k$. On the other hand let $W_H$ be the subspace on which $f,g$ vanish on the projection spaces of $H$. If $T(f,g)=0$, the associated velocity lies in the common kernel of the maximal support. The linear span lemma implies equality of velocities on each retained pair, so $f,g$ vanish on the projections of $H$. Therefore $\ker T\subset W_H$ and

$$
\operatorname{rank}T
=p_H+q_H-2+\operatorname{rank}(T|_{W_H}).
$$

The restriction is injective on the part with $g=0$, since $a f(a)=0$ for each generator forces $f=0$. The same holds on the part with $f=0$. Its rank is at least the larger of $p-p_H$ and $q-q_H$, proving the inequality. A positive stress on $G_0$ has all type totals positive. If $H$ omits a type, its own stress gives a nonproportional aggregate, proving the final assertion.

## A stronger count for direction sets with no integral relations

Choose one unit step vector $e_j$ oriented arbitrarily along each distinct unoriented line of the contacts of $G_0$, with length equal to the common spacing. Suppose the $e_j$ are linearly independent over $\mathbb Q$ as vectors in $\mathbb R^2$. This hypothesis refers to rational coefficients. With one vertex chosen as base, every vertex has a unique integer address $z=(z_1,\ldots,z_m)$ with position $X_0+\sum_j z_j e_j$. Each edge changes exactly one address by one unit. Put $R_j=\max_{H} z_j-\min_H z_j$ and let $B$ be the number of supported wall rows of $G_0$, counting the two incidences at a corner separately.

Then

$$
B\ \ge\ 3+\sum_j R_j .
$$

Indeed assign an arbitrary common translation together with an arbitrary increment perpendicular to $e_j$ for every unit interval between the extreme $j$-addresses of $H$, extended by zero outside that range. At each site add the increments accumulated to its address in each coordinate, starting from the corresponding minimum. This gives $2+\sum_j R_j$ parameters preserving the projections of every supported edge. If all supported wall velocities vanish, all of $H$ must be fixed. Every address interval is traversed by an edge of $H$ by connectedness, so every increment is zero, and so is the translation. Hence the map to the $B$ wall velocities is injective. A positive stress on $G_0$ gives a nonzero dependence among these wall values, proving the count.

These two inequalities are necessary tests. Neither one establishes a bound on the unrestricted global exponent.
