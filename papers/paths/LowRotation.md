# A rotation on the low intervals and a motion at every coded placement

The row problem has a description in which neither the comparison between consecutive rows nor the list of row fees depends on the sites. Only the two extreme **slot indices** in the height integral depend on them. The description uses a different identification of the ends of the low intervals from the one in the original phase circle. As an application we give a finite, piecewise affine pressure calculation in the site coordinates, an arithmetic restriction on its extreme placements and an explicit direction of convexity at **every** placement of finite limiting price.

## 1. The low intervals

Use an even primitive ordinary seed as in [EvenReturns](EvenReturns.md), $h>4$, and the pressure units of [OrderedPressure](OrderedPressure.md). Put
$$
  s=\sqrt3,\quad l=1+s,\quad d_0=2-s,\quad
  q=b-h,\quad g=q-1,\quad J=2s/(sh-b),\quad a=l-J>0.
$$
Here $g$ is a slot displacement, not a common divisor. We have $1\le q<h$, $0<J<l$, $e=(b+sh)^{-1}$, $hz=p_0+e$, $c-qz=le$ with $hc-qp_0=1$, and $0<z<1$ irrational.

Use **any** ordered site coordinates $0\le S_0\le\cdots\le S_{r-1}\le1/2$ for $r=h/2$, with $S_{-1-i}=-S_i$, $S_{i+h}=1+S_i$. Define $D_{\rm reg}(S)$ by the regular lists of [ImplementRows §1](ImplementRows.md), always using reflected pairs of chains in the two halves. This is a real-table definition even at the endpoints and for uncoded sites. For the realization at a specified finite limiting price we will use only the code lists of that note.

A row at $(i,t)$ has phase $(i+1/2)z+et$ modulo one in the open gap
$$
        A_i=-S_i<t<B_i=l-S_{i-q}.
$$
It is low when $t<B_{i+1}$. Regular orbits avoid endpoints. Use the group
$$
  \mathcal C=(\mathbb Z\times\mathbb R)/
       \langle(h,-1),(g,l)\rangle,\qquad
  \sigma[i,t]=[i+1,t].                                           \tag{1}
$$

**Lemma 1.** The open low intervals, with their endpoints joined by
$$
              (i,B_{i+1})\ \sim\ (i-g,A_{i-g}),
$$
give (1). The first return of the rotation by $z$ to low is $\sigma$, away from the orbits of the ends. Reflection of the **blocks ending in low** is negation in $\mathcal C$. This group consists of $\gcd(h,g)$ circles of the same circumference $(hl+g)/\gcd(h,g)$ in time units.

**Proof.** The first identification $(i+h,t-1)$ is the ordinary lift. For the second one, along $(i+ng,t+nl)$ the numbers $t+nl+S_{i+ng}$ increase by at least $l$. The low representative is the first one with this number positive, since the preceding condition is $t+nl<l-S_{i+ng-g}$. A zero just gives the prescribed common endpoint. For the circle assertion reduce the first coordinate modulo $\gcd(h,g)$ and compute the positive period from the integer relations with first coordinate zero.

From a low representative $(i,t)$ one rotation gives the point of gap $i+1$ at time $t$. If this is high, then $B_{i+2}<t<B_{i+1}$. One more rotation gives the low point $(i+1-g,t-l)$ since
$$
                 -S_{i+1-g}<t-l<-S_{i-g}.
$$
The equality of phases follows from $qz+el=c$, and the upper bound is inside low by monotonicity of $S$ and $g\ge0$. This gives (1) in both cases. A high point in slot $i$ goes in one rotation to the low point $(i-g,t-l)$, by the same calculation. A block therefore consists of a low row alone or a high row and its low successor. They give the same class in (1). The original reflected coordinates are $(g-i,l-t)$, since the phases add to $qz+el$. Reflection interchanges the high row and the low successor of a two-row block with the low successor and the high row of the reflected block, respectively. For a singleton both it and its reflection are low, as its predecessor was low. This proves the reflection rule. $\square$

In particular two full orbits in low meet precisely if their lifts differ in time by an element of $\mathbb Z+l\mathbb Z$. The slot index then gives the remaining shift by $\sigma$. Avoiding all ends and other orbits, including the reflected ones, thus removes only countably many affine hyperplanes from the independent time variables.

## 2. A common table for all placements

Partition the first half into consecutive chains, with equal $S_i$ inside a chain. Several chains may be placed at the same value. In a chain of $m$ columns take a finite sequence of rows $V(j)\in[0,1]^m$, $j\in\mathbb Z$, with constant tails zero before and one after the sequence. Require
$$
            V_i(j)\le V_i(j+1),\qquad
            V_i(j)\le V_{i+1}(j+1)\quad(i<m),                   \tag{2}
$$
where the first inequality applies to all columns. On the second half reverse the order of rows and columns, complementing the entries. Number the rows so reflection sends $j$ to $-j$. Numbering can be translated independently on each first-half chain with the compensating change in starting point.

For a starting class $[v,t]$ put row $j$ at $\sigma^j[v,t]$ with fee
$$
       f_j=\frac12\left(\sum_{i=0}^m (V_{i+1}(j)-V_i(j))^2-1\right),
                  \qquad V_0=0,\quad V_{m+1}=1 .
$$
Use the reflected class $[-v,-t]$ and equal reflected fees. Put each fee on **all** the lifts
$$
                  (v+j+nh+mg,\ t-n+ml),\qquad n,m\in\mathbb Z,   \tag{3}
$$
where $m$ in (3) is just a summation index. Write $f_i(\tau)$ for the sum of fees at a given slot and time, zero if absent.

Let $p(x)=\max\{i:S_i\le x\}$. Define for integers $P\le R$ the number
$$
        G_x(P,R)=
            \min_{\iota}\ \sum_{-x<\tau<J-x} f_{\iota(\tau)}(\tau) ,
                                                                    \tag{4}
$$
where one assigns the distinct times in slots $[P,R]$ nondecreasingly to those slots. In any bounded range of slots and times (3) is a finite list for finite profiles, by the nonzero determinant $hl+g$. Identical times are grouped. Approaching an additional equality of times one may keep their **previous order**, taking the limit from the chosen side. One can always use a common larger list of times with missing fees set to zero, since assignments extend over such times.

**Theorem 2.** There is a fixed $R_0$ depending on the seed only such that
$$
   D_{\rm reg}(S)=
       \max_{\text{compatible partitions}}\ \sup_{V,[v,t]}
        \int_0^1 G_x\big(p(x)+1,p(x+a)+q\big)\,dx .               \tag{5}
$$
Use (2) with the possibly nonconstant rows in $[-R_0,R_0]$ and distinct orbits avoiding ends as in §1. The same formula holds using the limits of the resulting tables from their specified sides. In particular the arrays in (3)–(4) for any fixed data are **independent of $S$**. A placement change preserving the chains changes the integral only through the two arguments of $G_x$.

**Proof.** For any regular finite list group the rows into the blocks of Lemma 1. In each block select a row of maximum fee and copy it to the entire block, and reflect the choice. This is [ShiftChains §1](ShiftChains.md). Indeed the comparisons across a low link hold between the last entry on the earlier block and the first on the later one. The selected entries retain the inequalities by monotonicity. Within a block there is no cross-column comparison, so the replacement is admissible. It does not lower any charge at a fixed assignment, so cannot lower pressure. The resulting rules are exactly (2), with the converse by putting the same vector on every original row of that block. Reflection of the vectors has the specified form, by reversing the offset indices with a translation and using Lemma 1.

For every active slot $p(x)+1\le i\le p(x+a)+q$ and $-x<\tau<J-x$, one has
$$
                   -S_i<\tau<l-S_{i-q}.
$$
Thus a lift of (3) counted there is inside its original gap. If low it is the unique low representative up to ordinary lift. If high its next rotation gives the low representative, so it is exactly the preceding high row of the same block. Conversely these are all the original rows in the rectangle. All occurrences are used, including when the rectangle sees different ordinary lifts of a row. This gives (4) with precisely the signed costs of OrderedPressure. The angle of a block list can be read back by taking any one of the low representatives and choosing the original orbit and numbering accordingly. The lengths of the two reflected blocks agree, so choose the reflected numbering by the original reflection. In particular, disjointness of block orbits implies disjointness of the original orbits.

By [FiniteProfiles Theorem 2](FiniteProfiles.md) one can first restrict to bounded original profiles, with changes of partition allowed. That argument uses just the gap bounds, ordering, reflection and the rotation, and keeps each new chain in an old constant site block. It applies unchanged for the present real site lists. Block selection enlarges the original nonconstant interval by at most one on each side, and block numbering with bounded support follows. Conversely a bounded block list only needs bounded original support. This proves (5). An orbit hitting an endpoint after a change of sites can be perturbed by an arbitrarily small amount, retaining the previous order in (3) for the finitely many relevant times, since distinct orbits have no time ties. Within one orbit ties in (3) are identities. The cost integral then converges by ignoring the finitely many height events. The same argument by taking limits applies to the specified one-sided versions. $\square$

For example one can move an entire collection of angles and laws from one site list to another **without changing** any $V(j)$, even across many changes in which rows are preceded by high. This is a comparison of pressures. The original mean offsets used for the physical price need not be the same after changing blocks.

### Variation in the two end indices

For a fixed common list in (4) and $P\le P'\le R\le R'$ one has
$$
      G_x(P',R')-G_x(P,R')\le G_x(P',R)-G_x(P,R).                \tag{6}
$$
Take assignments attaining $G_x(P',R),G_x(P,R')$. Their pointwise minimum and maximum give assignments for $G_x(P,R),G_x(P',R')$, preserving the sum of costs. This works for signed fees and at ties.

For a fixed partition and support bound use (5) with that partition alone. Its value is Lipschitz in the site list on the whole closed set of compatible sites. Indeed using the same block lists, (4) is uniformly bounded by the finite support and bounded lifts, and the two index pairs can differ only on height intervals of total length at most $2\sum_{0\le i<h}|S_i-S_i'|$ per period. Use the perturbation above in both directions. The maximum over partitions is Lipschitz on each stratum of fixed equalities among the sites of the half list. At an additional equality it can also use the newly allowed chains.

At an isolated site event $S_i$ without coincident slot or time events at $S_i,S_i-a$, the marginal coefficient of moving this one site and its period translates in the integral, before restricting to reflected motions, is
$$
 \begin{split}
 &G_{S_i-a}(p(S_i-a)+1,i+q-1)-G_{S_i-a}(p(S_i-a)+1,i+q)\\
 &\hspace{12mm}{}-G_{S_i}(i+1,p(S_i+a)+q)+G_{S_i}(i,p(S_i+a)+q).
 \end{split}                                                      \tag{7}
$$
Here the $p$ in the unchanged arguments is locally constant. This follows by the two changed height lengths. If moving in a specified direction at a tie one can first sort all the event times on that side.

## 3. Joint vertices

Put $\Lambda=\mathbb Z+\mathbb Zs=\mathbb Z+\mathbb Zl$. We use closed order regions with a specified side, as in (4). In particular their values at coincidences are the limits from that side.

**Theorem 3.** On the site domain the regular pressure is piecewise affine on a finite polyhedral stratification, with real algebraic coefficients. Its maximum over all real placements is achieved, in the sense of (5), at data satisfying
$$
                      2S_i,\ 2t_c\ \in\ \Lambda                 \tag{8}
$$
for every site and every initial block time. The maximum equals the supremum of $D_{\rm reg}$ over coded placements. Thus for any **fixed positive** $d$ below this maximum there is a fixed finite price at which strict packings at $t(d)$ exist along the whole sufficiently large tail of the orbit.

**Proof.** Use the finitely many partitions and the support bound of (5). Fix integers $0\le v_c<h$ and choose a low representative for each initial class, with $A_{v_c}<t_c<B_{v_c+1}$. The coordinates $S_i$ of the first half and the $t_c$ are now bounded. For the other rows use (3) and reflection, listing just a fixed bounded range of lifts. Include everything that can occur in the original gaps of a period, everything in the rectangles of (4) for $0\le x\le1$, and all relevant translates for the common subdivision of [OrderedPressure §3](OrderedPressure.md). This is finite by (3) and the bounded gap lengths. The latter subdivision uses ordinary integer translates of row times and of $A_i,B_i$. In comparing them one needs only bounded relative translates, since their starting representatives are bounded.

Separate by the order of these times, including the gap ends and their translates, recording equalities. Include site ordering, endpoint and partition constraints. Take the closures of the resulting nonempty regions meeting the regularity conditions. Here it suffices to use the regions without extra equalities involving an angle. At any fixed $S$ regular angles can be approximated by such angles, since a nonidentity equality of row times between different orbits, or a row at an end, is already excluded. Extra cuts in the subdivision, if used, can be chosen at integers. Each retained closure is a compact polytope. All its defining relations are comparisons with linear parts of the forms
$$
           \pm u,\qquad \pm 2u,\qquad \pm u\pm v,                 \tag{9}
$$
with constants in $\Lambda$, writing the endpoint constraint as $2S_{r-1}\le1$. Here $u,v$ denote individual site or angle variables. This list uses the **time order**. It needs neither $a$ nor $J$ as an offset.

For a fixed row law the integral on a region is convex jointly in sites and angles. Indeed the original list of rows and their block memberships are fixed in the interior, since each membership is read off by comparison to the gap ends. In OrderedPressure Proposition 2 all the constraints on the corrective primitive are then fixed, and its linear objective is affine in the coordinates for each feasible primitive. This gives convexity. There is a continuous extension from this region, by (4) with ties at the limit kept in the previous order. In detail, outside the finitely many limiting height events the two end indices, the membership of all times in the open time window and their specified order are eventually constant. The costs are uniformly bounded. This argument works jointly with convergence of the row laws. It also shows the extension remains realizable as a limit at the **fixed limiting sites**. In (3) take the approaching angles, perturbing them generically by arbitrarily small amounts to avoid these sites, and keep the order of all the finitely many relevant row times. The block representatives may change. The list (3) does not need a low starting representative, and the two end indices converge almost everywhere just as before. This proves that no extra values are introduced by using closed regions, even on strata with additional site equalities.

Maximizing over the compact polytope (2) preserves convexity and continuity on each such closed region. It gives a finite piecewise affine function there. To see this, now refine by the order of the **height events** $S_i,S_i-a,-\tau,J-\tau,0,1$. Each height length is affine and nonnegative. Its cost is a minimum of finitely many sums of squares of affine forms in the law plus constants, by (4). [CutValues Theorem 1](CutValues.md) gives a fixed finite list of attainable cost vectors sufficient for every such weighting. All the data are real algebraic. The extra refinement used for this calculation does not restrict the domain of convexity.

For fixed sites the maximum on each angle fiber is attained at a vertex of the fiber. Each candidate is affine in the sites on a polyhedral domain by solving a full rank system of active equations. Taking finitely many maxima gives the asserted stratification. For the joint maximum one can take a vertex of a whole original order region. In its active equations each two-variable edge gives $u=\pm v+\xi$ with $\xi\in\Lambda$. In each connected component, some single-variable equation or a cycle with sign product $-1$ must fix a variable, since otherwise there is a common nonzero direction preserving every equation of the component. In either case the double of each variable belongs to $\Lambda$, proving (8).

The code set of [DigitPrices](DigitPrices.md) is dense in $(0,1)$. Approach the maximizing site list by ordered coded lists preserving every equality inside the chosen partition. Use the fixed-partition continuity in §2. The strict realization now follows from [ImplementRows Theorem 1](ImplementRows.md) at a single sufficiently good coded list. $\square$

This is a statement about regular pressure and a lower construction. In applying an upper bound to global optimizers it matters whether the limiting conjugate orbits can be separated. No separation assumption is supplied here.

## 4. A common direction at finite price

For each coded first-half list write
$$
 \begin{gathered}
  x_i=2S_i=\{R+j_i d_0\}=R+A_i^0+B_i^0s,\qquad
  R=(s-1)/2,\qquad A_i^0,B_i^0\in\mathbb Z,\quad B_i^0=-j_i,\\
  \epsilon_i=(-1)^{j_i},\qquad
  \kappa_i=(A_i^0+B_i^0)\bmod 2,\qquad H=1+\max |j_i|.
 \end{gathered}
$$
In particular **no** coded site satisfies (8).

**Theorem 4.** There is a constant $c>0$ depending only on the seed such that
$$
     x_i(w)=x_i+\epsilon_i w_{\kappa_i},\qquad
                |w_0|,|w_1|\le c/H                               \tag{10}
$$
defines ordered placements with the same equalities, and $D_{\rm reg}(S(w))$ is convex and piecewise affine on this box. In particular
$$
 D_{\rm reg}(S(w))+D_{\rm reg}(S(-w))\ \ge\ 2D_{\rm reg}(S).        \tag{11}
$$
Each maximizing fiber vertex at the center can be followed on the whole box using angle increments $0$ or $\pm w_\kappa/2$ and the same laws and side of approach. If the center is a local maximum in the real site domain, each such maximizing choice has constant pressure throughout the box. If the center is a global maximum, $D_{\rm reg}$ itself is constant there.

**Proof.** In any active graph (9) at a coded placement a component containing a site cannot be pinned by a one-variable equation or a negative cycle. Either would give $2S_i\in\Lambda$. If two of its sites are related by $S_i-S_j\in\Lambda$, then $(A_i^0,B_i^0)$ and $(A_j^0,B_j^0)$ agree modulo two. For $S_i+S_j\in\Lambda$ they differ in **both** parities, since $2R=s-1$. Thus the sites in that component have one $\kappa$, and their prescribed motions in (10) obey precisely the signs required by every active relation. Propagate these motions along the edges to the angles. Components without sites can be held fixed. Equal sites in particular move together.

For uniformity, take **all** bases of the angle fibers in §3, meaning square nonsingular systems in the angles drawn from (9), before testing any of the feasibility inequalities. Their solutions are affine functions of the sites with fixed rational linear coefficients and constants in $\mathbb Q(s)$. In the graph of each basis, including the sites as given data, each angle is either pinned independently or determined by the signed displacement of a single site. This follows also by solving along a spanning tree, since the angles must be unique for arbitrary site input. Include all further comparisons holding with equality at the coded input. The preceding parity argument still applies, even to a candidate that violates other comparisons. Thus every zero slack remains zero along (10).

Each other slack at the center is $(m+ns)/D_0$ for a fixed common positive denominator $D_0$ and integers with $|m|+|n|\le C H$. Since $|m^2-3n^2|\ge1$, its absolute value is at least $c_0/H$. All the slopes are uniformly bounded on the finite list. Decrease $c$ so that no such slack changes sign. Include the bare site comparisons in this argument. Thus exactly the same fiber candidates are available throughout (10). Every nonempty compact fiber has a vertex, so this also covers any potential new region. For each candidate the pressure along it is convex by §3, including one-sided boundary tables and for each fixed admissible law. The maximum over the common list is convex, proving (11). For the assertion on **fixed** maximizing choices at local maxima we check the additional height events.

After substitution of the basis solutions include the height comparisons from §3. Here $J$ and $a$ are in $\mathbb Q(s)$, so all **nonzero** slacks retain sign after decreasing the same seed constant. Zero slacks at the center need not persist, but along each ray their order is fixed for positive radius. The value for each law at each basis is affine on every such ray up to the box boundary, by the height formula. For a maximizing law at a central vertex, both opposite rays must therefore stay constant by convexity and local maximality. At a global maximum (11) gives constancy of the maximum itself. $\square$

The center $S_*$ for $4\mid h$ has codes $R$ and $1-R=R+d_0$. Their respective classes are $\kappa=0$ and $\kappa=1$, since $(A_i^0,B_i^0)=(0,0),(2,-1)$. Thus (10) allows the two site values to move **independently**.

### A price calculation

Let $I$ consist of one nonempty parity class in (10), or both. For each sufficiently large **fixed** integer $m$ one can move
$$
                  x_i\longmapsto x_i\pm\epsilon_i d_0^m
                         \qquad(i\in I)                           \tag{12}
$$
with the same overall choice of sign and with all other sites fixed. Both lists are coded. At least one has pressure at least $D_{\rm reg}(S)$, and the minimum phase prices of both satisfy
$$
           E(S_{\rm new})-E(S)=|I|\sqrt3/6+O_S(d_0^m).            \tag{13}
$$
In fact $d_0^m\in\Lambda$, and (11) applies. For (13) use [DigitPrices (2)](DigitPrices.md). Take an index beyond all nonzero digits of the initial lists. Up to this fixed index the greedy decisions are unchanged for large $m$, since equality at a digit boundary would give a zero tail of **remainders** in place of the eventual fixed remainder $R$. Beyond this index the new remainder at step $j<m$ is $R\pm\epsilon_i d_0^{m-j}$. These values are strictly between zero and one, since $0<R-d_0<R+d_0<1$. The digit at $m-1$ changes by $\pm\epsilon_i$ and the remainder at $m$ is again $R$. This verifies the recursion. The new diagonal term in the quadratic form of DigitPrices is one, the cross terms with the fixed prefix are $O_S(d_0^m)$, and the remaining polynomial terms change by $O_S(d_0^m)$. Summation gives (13).

In particular for each such $m$ and any $0<d<D_{\rm reg}(S)$, (12) for at least one sign gives strict packings at $t(d)$ with limiting loss given by (13) plus $E(S)$. This uses the order of limits in ImplementRows, first fixing the coded list and pressure target and then taking the grid to infinity. The price increment need not tend to zero as the motion tends to zero. These comparisons alone give no true jump.

### Exact checks

Run
~~~sh
python3 -B scripts/peak_paths/low_rotation.py
~~~
The script performs a finite regression in $\mathbb Q(\sqrt3)$, with integer fees in the assignment tests. It checks the two parity classes on 29,282 signed pairs of 121 codes, both appended digits per code, 3,840 adjacent inequalities of (6), and 168 successive blocks on six tables. It compares the original orbit, including reflected one- and two-row blocks, with the enumeration of all lifts in (3) on the sampled rectangles. There are four double blocks and 439 retained occurrences. The general assertions follow from the proofs above.
