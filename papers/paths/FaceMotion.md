# Physical motion along maximizing angular faces

The angles in [CutValues (11)](CutValues.md) need not be near isolated points. Here we keep all the directions of a positive-dimensional face. In each physical band the pressure maximized over row laws is an affine function of the **integer translations**, up to $O(1/N)$, after a subpower splitting. A second, finer splitting gives a power saving on the amount by which that maximum can exceed the required pressure. The latter comparison goes from a new, cheaper center tuple to a strictly feasible packing.

## 1. Statement

Take the hypotheses and both traces of [PellComparison §1](PellComparison.md), in particular the range $\eta/\log k\le L\le c/\log k$ of normalized losses and
$$
          W=\sqrt{k/\log k},\qquad \rho=W/k,\qquad
          d=\Gamma(t)/(Ge),\qquad E'=N e'=hZ-p_0N .
$$
Use the finite laws, sites $S^k$ and independent angles $y^k$ as in [PricedRows](PricedRows.md), allowing the refinement of [PairedTests](PairedTests.md). Denote by $V_k=V(S^k,y^k)$ the **maximum** over the polytope of laws of this partition and radius. This uses the full finite support allowed by the radius, without a price constraint. Denote by $D_k(u)$ the value at the particular laws supplied by the upper estimate. Use fixed bounds and large fixed break margins as justified in PellComparison §3.

**Theorem 1.** The data can be divided into $\exp(O(\sqrt{\log k}))$ groups. In a group the first centers of the independent chains are a fixed reference plus integer shifts $p=(p_j)$ of size $O(W)$, and
$$
                  V_k=V_0+\frac{\beta\cdot p}{E'}+O(1/N).        \tag{1}
$$
Here $V_0$ can depend on the grid and group, but $\beta$ belongs to a **fixed finite list of algebraic vectors**. The possible shifts satisfy a fixed system of signed equalities $p_i=\pm p_j$ and pins $p_i=0$ in each group. The angular part of (1) is constant to $O(1/N)$ even on components with a free translation.

There is $\xi>0$ depending on the fixed seed and finite data such that, except on intervals of $L$ of total length $O(W^{-\xi}/\log k)$, one has
$$
                       V_k-d\le C\,W^{1-\xi}/N .                 \tag{2}
$$
The exceptional intervals can be chosen for **all** the data at once. In particular, at the remaining points any upper estimate $d\le D_k(u)+E$ gives
$$
                   0\le V_k-D_k(u)\le E+C W^{1-\xi}/N .          \tag{3}
$$
In (2) one can replace the right side by $C/N$ in a group where $\beta$ vanishes on the space given by its signed equalities and pins. There is a directional version below.

Neither (1) nor (2) assumes the absence of coincident limiting orbits. The estimate (2) is one-sided. It will be used at points where large positive $d-D_k(u)$ is either controlled by paired sampling or imposes extra arithmetic conditions.

## 2. Supporting affine functions on an order region

Work in bounded lifts as in PellComparison §3. Start with the order of the time marks and gap endpoints used for [OrderedPressure (6)](OrderedPressure.md), slot memberships and long comparisons. We call this the time order. Do **not** yet impose the finer order of the integration events in height. The time order with a fixed partition specifies a convex polyhedral region in $(S,y)$, using the affine symmetries throughout. Use its relative interior, retaining forced equalities. Artificial bounds on the lifted angles can be taken with fixed room at the data, for instance using bounded overlapping boxes. All lists in this argument are finite.

The function $V(S,y)$ is convex there. Indeed for each fixed law the dual feasible set in OrderedPressure (6) is independent of the lengths and the objective (7) is affine in the data. Take the supremum also over the fixed polytope of laws. By [CutValues §4](CutValues.md), after subdivision by the height events there are finitely many affine formulas for $V$. Thus on the original time region
$$
                V(S,y)=\max_H H(S,y),\qquad
                    H(S,y)=H_0+B\cdot S+P\cdot y                \tag{4}
$$
with a finite list of algebraic coefficients. To see the lower-support property, use the affine pieces attained on relatively open subsets of full relative dimension. Each extends as a lower bound on the whole region by convexity, by extending a segment back a little within the open subset. Such pieces suffice by continuity on the relative interior. Use their maximum as the continuous extension to the closure from this side.

Let $Y_*$ be the slice of the closed time region at $S^*$. The upper bound $V(S^*,y)\le D_*$ continues to hold on it by the same site transfer as in CutValues §5, or by taking the finite union of the finer closures. For a maximizing $H$ at the actual data, define
$$
                       F=\{y\in Y_*: H(S^*,y)=D_*\}.
$$
The proof of CutValues (11) gives $\operatorname{dist}(y^k,F)\le C/W$ for all large grids. In particular $F$ is nonempty. Choose one such $H$ and include it in the group data.

Every time comparison involving angles, multiplied by the common factor $e$ when using time units, has angle part of one of the forms
$$
             \pm y_i,\qquad \pm y_i\pm y_j,\qquad \pm 2y_i .     \tag{5}
$$
This follows directly by writing a mark as $(y_i+j'z-(i'+1/2)z+n)/e$ and using $-z-y_i$ on a reflection. Include the box bounds in this list. Let $A$ denote the rows of (5) from the constraints that are equalities **throughout** $F$, including angular affine-hull equations if any. Then
$$
                             P v=0\qquad (A v=0),                \tag{6}
$$
where $P v=P\cdot v$. Indeed at a point in the relative interior of $F$ each other inequality of $Y_*$ has slack. Both small signs of $v$ are feasible in $Y_*$, and $H(S^*,\cdot)$ is bounded above there by its value at that point. This argument works also for the whole face $F=Y_*$.

## 3. Integer form of a face

Group by the partition, lifts, time order, $H$ and physical bands as in PellComparison. Thus there are $\exp(O(\sqrt{\log k}))$ choices, with corresponding center differences $O(W)$ and $|\Psi_I|=O(\rho)$ throughout each intervening interval. Take first a provisional reference in the group, with centers $C^0$ and angles $y^0$. For each data point, write $p_j=C_j-C^0_j$ at the independent first centers and use the angle representatives already chosen. We have
$$
 y^k-y^0=\zeta p-n+O(1/N),\qquad
              n\in\mathbb Z^{r_0},\quad \zeta=T/N,                \tag{7}
$$
where $r_0$ is the number of independent chains. All copied centers within a chain change by the same $p_j$. Hence the averaged sites satisfy the exact identity
$$
                  S^k-S^0=\mathcal T p/E'                       \tag{8}
$$
for the fixed linear map $\mathcal T$ copying $-p_j$ within a first-half chain, with opposite signs on its reflection. Here $S^0$ denotes the finite sites of the reference, using the same lifts.

Since $A y$ is constant on $F$, we have $A(\zeta p-n)=O(1/W)$. For each row $a$ of $A$ there are only boundedly many possible integer pairs $(a p,a n)$. Indeed $|a p|=O(W)$, and the points $\zeta m\bmod1$ in this range of integers are separated by $\gg 1/W$ using bounded type of $z$ and $\zeta-z=O(N^{-2})$. Split by these pairs, and rebase the reference at a member of each new group. Then $A p=0$ and $A n=0$, using the differences of the old lifts. A row with a factor two has the same kernel as a pin. By (6)–(8) the angular contribution to $H$ has changed by $O(1/N)$, proving (1) with $\beta=B\mathcal T$. This establishes the first assertion. $\square$

## 4. Retaining small angular margins

We now prove (2). We need a scale for which every angular comparison with a small margin can be kept fixed to leading order, with enough room for a return in every other comparison. Use $r=h/2$ as a bound on $r_0$. Choose fixed positive exponents
$$
  \delta_{j+1}=8(r+1)\delta_j\quad(0\le j\le r),\qquad
                      \delta_{r+1}=1/4 .
$$
At an actual tuple, take the span of $A$ and the angle rows (5) of all comparisons with absolute slack at most $W^{-1+\delta_j}$ in the scaled units of (5). Between some two successive thresholds the rank stays the same, since it is at most $r$. Record such a $j$ and the lists of comparisons involved, and let $A'$ consist of a basis from the smaller list including a basis from $A$. Thus
$$
   A'v=0\ \Longrightarrow\ av=0
       \quad\text{for every angle row with slack at most }
                                               W^{-1+\delta_{j+1}}. \tag{9}
$$
The rows of $A'$ have the forms (5).

For all data with these choices in one group, each of the added basis rows has variation in its angle value at most $O(W^{-1+\delta_j})$. Indeed the slacks were bounded at each member and (8) costs $O(W/N)$. Repeat the integer split of §3 and rebase within each class to get $A'p=A'n=0$. The count for one row is now $O(W^{\delta_j})$. The total number of classes at scale $j$ is therefore
$$
                            W^{r\delta_j+o(1)}.                   \tag{10}
$$
The small exponent here is needed only for the physical bands and fixed finite choices.

## 5. A cheaper signed move

For each nonempty class choose a tuple of least uncorrected price
$$
                     B^0(C)=\sum_{i<h/2}p_{C_i}-p_k^\circ,
$$
using the prices of PricedRows (2). Here $p_I$ with grid subscript denotes a scalar price, as distinct from the integer shift vector $p$ above. There are finitely many center tuples on the grid. Denote the minimum in the class by $B_{\min}$. For every member
$$
                          L=B^0(C)+O(\rho)                        \tag{11}
$$
by PricedRows and the bounded radius. Put
$$
                   b_j=2(r+1)\delta_j=\delta_{j+1}/4.
$$
Omit the interval $|L-B_{\min}|\le 2W^{-b_j}/\log k$ for this class. By (10) the total omitted length is at most $O(W^{-\xi}/\log k)$ for some $\xi>0$, for instance $\xi=\delta_0$. This uses $\rho=1/(W\log k)$.

Take any remaining point. Write $w$ for the integer vector **from** its current tuple to a least-price one in the same class. Then $A'w=0$, $|w|=O(W)$ and
$$
                 k(B_{\min}-B^0(C))\le - W^{2-b_j}.
$$
Put $g_j^{\rm pr}=\sum_{i\text{ in chain }j} k\Psi_{C_i}/c_1$ using just independent chains. In this subscript $j$ denotes a chain, independently of the scale index. We have $|g^{\rm pr}|=O(W)$. The estimates of [PhysicalPrices §2](PhysicalPrices.md) give
$$
 \begin{split}
 k(B^0(C+w)-B^0(C))&\ge g^{\rm pr}\cdot w-O(W),\\
 k(B^0(C+v')-B^0(C))&\le g^{\rm pr}\cdot v'
                                      +O(|v'|+|v'|^2)
                                   \qquad (|v'|\le C_1 W).        \tag{12}
 \end{split}
$$
A vector is copied through each chain here and below. For the lower bound sum the increments, which agree within $O(1/k)$ with a nondecreasing function of diagonal position in the physical interiors. For the upper bound use its bounded derivative on those same neighborhoods, allowing an enlargement of bounded multiples of $W$ steps. Thus $-g^{\rm pr}\cdot w\ge W^{2-b_j}/2$ for large grids.

Decompose $w$ by its ordered distinct nonzero absolute values $0<d_1<\dots<d_s$, with $d_0=0$:
$$
       w=\sum_{\ell=1}^s (d_\ell-d_{\ell-1})v^\ell,\qquad
       v^\ell_i=\operatorname{sign}(w_i)\mathbf1_{|w_i|\ge d_\ell}.
$$
For every row $a$ of form (5) the nonzero $a v^\ell$ all have the sign of $a w$. This follows by ordering the two absolute values when the contributions have opposite signs. In particular $A'v^\ell=0$. Also $C+t v^\ell$ retains every required break margin for $0\le t\le d_\ell-d_{\ell-1}$. Indeed the linear change of any signed difference of first centers is between zero and its change to $C+w$, with the endpoints taken in either order. This includes comparisons with reflected centers. Within-chain differences are unchanged.

One term of the decomposition has
$$
     (d_\ell-d_{\ell-1})(-g^{\rm pr}\cdot v^\ell)
                                      \ge W^{2-b_j}/(2r).
$$
Both factors are $O(W)$, so each is at least $c_2 W^{1-b_j}$. Take $v=v^\ell$. Choose a positive denominator $Q$ of $z$ comparable to $W^{1-\delta_{j+1}/2}$, with
$$
               |\zeta Q-m|\le C_2 W^{-1+\delta_{j+1}/2}
                                       \qquad(m\in\mathbb Z).
$$
This is possible by bounded type. It is $o(W^{1-b_j})$ in step count, and $Q/W^{b_j}\to\infty$. Consequently $C'=C+Qv$ has the required break margins. By the second inequality of (12),
$$
         k(B^0(C')-B^0(C))\le -c_3 Q W^{1-b_j},                  \tag{13}
$$
a saving much larger than $k\rho=W$. It pays for **any** fixed-radius law at the new centers.

## 6. Pressure retained by the move

In the chosen lifts the change of angle at $C'$ is
$$
                        (\zeta Q-m)v+O(1/N)
$$
with regular perturbations as in GridPressure §1. Changes of sites are exactly $\mathcal T Qv/E'$. For a comparison covered by (9) the angular main term vanishes. All other comparisons with an angle part have slack at least $W^{-1+\delta_{j+1}}$, much larger than the change. Each nonzero time comparison of marks with marks or endpoints initially has absolute margin $\gg 1/k$ by GridPressure §1, and $Q/N=o(1/k)$. Compulsory simultaneous marks stay simultaneous. Thus the time order and all low comparisons persist, with the large constant margins in steps needed by [GridPressure Theorem 2](GridPressure.md). For the pure endpoints, order within the left or right endpoints follows from the break margins and chain equalities. Cross comparisons have fixed limiting gaps by PellComparison §3. No height-event order is needed.

Now $P v=0$ by (6). Evaluating the same lower support in (4), even if a different form becomes maximal, gives
$$
                      V(C')\ge V_k+Q\,\beta\cdot v/E'-O(1/N).      \tag{14}
$$
Here $V(C')$ means the table value maximized at the moved sites and angles. The right side tends to $D_*>0$. GridPressure Theorem 2 at a maximizing law and PricedRows §4 give a strict competitor at pressure $V(C')-C_4/N$ with loss $B^0(C')+O(\rho)$. The score estimate is uniform here because the shift is $O(W)$ within the interior neighborhoods and the new increments are still $O(\rho)$. In view of (11) and (13) this loss beats $L$ strictly. The competitor cannot have separation strictly above $t(d)$, for either the closed value or the strict trace. Hence
$$
                    V_k-d\le -Q\,\beta\cdot v/E'+O(1/N).          \tag{15}
$$
This proves (2), since $Q=O(W^{1-\delta_{j+1}/2})$, and proves the claimed improvement for $\beta$ vanishing on the original kernel. In fact **every** signed level in §5 whose two factors are at least $c_2 W^{1-b_j}$ gives (15). Thus a positive $\beta\cdot v$ on such a level would force $d-V_k\gg Q/N$ and the corresponding excess over $D_k(u)$. This completes the proof. $\square$

## 7. Price precision on the longer event intervals

Here we again subdivide by the height events for [CutValues Theorem 3](CutValues.md). The law of a global optimizer need not maximize the unrestricted table. Nevertheless its **contribution to price** can be replaced by that of a law with finitely many possible cut values on the longer intervals.

**Corollary 2.** For all data outside the omitted loss intervals of Theorem 1 there is a law $u'$ on the same table with
$$
          |u-u'|\le C/W,\qquad
          B_k(C,u')=B_k(C,u)+O(1/k),
$$
such that the cut vector of $u'$ on **all** height-event intervals of length greater than $C/W$ belongs to a fixed finite list. If some minimizing test of PairedTests has $\Delta(U)\ge W^{-1+2\xi}$, one can instead use all intervals of length greater than $CW^2/N$, decreasing the positive $\xi$ in (2) if needed.

**Proof.** In general use $E=O(1/W^2)$ from PricedRows in (3) and apply CutValues (8) with $\theta=1/W$. The price estimate follows because all the first moments are affine with bounded coefficients at fixed radius and $\Psi_{C_i}=O(\rho)$. In the second case [UnitDensity (1)](UnitDensity.md) gives $E=O(W^{1-\xi}/N)$ since $(\log k)^2=o(W^\xi)$. Use $\theta=W^2/N$ in CutValues (8), giving distance $O(W^{-1-\xi})$. There are only finitely many choices of the list of longer intervals and of the law polytopes. $\square$

The price statement can be used with the $O(\log k/k)$ remainder of PricedRows. It does not say that $u'$ is itself realizable at the required pressure, or that its mean offsets take finitely many values. A minimizing cut may ignore some rows. Also (1) still allows many different values of the linear term in $p$.

### Arithmetic check

Run
~~~sh
python3 -B scripts/peak_paths/face_motion.py
~~~
The check decomposes all 14,641 four-tuples with entries between $-5$ and $5$ into 40,400 nonempty levels and checks 292,820 signed comparisons. On 40 Pell grids it also checks 64,800 lifted angular comparisons, 21,600 with vanishing change. The grids illustrate the lift and sign identities. No asymptotic spacing or price bound uses their sizes.
