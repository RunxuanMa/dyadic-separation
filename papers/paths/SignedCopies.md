# Copying a physical band with either sign

[FaceRounding](FaceRounding.md) compares centers **inside** given bands. Here there is a common set of bands for the entire first half, in coordinates measured from certain origins in $\tfrac12\mathbb Z$. One can use an origin from a different column, reverse the displacement, or copy it repeatedly. Neither the arithmetic identity nor the price estimate requires a relation between the conjugate angles. When a pressure support has a full-dimensional maximizing face, this gives simultaneous strict competitors with every allowed ordering of the copies. The lower pressure test then applies to **all** actual optimizers, even ones with angular coincidences.

## 1. Common displacements

Throughout use the seed, prices, graph of both traces and uniform constants of [PricedRows §1](PricedRows.md) and [FaceRounding §1](FaceRounding.md). In particular $4\mid h$, $h>4$, $r=h/2$, and
$$
        W=\sqrt{k/\log k},\quad \epsilon=1/W,\quad
        \rho=W/k,\qquad \eta/\log k\le L\le c/\log k .
$$
Use $R=(\sqrt3-1)/2$, $x_i^*=R$ on the first block of $h/4$ columns and $1-R$ on the second. Number the first half from zero. Use $Z=T+1$, $H=Z/2$, $E'=hZ-p_0N$, $hz=p_0+e$ and $hc_0-qp_0=1$. Take out the common half period and set
$$
 \begin{split}
   R'&=\tfrac12((c_0N-qZ)/E'-2),\quad
   x'_i=R'\text{ or }1-R'\quad\text{respectively},\\
   O_i&=(i+1/2) Z,\qquad
   B_i=O_i-\tfrac12 E'x'_i,\qquad
   b_i(m)=m+\tfrac12-B_i .
 \end{split}                                                       \tag{1}
$$
Here $B_i$ is an origin in grid steps, unrelated to a gap endpoint. Use lifts with $b_i(m)=o(N)$, also when an index is specified modulo $N$. Since $c_0-qz=(1+\sqrt3)e$ and $Z/N=z+O(1/N)$, $x'_i=x_i^*+O(1/N)$. The exact site coordinate of [GridPressure §1](GridPressure.md) is
$$
                    S'_i=x'_i/2-b_i(m)/E' .
$$
In each block the $B_i$ advance by $Z$. Thus the $b_i$ decrease by one at each step of an exact $T$-chain. In particular these displacements order the chains in each block, with the **largest** displacement first.

Write $p_{k,i}^{\min}$ for the minimum from [DigitPrices §4](DigitPrices.md), and define the surplus $a_i(m)=p_m-p_{k,i}^{\min}$ at position $i$. Use a fixed sufficiently small logarithmic bound on these surpluses. We can increase the constant in it by any fixed factor in the arithmetic arguments below.

**Theorem 1.** For every pair $i,j$ of first-half positions and each $\sigma=\pm1$, the copy
$$
                  m'=B_j-\tfrac12+\sigma b_i(m)                   \tag{2}
$$
is an integer. If $a_i(m)=O(1/\log k)$ then $m'$ lies in the interval at $j$ for large grids and
$$
 \begin{gathered}
      a_j(m')=a_i(m)+O(\epsilon),\qquad
      \Psi_{m'}=\sigma\Psi_m+O(1/k),\\
         c_1' k\le |b_i(m)|\le C N/W .                           \tag{3}
 \end{gathered}
$$
For a fixed position, taking the first minimum at a tie, the distinct displacements of local diagonal minima with these surpluses are separated by at least $c_2'k$. Across all positions, after including either sign, each pair of such displacements differs by $O(1)$ or by at least $c_3'k$. The total number of these minima is $\exp(O(\sqrt{\log k}))$.

**Proof.** First,
$$
        2E'R'=(c_0+2p_0)N-(q+2h)Z .
$$
Hence $B_i\in\tfrac12\mathbb Z$ and $2B_i$ is a multiple of $k$ congruent to a bounded integer modulo $M$. Indeed $H$ is a multiple of $k$ and is $1\bmod M$. Explicitly
$$
    2B_i=\begin{cases}
      (4i+2+q+2h)H-(c_0+2p_0)N/2,\\
      (4i+2-q-4h)H+(c_0+4p_0)N/2
    \end{cases}
$$
in block order. In each formula the coefficient of $H$ is odd and the coefficient of $N/2$ has parity $c_0$. Therefore $B_j-\sigma B_i$ is an integral combination of $H$ and $N/2$ with bounded coefficients. Formula (2) is a fixed horizontal move, possibly after reflection $m\mapsto-1-m$, up to the half period. Reflection and the half-period are exact symmetries of $p$.

For clarity we give the price and localization details also for surpluses defined without a reference to a packing. At a near minimum of a position interval its price is bounded by DigitPrices. The physical position tends to the compact minimum set of $\Phi$, so it stays off the walls. The endpoints of the position interval in DigitPrices (1) are at distance $\gg k$ in indices, by the same wall avoidance as in [SecondSeparation §4](SecondSeparation.md). Take the independent minima in the other positions, sort and adjust as there. The comparison to $F_n(t^0)$ costs at most the given surplus plus $O(\epsilon)$, by the proof of (7) in that note. In this argument the adjustments are bounded and the comparator uses entire atoms. More explicitly a lower bound on the reference average price is $\sum_{j<r}p_{k,j}^{\min}-O(\epsilon)$ by [FiniteRecovery (16)](FiniteRecovery.md) at the reference, since the reference medians are in their position intervals. At the sorted trial use the two-sided score estimate for whole atoms there. In particular
$$
                  p^\circ_k=\sum_{j<r}p_{k,j}^{\min}+O(\epsilon).  \tag{4}
$$
For the upper side of (4) take all the independent minima in the sorted trial.

The resulting whole-atom packing has loss tending to zero. The original coordinate must tend to $x_i^*$ and be within $O(\epsilon)$ of it. In fact if sorting moved a coordinate to the opposite block, there would also be one moved in the opposite direction. After sorting their coordinates approach the two distinct block values by DigitPrices (5). The affine sorting formula of SecondSeparation §4 would save a positive constant, impossible at this loss. To see the saving directly, the main term of transporting $x$ from $i$ to $j$ is a difference of position constants minus $4e(j-i)x$. Interchanging a reversed pair in different blocks with coordinates separated by a fixed gap saves a fixed positive amount before sorting the rest. Thus sorting stays within each block and its $O(1/N)$ coordinate errors give the assertion. This proves the upper displacement estimate and positions (2) inside the indicated intervals.

Every fixed horizontal price comparison in (2) is given by [DigitPrices (6)](DigitPrices.md) with $O(\epsilon)$ error. Its main term is constant up to $O(\epsilon)$ on the chosen interval about $x_i^*$. Indeed the finitely many sawtooths are evaluated at a limiting phase in $\tfrac12(\mathbb Z+\mathbb Z z)$ with odd numerator of $z$, translated by integral multiples of $z$. None is on a discontinuity. This remains true after reflection. Apply this comparison to the minimum at $i$, and use its inverse on a minimum at $j$. The constant terms are negatives of each other, by the signed sum and the exact inverse, so the difference of the minima agrees with the constant to $O(\epsilon)$. This proves the price formula without computing the position constants. The difference formula for $\Psi$ follows from reflection $\Psi_{-m}=-\Psi_m$ and the $O(1/k)$ change under bounded physical shifts, including a change of checkerboard, by the interior force estimate in [PhysicalBands §2](PhysicalBands.md).

If $|b_i(m)|=o(k)$ on a subsequence, both physical coordinates of $m$ tend modulo one to elements of $\{0,1/2\}$, by the congruences for $2B_i$. None gives a physical minimum, by [PhysicalPrices §1](PhysicalPrices.md). This proves the lower bound in (3).

Take a local diagonal minimum to mean $\Psi_m\le0\le\Psi_{m+1}$. At such a minimum $|\Psi_m|=O(1/k)$, and (2) has the same bound. On each sufficiently small fixed physical diagonal neighborhood of the compact minimum set the increments increase in steps bounded above and below by positive multiples of $1/k$, by [BandMinima §2](BandMinima.md). Two local minima in one such interval can coincide in price at adjacent indices. For the separation assertion at a single position take just the **first** one at any such tie. Across all positions transfer to a single position by (2), giving the asserted alternative with the bounded error, also for either sign.

Finally all these near minima have bounded price. Use [ZeroDimension Corollary 2](ZeroDimension.md), or its proof for bounded price via the physical comparison and [DigitPrices (5)](DigitPrices.md). In the latter argument the conjugate angle need not be restricted. The return coordinates are covered at resolution $\epsilon$ by the two intervals already proved. Thus in the counting argument of [PhysicalBands §4](PhysicalBands.md) the integer $b$ there has $O(1+\log k)$ choices per physical box. The remaining index runs over diagonal intervals of $O(\sqrt{k\log k})$ steps. The increment test leaves at most two adjacent minima in each interval. This proves the subpower count. $\square$

## 2. Simultaneous strict comparisons

For a fixed sufficiently large $C_0$ take all the local minima in Theorem 1 with $a_i\le C_0/\log k$. Group their **absolute** displacements at distance at most $\sqrt k$. This is an equivalence relation for large grids by the separation alternative. Each class has diameter $O(1)$. For a representative $(i,m)$ record
$$
          R_\nu=|b_i(m)|,\qquad
          a_\nu=a_i(m),\qquad
          K_\nu=\kappa_+(\pi(m)).
$$
Use one representative attaining zero surplus in a class containing such a point. There are uniformly positive lower and upper bounds on $K_\nu$. The entries $a_\nu,K_\nu$ change by $O(\epsilon),O(1/k)$ respectively on changing representatives. Indeed at most a bounded diagonal correction is needed after (2). For the curvature use central reflection of the physical square, smoothness at the interior points and [BandMinima (4)](BandMinima.md). In particular a single list works at every position, even though the position minima subtracted in the surpluses need not agree.

Use fixed finite lists of the chains, radii, lifts, orders and affine supports of [FaceMotion §2](FaceMotion.md), with chains in the first half contained in the constant blocks. For one such support $H_0+B\cdot S+P\cdot y$ use $\beta=B\mathcal T$ in the convention of FaceMotion (8). It has a component for the first center of each independent chain, the other centers following by exact $T$ steps and reflection. We call the support **open in angle** if at $S^*$ it attains $D_*$ on a nonempty open box of the independent angles in its closed time order. Equivalently the face $F$ there is full dimensional. In particular $P=0$. We only use orders coming from the regular construction, with the pure site order prescribed by the chains and the limiting blocks. Auxiliary angle boxes may be taken with room.

For a chain $c$ of length $m_c$ choose a signed displacement $z_c=\pm R_{\nu(c)}$ with repetitions allowed, and a real $w_c$ with $|w_c|\le C_1W$ for any fixed $C_1$. Require that
$$
 \text{within each block, the list of }z_c+w_c\text{ is nonincreasing}. \tag{5}
$$
This includes equality. Write
$$
   U(z)=\sum_c m_c a_{\nu(c)},\qquad
   Q_z(w)=\sum_c\frac{m_c K_{\nu(c)}}{2kc_1}w_c^2 .
$$

**Theorem 2.** For each support open in angle and every choice (5) there is a packing $Y$ with
$$
       \delta(Y)>t\left(D_*+\frac{\beta\cdot(z+w)-C}{E'}\right),
            \qquad \mathcal L_k(Y)\le U(z)+Q_z(w)+C\epsilon .     \tag{6}
$$
For the graph points of §1, even with supports of lower angular dimension, the centers in the finite extraction admit (5) and
$$
                        L=U(z)+Q_z(w)+O(\epsilon).                \tag{7}
$$
Here take $C_0,C_1$ sufficiently large for the extraction. When a maximizing support of such a point is open in angle, its ordinary maximum over the finite laws satisfies
$$
                    E'(V_k-D_*)=\beta\cdot(z+w)+O(1).             \tag{8}
$$

There is a more precise version of (6) and (7). For column $i$ of chain $c$ let $I_i(z)$ be the index in (2) with displacement exactly $z_c$, copied from the chosen representative. Set
$$
                     U_k(z)=\sum_{i<r} p_{I_i(z)}-p_k^\circ .
$$
Then in the price estimates one can replace $U$ by $U_k$ **and** $\epsilon$ by $\rho$. The representative choices cost nothing in this version.

**Proof.** Choose the first center of each chain initially at the real index with displacement $z_c+w_c$. Impose exact $T$ steps. A shift of boundedly many steps per chain suffices to achieve any prescribed fixed break margins, by (5) and the fixed lengths. Choose a smaller box in the open one, avoiding the finitely many nonidentical angular comparisons at equality. The pure site comparisons have the required signs after ordering the breaks. As in [FaceRounding §1](FaceRounding.md), opposite-end comparisons have fixed gaps and forced coincidences are identities. The averaging within a chain changes the sites by $O(1/N)$. Thus on this box the time order is valid with all required mark margins for sufficiently large grids. By a bounded rotation net for $T/N\to z_{\rm rot}$, where $z_{\rm rot}$ is the irrational $z$ of §1, we can round the first centers independently into this box in boundedly many steps. Make the initial break margins large enough for these further changes and for [GridPressure Theorem 2](GridPressure.md). Regularize the angles by the bounded grid perturbations there. The support is a lower bound over the whole order, irrespective of the subdivision by height events. Since its angular part vanishes, (1) gives the bound $D_*+\beta\cdot(z+w)/E'+O(1/N)$ from below on the maximum over the laws. The construction there gives the strict spacing in (6), increasing $C$ if necessary.

For the price, each center in chain $c$ lies $w_c+O(1)$ steps from the signed copy (2) of its representative at that position. The increment at the copy is $O(1/k)$ and its curvature is $K_{\nu(c)}+O(1/k)$. Use the Taylor estimate of FaceRounding §1 on this interval and the bounded offsets of the laws. The cost over the copied position price is
$$
         \frac{K_{\nu(c)}}{2kc_1}w_c^2+
                    O\left(\frac{1+W}k+\frac{W^3}{k^2}\right).
$$
The finite recovery price error is $O(1/k)$ by [PricedRows §4](PricedRows.md). This gives the sharper assertion, and equations (3) and (4) give (6).

Conversely the medians have individual surpluses at most $c/\log k+O(\epsilon)$ by SecondSeparation (7), and differ from the adjusted centers by bounded offsets. By BandMinima (2) the diagonal minima are within $O(W)$ and have surpluses within the list bound. In each chain use the minimum for the first center, its representative with sign chosen to agree in displacement, and set $w_c$ by the exact displacement of that center. The positive break margins give (5). The same price calculation proves (7) for the actual data by [PricedRows Theorem 1](PricedRows.md). For an open maximizing support its value at these sites is (8). $\square$

## 3. A pressure bound as a function of loss

Fix any finite family as in §2 of supports open in angle. The tests below are useful if there is at least one. A pattern consists of such a support and a list $z$ nonincreasing in each block. There are at most $\exp(C\sqrt{\log k})$ patterns. By Theorem 1 distinct signed values are separated by $\gg k$, so the cone of allowed $w$ in (5), within the prescribed box, just orders the entries on the runs of **identical** signed values. Write this closed cone as $\mathcal C_z$.

Put
$$
 \begin{split}
   H_k(L)&=\max_{U(z)\le L}\beta\cdot z,\\
   T_z&=\max\{\beta\cdot v:v\in\mathcal C_z,\ kQ_z(v)\le1\},\\
   P_k(L)&=\max_{U_k(z)\le L}
      \left(\beta\cdot z+T_z\sqrt{k(L-U_k(z))}\right).
 \end{split}                                                      \tag{9}
$$
The maxima over patterns use the displayed budget. The applications are in the loss interval of §1, also with additive $O(\epsilon)$ changes. These maxima are nonempty there since a zero-surplus representative may be repeated on all the chains. The $T_z$ are uniformly bounded, and when positive are bounded away from zero, by the finite list of cones and $\beta$ and the curvature bounds.

**Corollary 3.** At every graph point the following inequalities hold, with $C$ independent of the point.
$$
      E'(d-D_*)\ \ge\ P_k(L-C\rho)-C,\qquad
      E'(d-D_*)\ \ge\ H_k(L-C\epsilon)-C.                          \tag{10}
$$
If the actual data have a maximizing support in this family, then also
$$
  E'(d-D_*)\le P_k(L+C\rho)+C+E'(d-V_k)_+.                        \tag{11}
$$
Outside intervals of loss of total length $k^{-1/2+o(1)}$, the first-center displacements then obey
$$
        0\le H_k(L)-\beta\cdot z\le C W+E'(d-V_k)_+.              \tag{12}
$$
In particular one may replace the last error in these bounds by $Ck$ by [WallCuts](WallCuts.md). In (10) no assumption on an actual angular face or on the pressure error is made.

**Proof.** By $U_k=U+O(\epsilon)$ and uniform positivity of the curvatures the optimizing shifts in the first test have size at most $C_1W$ for a suitable fixed $C_1$. The cone formula follows by scaling. Apply the strict competitors in Theorem 2, using the refined prices for $P_k$ and $w=0$ for $H_k$. Take the subtracted constants larger than the uniform price errors. Any one of these strict spacings at least as high as the tested threshold would give a strictly cheaper competitor even for the right trace. This proves (10). Equations (7) and (8) give (11) directly. Omit radius $C\epsilon$ around each $U(z)$ with $C$ sufficiently large. The total omitted length has the asserted bound. At any remaining graph point the actual pattern in the family qualifies in $H_k(L)$ by (7), and $H_k(L-C\epsilon)=H_k(L)$. Use (8), (10) and $w=O(W)$ to obtain (12). $\square$

There is a test requiring no search over the patterns. For one of the supports write
$$
      g(\beta)=\sum_{\text{blocks}}
       \max_{0\le j\le b}
        \left(2\sum_{i=1}^j\beta_i-\sum_{i=1}^b\beta_i\right),     \tag{13}
$$
numbering its $b$ chains anew within each block. Each maximum is nonnegative by using both ends. If $g(\beta)>0$, then on **both** graphs
$$
                             d\ge D_*+\frac{c'}k                 \tag{14}
$$
with $c'>0$ fixed. Indeed repeat one zero-surplus representative everywhere, first positive then negative within each block, choosing the cut separately to maximize (13). The pressure numerator in (6) with $w=0$ is at least $c_1'k\,g(\beta)-C$ by (3), and the price is $O(\epsilon)$. This also gives strict packings above the bound (14), decreasing $c'$ as needed.

Conversely $g(\beta)=0$ holds precisely when in each block the total is zero and every prefix sum is nonpositive. Then $\beta\cdot(z+w)\le0$ for **every** allowed choice by summation by parts. In the presence of any open support with positive (13), actual data with an open maximizing support of zero (13) must therefore satisfy
$$
                      d-V_k\ge c''/k
$$
by (8). They require the directed end discrepancies of [EndCosts](EndCosts.md) at the scale $1/k$ in position and constant size in fee (use a sufficiently small fixed multiple of $k$ for the parameter there). This conclusion concerns an excess of actual pressure, without assuming equality of the ordinary and paired problems.

## 4. What a repeated copy forces in a close angular comparison

Here is a restriction that does not need an open support. Use any two independent chains, allowing one of them reflected, and use any fixed bounded lifts in the time table. Let $C,C'$ be their first centers, with signed displacements $z_c+w_c,z_{c'}+w_{c'}$ as in (7). For a reflected chain negate both displacements from its unreflected partner, allowing a bounded integer error for the choice of first column. Suppose
$$
                                  z_c=z_{c'} .
$$
Consider two mark times $\tau,\tau'$ of the respective chains. If the difference tends to zero, then
$$
                    |\tau-\tau'|\ge
                 \frac{c_2}{1+|w_c-w_{c'}|}\ \ge\ \frac{c_3}{W}.  \tag{15}
$$
More generally the first bound holds within the finite extraction with constants for the lists and bounds being used. It follows that close pairs at scale $o(1/W)$ in (9) or (10) of EndCosts must use **different signed displacements**. In a comparison with opposite signs after reflection the difference of the $w$'s is interpreted with the same signs. This does not restrict a closeness to the endpoint of a slot.

**Proof.** One has $TH=H\bmod N$, since $H(H-1)$ is divisible by $Mk$ by the two congruences after (3). The cancellation of equal displacements gives
$$
              4(C-C')=a_0 Z+b_0 N+u,\qquad
                   |u|\le 4|w_c-w_{c'}|+O(1)
$$
with bounded integers $a_0,b_0$ and an integer $u$ by (1), using also the negative origins on reflection. From the lifted time formulas in GridPressure,
$$
         4e(\tau-\tau')=\zeta(u+a_1)-b_1+O(1/N),
                          \qquad \zeta=T/N,
$$
where $a_1$ is a bounded integer and $b_1$ integral. Indeed four times a gap origin and all changes of lift use only integral combinations of $z_{\rm rot}$ and $1$, and $\zeta=z_{\rm rot}+O(N^{-2})$. If $u+a_1\ne0$ use bad approximability and $|u|=O(W)$. If $u+a_1=0$, the case $b_1=0$ is impossible since distinct actual chains have distinct mark times with separation $\gg1/k$ by GridPressure §1. This proves (15). For two times of the very same chain with the same orientation their difference is either zero identically or a fixed nonzero number in these lifts. $\square$

### Replay and scope

Run
~~~sh
python3 -B scripts/peak_paths/signed_copies.py
~~~
The [checks](../../scripts/peak_paths/signed_copies.py) include 125,568 signed transfers on 1,744 Pell grids, 1,396 exact horizontal steps in the quadratic field, and maximization on 1,586,235 ordered vectors for (13). They test the arithmetic and the sign rule. The estimates for physical minima and the strict packings are analytic.

Neither the existence of a support open in angle with $g>0$ nor a bound on all loss carried by the continuous portions is assumed in Theorem 1, equation (7) or §4. We have not proved that such a support exists. A pressure increase in (14), where applicable, need not be a genuine jump.
