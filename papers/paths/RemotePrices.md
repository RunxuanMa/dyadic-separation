# The price of remote mass and a family of shorter pressure tests

We work in the ordinary primitive even strip of [EvenReturns (1)](EvenReturns.md). The price error $O(1/k)$ in [BandMinima](BandMinima.md) is of the same size as the price of shifting a mass by one diagonal step near its minimum. A negative mass on the conjugate grid can be favorable at this precision. This note bounds its benefit and prices the unavoidable diffuse part by changing the height of the ordered cuts. In original distance-sum units the comparison is at scale $k^{-2}$.

## 1. Statement for all packings

Use the notation of [DigitPrices](DigitPrices.md), [PressureRecovery §§1–3](PressureRecovery.md) and [OrderedPressure §1](OrderedPressure.md). In particular
$$
     A_*=1/e,\quad \mathcal Q=2\theta A_*^2,\quad
     G=2\theta A_*,\quad J=1/(Ge^2),\quad P_*=-\min\Phi .
$$
Write $\varphi=\Phi+P_*$ on the physical torus of period one. Its mean is $P_*$. Let $Y$ be any sequence of packings satisfying
$$
              \delta(Y)\ge t^0,\qquad \mathcal L_k(Y)=O(1/k).
$$
Adjust medians by bounded integers to centers $C_i$ of exact chains of step $T$, with breaks as in PressureRecovery. Include the reflection $C_{-1-i}=-1-C_i$. The unsplit packing $Y_C$ has one mass $A$ per center, zero normal retreats and spacing at least $t^0$. Indeed the long windows are binary and the short windows are binary as well, by the nonnegative margins. Use the signed price difference
$$
     \mathcal E_k(C,Y)=k(\mathcal L_k(Y)-\mathcal L_k(Y_C))
                  =\frac{32k^2}{D A_* c_1}(S(Y_C)-S(Y)).
$$
In particular $k\mathcal L_k(Y)\ge\mathcal E_k(C,Y)$.

Extract limits as usual. Denote the first-half probability laws on offsets from $C_i$ by $\mu_i$, using the limiting normalized positive masses. Set
$$
 \begin{gathered}
   d=\lim\Gamma(\delta(Y))/(Ge),\quad
   b_i=\lim k\Psi_{C_i},\quad z_i=\lim\pi(C_i),\quad
   \pi(I)=(I/M,I/k)\bmod1,\\
   Q_i(j)=b_i j+\kappa_+(z_i)j(j+1)/2,\qquad
   \mathcal B=\frac1{c_1}\sum_{i<r}\sum_{j\in\mathbb Z} Q_i(j)\mu_i(j).
 \end{gathered}                                                     \tag{1}
$$
Here and below $i<r$ on the first half means $0\le i<r$. The bounds and second moments needed for (1) follow from BandMinima (2), (8). Each chain $c$ has a common physical limit $z_c$ and we use
$$
              \varphi_c=\varphi(z_{c,x},-z_{c,y})>0 .
$$
Here a chain uses first center $C$ and centers $C+iT$, so that consecutive physical positions have differences $(1/M,-1/k)$ modulo one. The strict sign follows from [PhysicalPrices §1](PhysicalPrices.md). Denote by $f_{cj}$ the signed weight of row $j$ in chain $c$, using the cumulative laws from the centers. Explicitly for $m$ columns take $u_0=0,u_{m+1}=1$ and $u_i=$ mass strictly before $j$ in column $i$, now numbering within that chain from one. Then $2f_{cj}=\sum_{i=0}^m(u_{i+1}-u_i)^2-1$ and $y_{cj}=\lim TC/N+jz\bmod 1$. Use **both halves** for all sums over $c,j$.

For $0\le w\le J$ let $D(w)$ be the infimum of
$$
        \sum_{c,j} f_{cj}(U_i-U_{i-1})(\tau)
$$
at the limiting row marks in slots $i$ with time $\tau$, using [OrderedPressure (3)](OrderedPressure.md) at **height $w$**. Keep all sites, gap endpoints, marks and slope bounds fixed. Equivalently use the cut integral there with $w$ in place of $J$ and $l-w$ in place of $a$. A mark on a site contributes zero. In particular $D(0)=0$. Define
$$
             s_0(d)=\sup_{0\le w<J}\frac{d-D(w)}{J-w}.
$$

**Theorem 1.** One has $d\le D(J)$ and
$$
 \boxed{\displaystyle
 \liminf\mathcal E_k(C,Y)\ \ge\
       \mathcal B+\frac{\mathcal Q}{8 A_* c_1}
           \left(\frac{P_*}{e}s_0(d)
                -\sum_{c,j}\varphi_c f_{cj}\right).}             \tag{2}
$$
In particular $s_0(d)$ is finite on these data and is at least $d/J$. More precisely, in (2) we can replace $s_0(d)$ by
$$
         s_Y=e\left(Ge\,d+L/\mathcal Q\right),\qquad
    L=G\int_{\rm low} V,\qquad V(t)=v(t+z)-v(t),                  \tag{3}
$$
where $v$ is the local primitive limit of PressureRecovery (5). One has $s_Y\ge s_0(d)$. If $d=D(J)$, the residual $\sigma$ of PressureRecovery (8) is zero and $\operatorname{ess\,inf}_{\rm low} V=0$.

For a finite table, $s_0(d)$ is exactly the **least** $\sum_i H_i$ among the corrective primitives of OrderedPressure (6) with objective (7) at least $d$. Thus the first nonnegative term in parentheses in (2) can be calculated by linear programming. The negative term uses every signed row. No regularity or disjointness of the limiting orbits is required in (2).

The result applies to both closed optimizers and strict packings approximating a right trace within $o(k^{-2})$ in distance sum, in the stated price range. One may replace the limit of actual pressures by the limit of any nonnegative required pressures no larger than the actual ones in (2), by monotonicity.

## 2. Removing the common Taylor remainder

Let $x_I$ be the signed restored masses of $Y$. We first have
$$
      \mathcal E_k(C,Y)\ \ge\
             \frac{k}{2A c_1}\sum_I(P_I-P_{C(I)})x_I+o(1),       \tag{4}
$$
where $C(I)$ is the center of its nearest-center arc. The estimate is two-sided if the normal retreats vanish.

To see this, retain the linear normal term in the first-order formula of [FourOrbits (3)](FourOrbits.md). Its sign in $\mathcal E_k$ is nonnegative. The two Taylor remainders differ by $o(k^{-2})$. Indeed in the unit square both arrays have displacements bounded by $C B/\ell$, and their difference has summed norm $o(n B/\ell)$. For the latter assertion the two reflected primitives differ by $O(1)$ in summed absolute value by PressureRecovery (4), and so do their conjugates since $T$ permutes the grid. The total normal retreat is $O(B/(k\ell))$ in the unit square by PressureRecovery §2. Folding to the original grid uses only bounded multiplicities. Along the segment between displacement arrays, each pair distance stays above half its grid distance. Thus the derivative of the remainder in any one point is bounded in norm by
$$
                    C(B/\ell)\sum_{j\ne i}|X_i-X_j|^{-1}
                            \le C' n B/\ell .
$$
The last estimate follows by annuli on the complete grid. The difference bound follows since $n^2B^2/\ell^2=O(k^{-2})$.

In the linear term we may first subtract $\min P$ everywhere by the exact mass identity. Each center price above this minimum is $O(1)$, and each arc total differs from $A$ by $O(1/N)$, so subtracting the arc center prices costs $O(k/N)=o(1)$ after scaling. The sum on the right of (4) before multiplication by $k$ is $O(1/k)$. Indeed within $c_0 k$ of each center use
$$
                 |P_{C_i+j}-P_{C_i}|\le C(|j|+j^2)/k
$$
from BandMinima (5) and (1) here, with its second moment estimate for positive masses. The entire negative mass costs $O(k/N)$. For the remote positive mass the lower bound is $-O(1/k)$ by its $O(1/k)$ mass and the bounded center prices. An upper bound on the full sum follows from $\mathcal E_k\le k\mathcal L_k(Y)=O(1)$, the preceding Taylor comparison, and positivity of the linear multiplier tending to one in the units of (4). This justifies replacing that multiplier by one, proving (4).

## 3. The physical prices of the different penalties

Restrict (4) first to $|I-C(I)|\le R$ for a fixed large integer $R$. The mass error in replacing signed masses there by the positive normalized laws times $A$ is $O(1/N)$. Since $P_{-1-I}=P_I$, BandMinima (8) gives exactly the truncation of $\mathcal B$ in the limit.

For the other indices use the nonnegative weights
$$
         \varphi_I^k=(P_I-P_{C(I)})_+/\ell
                         =\varphi(\pi(I))+o(1)                    \tag{5}
$$
uniformly by the primitive limit of EvenReturns §2. Replacing the difference in (4) by its positive part here gives a lower bound up to $o(1)$. In detail, for $R$ sufficiently large the difference is nonnegative up to $c_0 k$ steps by BandMinima (6) and the bounded center adjustments. On the rest, any negative difference on a positive mass in a fixed sufficiently small phase neighborhood of its own center has magnitude $o(1)$. Indeed [DigitPrices (12)](DigitPrices.md) and $\mathcal L_k=o(1)$ give $p_{C_i}=p_{k,i}^{\min}+o(1)$ after bounded adjustments. The small neighborhood stays in the same position interval since the limiting coordinates are interior. Use the reflected neighborhood on the second half. The mass there beyond $c_0 k$ is $O(1/k)$. Outside these phase neighborhoods the mass is $O(1/N)$ and any negative difference is bounded. Negative masses with negative difference can be discarded in a lower bound. This proves the replacement.

Apply the actual diagonal inequality PressureRecovery (3), weighted by (5). One may include the omitted fixed offsets in its right side at cost $o(1)$ before multiplication by the bounded factor $k\ell/(2A c_1N)$, since (5) tends to zero there. Dividing by $d_I=1+O(1/N)$ costs $o(1)$ by the absolute penalty bound. The sum to be estimated is therefore
$$
 \frac{\mathcal Q\Gamma(\delta(Y))}{N}\sum_I\varphi_I^k
                      +\sum_I\varphi_{TI}^k\,\theta'_k\mathcal G(H_I),
               \qquad \mathcal G(t)=t(A-t).                        \tag{6}
$$
The first term tends to $\mathcal Q Ge\,d P_*$, since the physical grid is uniform. For the second use the three regions of PressureRecovery §3.

* On short rows, all conjugates of fixed offsets in one chain tend physically to $(z_{c,x},-z_{c,y})$. This uses $T^2=1\bmod N$ and $\pi(TI)=(\pi_x(I),-\pi_y(I))$. The total contribution tends to $-\mathcal Q\sum_{c,j}\varphi_c f_{cj}$, by the successive differences of each augmented row. Use the slow short-row cutoff there and absolute summability to pass from fixed offsets.
* Away from a fixed neighborhood of the limiting cuts we have local $L^1$ convergence in phase cells of $N\theta'_k\mathcal G(H_I)$ to $\theta A_*(2\mathbf1_{\rm low}-1)V$. The physical samples $\varphi(\pi(TI))$ have mean $P_*$ in the limit against every fixed phase interval. In fact a nonconstant Fourier mode of integer frequency $(a,b)$ has phase step $a/M-b/k$, asymptotic to $(a/s-b)/k$ with nonzero coefficient. The geometric sum on an interval is $O_{a,b}(k)$, and one uses uniform trigonometric approximation. Local $L^1$ convergence and approximation by interval steps therefore give the product limit. Exhausting the regular part yields $P_* L$ since $\int V=0$.
* In the remaining cut neighborhoods the negative part off the short rows has total $O(\epsilon+1/R_k)$ for radius $\epsilon$ and slow cutoff $R_k$, as in the proof of PressureRecovery (8). We only use the nonnegativity and boundedness in (5) here.

Since $k\ell/N\to1/4$, (6) and then $R\to\infty$ give (2) with (3). In particular the regular part is priced at the **mean** of $\varphi$ and each signed row at its actual conjugate price. A remainder concentrated at the cuts was only bounded from below.

## 4. Varying the test height

For a test at height $w$ use the function $\mathscr C=Ge(U_i-U_{i-1})$ in the physical phase gaps and $W=G U_i'$. Its integral is $Ge^2 w$, $\mathscr C'=W-W(\cdot-z)$, $W\le G$ on low, and $W=0$ on high, exactly as in OrderedPressure §2. A smaller height respects all the endpoint conditions with this new top value. The signed cut argument there works since $0<w\le J<l$, and at zero all tests vanish.

Off the sites the measure derivative of the limiting primitive satisfies
$$
    dv\ \ge\ (\mathcal Q Ge\,d+L+\sigma)\,dt
                      -\mathcal Q\sum_{c,j} f_{cj}\delta_{y_{cj}} .
$$
Indeed use $N x_I=\nabla B_I$ off the center steps in PressureRecovery §2 and test the diagonal inequality against nonnegative continuous functions of phase supported there. The transported penalties outside the short rows have limit $(L+\sigma)\,dt$ by PressureRecovery (7). The short rows give the indicated atoms. Integration against $\mathscr C$ gives
$$
 (\mathcal Q Ge\,d+L+\sigma)Ge^2w
     -\mathcal Q Ge\sum_{c,j}f_{cj}(U_i-U_{i-1})(\tau)
                 \le\int W V\le L .
$$
The integration by parts is valid on first cutting off around sites, since $\mathscr C$ vanishes there with bounded Lipschitz constant and $v$ is integrable. Use now $Ge^2J=1$. Taking the infimum gives the strengthened test
$$
     D(w)\ \ge\ d-(J-w)s_Y+\frac{e w}{\mathcal Q}\sigma
                    +\frac{\operatorname{ess\,inf}_{\rm low} V}
                           {\mathcal Q Ge}
                          \left(G|\mathrm{low}|-Gehw\right),      \tag{7}
$$
since $\int_{\rm low}W=Gehw$. The last coefficient is strictly positive even at $J$, as the low lengths in time are $l+S_i-S_{i-q+1}\ge l>J$. This proves all the analytic assertions.

For a finite table the feasible polyhedron of OrderedPressure (6) is independent of $w$ and
$$
       D(w)=\max\{ w s-I:\ s=\sum_i H_i,\qquad
                       I=\sum_i\int_{A_i}^{B_{i+1}} V_i\}.
$$
This is Proposition 2 there, also at zero by the same linear program. For clarity at zero the test differences are identically zero and the dual proof using nonnegative amounts $1-U'_i$ still applies. To minimize $s$ under $J s-I\ge d$ use linear programming duality with a multiplier $\alpha$ on this inequality. For $0\le\alpha<1/J$ the infimum of $(1-\alpha J)s+\alpha I$ on the base polyhedron must also be considered. We give a direct check of the relevant multiplier range below.

For each time modulo one choose a common nonpositive weight at every interior occurrence sufficient to meet all upper bounds. At ordinary times the cumulative difference $D_{i+1}(\tau)-D_i(\tau)$ on low is constant, given by the sum of these weights at times in $(A_{i+1},A_i]$. Choose $H_i$ equal to this constant. This gives $V_i=0$, $I=0$ and $s$ equal to the sum of one weight per time modulo one. In particular one can send $s\to-\infty$ at $I=0$ by decreasing a common weight. The low overlap is nonempty in each slot, so the prescription includes the occurrences at the endpoints in the indicated half-open interval in gap $i+1$. This also verifies the claim at zero directly.

It follows that $\alpha<1/J$ has infimum $-\infty$. For $\alpha\ge1/J$ the dual value is
$$
           \alpha(d-D(J-1/\alpha)).
$$
The primal is feasible by $d\le D(J)$ and is bounded below by $d/J$. Strong duality gives the claimed $s_0(d)$. This proves Theorem 1. $\square$

## 5. A second linear program at the full pressure of a finite list

At a common row time, the full signed weights may fail to give the best possible price estimate. The correction must also pass the horizontal comparisons immediately **before and after** that time. We give an exact limiting result at full pressure with recovery from below.

Suppose the limiting lists in §1 are supported in $[-R,R]$ for some fixed $R$, with regular limiting angles as in [ImplementRows §1](ImplementRows.md). In particular the different chains, including reflections, have disjoint angle orbits avoiding all the sites. The finite-grid centers and their physical positions are kept throughout. The limiting laws obey ImplementRows (1) by the actual long comparisons. For a construction starting directly from centers we assume these comparisons, the same center and limit conditions and $\mathcal L_k(Y_C)=O(1/k)$.

Take the common subdivision of OrderedPressure §3, using all the times at rows $-R<j\le R$ even when their weights are zero. Use all endpoint times and the usual copies by translation by one. Call a time **marked** if it comes from one of these rows. A marked time is distinct from every endpoint and belongs to a single chain $c$ up to lifts. At this time use **all** gaps containing it, even if some have no such row. These form a consecutive bounded string. In such a gap put $f_{it}=f_{cj}$ at the row, and zero if there is none. Use $t$ here as time, unrelated to square separation.

The variables are a slope parameter $s'$ and numbers $B_{i,L}$ for the open cells $L$ of gap $i$. At each marked time $t$ in gap $i$ insert two more numbers $B^-_{it}, B^+_{it}$. Under $(i,\tau)\mapsto(i+h,\tau-1)$ **all** the $B$ variables increase by $s'$. Impose the following linear conditions, with $L_-,L_+$ the two cells meeting at an internal time.
* At each unmarked internal time require $B_{i,L_-}\le B_{i,L_+}$. At each marked time require
$$
   B_{i,L_-}\le B^-_{it},\qquad g_{it}:=B^-_{it}-B^+_{it}\le f_{it},
                    \qquad B^+_{it}\le B_{i,L_+}.                 \tag{8}
$$
* On each cell in the low part of a gap, require $B_{i,L}\le B_{i+1,L}$. At each marked time in low require
$$
                      B^\pm_{it}\le B^\pm_{i+1,t}.                 \tag{9}
$$
* Put $I(B)=\sum_{i,L\ {\rm low}} |L|(B_{i+1,L}-B_{i,L})$, summed in one period, and require $Js'-I(B)\ge d$.

Minimize the linear functional
$$
        \mathscr P(B)=\frac{P_*}{e}s'
                          -\sum_{i,t\ {\rm marked}}\varphi_{c(t)}g_{it}.
                                                                    \tag{10}
$$
Every sum in (10) uses one period. Denote the minimum by $P_{\rm row}(d)$. Forgetting the two additional entries, the cell conditions are exactly those of the dual in OrderedPressure, since $B_{i,L}$ is the primitive there minus its linear part $s'\tau$. The jump bound is on the decrease across two cells. Conversely take the two adjacent cell values as the inserted entries at every mark. Thus the program is feasible exactly for $d\le D(J)$. It is bounded below by $P_*s_0(d)/e-\sum_{c,j}\varphi_c f_{cj}$ and attains its minimum by linear programming.

**Theorem 2.** Suppose $d=D(J)>0$ for the given finite regular lists.

1. For all packings with these extracted limits,
$$
   \liminf\mathcal E_k(C,Y)\ \ge\
                  \mathcal B+\frac{\mathcal Q}{8A_*c_1}P_{\rm row}(d).
                                                                    \tag{11}
$$
2. Along the same grids and at the same centers there are packings with these limiting laws, $\Gamma(\delta)/(Ge)\to d$, and **equality in the limit** in (11). For any sequence of required pressures strictly below $d$ by a fixed margin they can be taken strictly feasible for all sufficiently large grids.

In particular this computes a limiting cost at the maximal pressure of the given law, approached from below. It does not assert a strict improvement at the unknown finite-grid maximum. The lower bound also holds for $0\le d\le D(J)$ if $\operatorname{ess\,inf}_{\rm low}V=0$. The construction works for any feasible table at a positive target with an arbitrarily small reduction of the target.

### 5.1 Necessity of the inserted entries

Take $s'=s_Y$ and define $B_{i,L}$ to be the mean over the cell in the variable $\tau$ of
$$
             v((i+1/2)z+e\tau)/\mathcal Q -s'\tau .
$$
Include any common half-period in the argument. These values have the translation rule above. The function being averaged is nondecreasing between marks by §4. The cell comparisons follow from $V\ge0$ on low, and
$$
            I(B)=L/(\mathcal Q Ge),\qquad Js'-I(B)=d .
$$
On the right $L$ is the integral in (3).

Consider a fixed marked time $t$. Choose grid indices $I_i$ in all its gaps related by $I_{i+1}=I_i+Z$, using one actual $TC+jT$ at a row of the chain starting at $C$. Every other row in that string occurs within bounded offset of this choice in its own gap by the one-step difference $Z-T=1$. All these samples have physical limits $(z_{c,x},-z_{c,y})$. They stay in compact gap interiors since the time is marked. Use $B_I^{\rm grid}=N(f_I-f_I^0)$ from PressureRecovery, with $f^0$ the unsplit primitive. After extraction set
$$
       b_{i,n}=\lim_k B^{\rm grid}_{I_i+n}/\mathcal Q-s't
                            \quad(n\in\mathbb Z),\qquad
                   B^\pm_{it}=\lim_{n\to\pm\infty} b_{i,n}.
$$
These iterated limits exist by the local supremum and variation bounds. There is no uniform convergence assertion at a jump.

The decrease between the two limits is at most $f_{it}$. Indeed sum the diagonal inequality over a fixed interval of offsets containing the whole finite group of conjugate penalties. In the limit their sum divided by $\mathcal Q$ is $-f_{it}$, and there are no other contributions to this right side. More explicitly, the conjugates of starts $I_i+n$ move by $T$ per offset and start within a bounded translate of $C$ by $1,T$. Only the short rows of this chain in that gap can give a nonzero limiting penalty. The short rows from other chains are separated by regularity of the limiting angles, and the remaining penalties off the slowly growing cutoff tend uniformly to zero by PressureRecovery §3. Equivalently one can first keep a fixed cutoff containing the support and then use the vanishing absolute tail there. Let the offset interval grow to obtain the middle inequality in (8).

To compare to the preceding cell mean, sum on the diagonal from a compact subinterval of that cell up to $I_i-n$ with $n$ large and fixed. There are no finite nonzero row penalties between these samples. For the part off the short rows, PressureRecovery (7) holds uniformly on intervals. The remaining short-row tail is $o(1)$ in absolute sum since all limiting nonzero rows are retained. Thus after subtracting the slope $s'$ the increase is at least $-o(1)$, using $\sigma\ge0$. Average at the starting end, pass to the limits, and exhaust the cell using $v\in L^1$. This gives the first inequality of (8). Starting at $I_i+n$ proves the last one. The same derivative argument at unmarked internal times gives the required monotonicity.

For (9) the two **paired** differences in the horizontal inequality must be separated. Suppose, for example, that $B^-_{it}-B^-_{i+1,t}>\eta>0$ in a low comparison. For any large fixed $m$ this gives
$$
            \nabla_Z B^{\rm grid}_{I_i+n}<-\mathcal Q\eta
                                \qquad (-2m\le n<-m)
$$
on all sufficiently large grids depending on $m$. Choose a nonnegative continuous piecewise linear weight $\xi_0$ supported in a compact low set off the cuts, with positive integral and
$$
               \int\xi_0 V<\mathcal Q\eta\int\xi_0/2 .
$$
This is possible by the zero essential infimum from (7), using an interior Lebesgue point. At all starts $I=I_i+n$ in this block with $\xi_0(TI/N)>0$, the four primitive values are locally bounded and both reference long labels are low. These starts are physical by the interior physical limits. Hence $\nabla_Z B^{\rm grid}_{TI}\ge\mathcal Q\eta-o(1)$ by PressureRecovery (6).

Multiply by $\xi_0(TI/N)$ and average over the block. The arrays $\xi_0 \nabla_Z B^{\rm grid}$ have uniformly bounded variation on the phase circle and their normalized sums tend to $\int\xi_0 V$ by local $L^1$ convergence. The sampling error of such an average is $o_{m\to\infty}(1)$ in the limsup over grids. Indeed the sampled phases have step $T/N\to z$, with discrepancy tending to zero uniformly in the initial phase in this order of limits. This follows by bounding each nonconstant Fourier mode by a geometric sum, then bracketing intervals from a fixed fine subdivision. Summation by parts gives the estimate for bounded variation. The inequality for the averages contradicts the choice of $\xi_0$. Use $m\le n<2m$ on the positive side. This proves (9) without imposing a separate unpaired horizontal inequality on the finite packing.

Finally, in (4) keep the mass itself at every group $I_i+n$, $-m\le n<m$, including groups without a row. These finitely many blocks are disjoint and avoid the bounded offsets of the centers for sufficiently large grids, by regularity and PhysicalPrices. For fixed $m$, their signed mass times $N$ is the change of $B^{\rm grid}$ across the block. The absolute scaled mass there is bounded by the local variation estimate. All their prices in (5) tend to the same $\varphi_{c(t)}$ in a time string. Letting $m\to\infty$ after the grid limit gives $-\mathcal Q\sum\varphi_{c(t)}g_{it}$ in place of the signed row term in (6). The regular contribution is unchanged since finitely many samples were removed at each fixed $m$ and all nonzero limiting row penalties lie inside the blocks for large $m$. This proves (11).

### 5.2 Recovery with prescribed prices

Start at a feasible solution of (8)–(10), and prescribe a positive target strictly below $d$. We first obtain strict room at rows and in all horizontal comparisons at a cost tending to zero with the strictification. For example use a small positive mixture of the $B$ variables with a table having $B_{i,L}=iC$ plus a large positive step at every marked time already passed inside gap $i$. Use its adjacent values as the inserted entries. Take each step larger than all absolute weights plus one, and $C$ larger than all sums of steps in one gap plus one. This respects the lift with slope parameter $h C$, has strict room in the middle inequality of (8) and in both types of horizontal comparison. Take the mixture small enough that $Js'-I(B)$ remains strictly above the target. Then mix each column law with a still smaller fraction of the uniform law on $[-R,R]$, increasing $R$ in advance to at least one. The strict row inequalities persist, as do the low comparisons of ImplementRows (1). The strict uniform component protects all finite transitions, including both ends of each string, by ImplementRows §2. Constants below may depend on these fixed mixtures.

We construct the primitive correction $\chi$ of ImplementRows §3. In a slot start with the function $\mathcal Q(s'\tau+B_{i,L})$. At a marked time replace the change across it by three successive changes of its constant part, according to
$$
              B_{i,L_-}\ \longrightarrow\ B^-_{it}\
             \longrightarrow\ B^+_{it}\ \longrightarrow\ B_{i,L_+}.
$$
Only the middle change can be negative. Put it on the actual conjugate steps of ImplementRows (5), dividing the increment $-\mathcal Q g_{it}$ among them with fixed positive room above each individual diagonal penalty. This is possible by (8), including the small change of the laws. In the absence of a row use one step at the corresponding translated position. The middle changes are aligned as in ImplementRows §3.1. The rows in a string occupy a consecutive subinterval of its slots since the offsets range over consecutive integers and the gap endpoints are nonincreasing. Use horizontal translates from the nearest end for the other slots. Between two successive actual rows the one-step mismatch and all intermediate samples of the transitions are protected in both directions by the strict core margins, as in that proof. For every other comparison across these middle changes one uses the common side in (9).

The first and third changes are nonnegative. Put them at common times just before and just after the group, respectively, by exact horizontal translation across all its slots. Use the same rule for unmarked interior increases. The generating step for each of these changes can be chosen at a physical price tending to **zero** in (5), moving it in a time interval tending to zero. Indeed along steps of $1$ the physical motion on scale $k$ approaches the line of velocity $(1/s,1)$, dense modulo one. On a sufficiently long fixed segment of this line, uniformly in its initial point, one can come within any fixed positive tolerance of a prescribed minimum of $\Phi$. This follows by compactness from density, or by making integer turns in the second coordinate. Hence any block of steps of length $\gg k$ with length divided by $k$ tending to infinity suffices, by taking the tolerance to zero slowly. All boundedly many horizontal translates by $Z$ have the same limiting physical price. The left and right shifts use disjoint such intervals and the rows keep their actual positions. These extra changes leave the horizontal comparison valid by the corresponding cell and inserted-entry inequalities.

Here are details at endpoints and in the return to the grid. Use the grid times of PressureRecovery §6.1, with $z'=Z/N,e'=hz'-p$. They are unchanged by horizontal translation to the next slot. Choose a width $\epsilon_k\downarrow0$ dominating all the time errors at the finite list of endpoints and marks, with $k\epsilon_k\to\infty$. Different limiting times in the working lifts have fixed positive gaps. Near each limiting left endpoint take the interface to the middle at distance between $\epsilon_k$ and $2\epsilon_k$ inside, common for all equal left endpoints, and likewise for right endpoints. Choose these interface steps with price tending to zero by the preceding argument. Use the same slope and extreme constants inside the strips, increasing along runs of identical endpoints as in ImplementRows §3.2. Make the interface steps positive. At the reset steps themselves the price in (5) tends to zero since the centers approach physical minima. Any unmarked interior change coming from an endpoint in a different gap may be shifted by less than $\epsilon_k/2$ to attain zero limiting price, with common horizontal translations. This preserves all middle comparisons. In fact if a comparison starts or ends at that time it has a sample inside a strip, and otherwise both neighboring cells satisfy the comparison. A target in a left strip forces a source in a left strip with the same limiting left endpoint, using monotonicity of the actual endpoints and the common interface. Likewise a source in a right strip forces its target to be in the corresponding right strip. Thus the extreme constants give strict room on every comparison involving strips. The shifts at marked times can also be made within $O(\epsilon_k)$ of the limiting times. All prescriptions are made once per time modulo the lift.

Take the odd part. This preserves the row and paired length bounds as in ImplementRows, and the linear price by $P_{-1-I}=P_I$. The corrections are bounded in supremum and total variation. In the notation of ImplementRows (7) one now has
$$
       \beta_k=\mathcal Q s'/e',\qquad
       \bar L_k=\mathcal Q Ge I(B)+o(1) .
$$
Indeed the changed times and strips have vanishing length and the regular low horizontal differences are $\mathcal Q(B_{i+1,L}-B_{i,L})$. This gives the required strict pressure margin. Add $\chi/N+p'$ to the core primitive with $\nabla p'_I=(R_{TI}-\bar L_k)/N^2$ as in ImplementRows §3.3. The same physical length argument gives a strict packing for the prescribed lower target. In particular the core has a fixed positive mass at every reset, all intermediate samples used for the row changes have the stated long margins, and the other horizontal comparisons at zero core sum have strict correction margins. Normal retreats vanish.

For its price use the two-sided calculation of §2, which applies directly by the $O(1/N)$ total change in signed masses, the fixed support and bounded $k\Psi_{C_i}$. The correction $p'$ costs $o(1)$ in $\mathcal E_k$, since $R$ has bounded variation and the normalized sum against the conjugate physical price equals its mean times $P_*$ up to $o(1)$ by the interval estimate of §3 and summation by parts. The linear increments of $\chi$ cost $P_*s'/e$ in the units of (10). All increases placed at cheap physical positions and the resets cost $o(1)$ in those units. The middle changes give precisely $-\sum\varphi_{c(t)}g_{it}$, since every actual step used in such a change has that limiting physical price. The local part is (1) for the mixed laws. In this calculation one can use $(P_I-\min P)/\ell$ for the correction, since the change of mass in each arc is $O(1/N)$ and the center prices are bounded.

Let the target tend to $d$ from below and take the mixtures to zero by diagonal selection on the given sequence of grids. The correction arrays can be chosen with uniformly bounded supremum and variation for the fixed table, since the slope, the jumps and the strip constants can all be kept bounded. Thus the new packings still have $\mathcal L_k=O(1/k)$ and the prescribed limiting laws at the given centers. In applying the upper bound of OrderedPressure, a change of median by a bounded amount merely reindexes the offsets. The original centers can be kept in the extraction since the laws have fixed support, the added mass tends to zero and the other margins diverge. At $d=D(J)$ this bounds the limit superior of their actual pressures by $d$, giving the assertion. $\square$

The finite program records differences that can be missed by a comparison using only the total row weights. It requires regular limiting angles for the second theorem. At a collision of different orbits even a vanishing time interval between two row groups may span only $O(k)$ steps. A step with price tending to zero has not been proved available there. Also a limit with recovery from below cannot distinguish a true jump from rapid continuous loss on a smaller interval.

## 6. Independent finite checks

From the repository root, with NumPy and SciPy installed, run

~~~
python3 -B scripts/peak_paths/remote_prices.py
~~~

The [script](../../scripts/peak_paths/remote_prices.py) uses 150 synthetic integer tables. An independent dynamic program integrates signed cuts at every integer height. The height function is affine between consecutive integers here because the time marks, sites and endpoints are integral, so all the events in the cut integral change order only at integers. The ratio defining $s_0$ is monotone or constant on each such interval. On the final piece its supremum needs no additional endpoint since $d\le D(J)$.

For the 73 tables with positive full-height value the script checks the slope program against that calculation at the maximum and at half that pressure. It also checks (8)–(10) at both targets. Every one of the 292 minimizations has both a feasible primal and a matching feasible dual verified by rational arithmetic. The numerical solver only proposes witnesses. The bound with inserted entries strictly improves on the separate slope and full signed-weight bound at maximum pressure in 64 tables. These tests use abstract weights and prices, with no claim of being limiting square configurations. The analytic results above do not depend on numerical optimization.
