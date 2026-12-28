# Paired sampling and concentration of the minimizing cuts

This note reduces the pressure error at the finite angles from order $(\log k)/k$ to order $(\log k)^2/N$ unless the minimizing cuts have an additional degeneracy. A single interval of positive length carrying positive test deficit suffices. It may be in just one gap. In particular the new error applies whenever the limiting row orbits are disjoint, even if rows meet sites in the limit. The proof uses the ordinary horizontal comparisons twice, first in the correction, then on the **product** of two weights in the dual inequality.

## 1. Statement

Use the small-loss range (1) of [PricedRows](PricedRows.md). Take the centers and extractions of that result. In [GridPressure](GridPressure.md) the table uses $S^k,y^k$, and the laws $u$ have fixed support radius $R$. For this note we may make a further $O(1/k)$ change to the cumulative laws of the intermediate packing $Y'$ in PricedRows, with a possible increase of the fixed radius. We specify it below. All conclusions of PricedRows continue to hold. Write
$$
             D_k=D(S^k,y^k,u),\qquad b_k=(\log k)^2/N .
$$
Distinguish this $b_k$ from entries of a grid primitive. Use the time coordinate $\tau$ of [OrderedPressure](OrderedPressure.md). Mark the times of **all** these rows with $-R<j\le R$, and repeat by unit translations. The distinct marks subdivide the time line into cells. Endpoints of gaps do **not** subdivide the cells in this definition.

For a test $U$ of OrderedPressure (3), the deficit in slot $i$ is the nonnegative measure
$$
                 d\nu_i(\tau)=\big(1-U_i'(\tau)\big)\,d\tau
                    \quad(A_i<\tau<B_{i+1})
$$
extended by zero. It has total mass $a+S_i^k-S^k_{i-q+1}\ge a>0$. Let
$$
        \Delta(U)=\max_{i,L}\min\{|L|,\nu_i(L)\},                 \tag{1}
$$
over slots and cells modulo lifts. This number uses a finite table. In particular the masses on its cells depend just on endpoint values, inserting the low endpoints if necessary. Let $\mathcal D(U)$ be the test value $\sum f_p(U_i-U_{i-1})(\tau_p)$ on the finite data.

**Theorem 1.** On the indicated sequence there is a fixed constant $C$ such that every test satisfies
$$
          \frac{\Gamma(\delta(Y))}{Ge}
                 \le \mathcal D(U)+\frac{C b_k}{\Delta(U)^3}.     \tag{2}
$$
Consequently if the pressure of the actual packing exceeds $D_k$ by more than any fixed multiple of $b_k$ along a subsequence, **every** minimizing test has $\Delta(U)\to0$ there. The same conclusion holds for tests within $O(b_k)$ of the minimum. On every slot their full deficit, up to $o(1)$, then lies in cells collapsing between rows of different chains. In particular in the absence of a collision between different limiting row orbits,
$$
                    \frac{\Gamma(\delta(Y))}{Ge}
                               \le D_k+O((\log k)^2/N).           \tag{3}
$$
As before $Y$ is the original packing, including the allowed near optimizers and competitors for strict traces. The lower construction at the same table has error $O(1/N)$.

Indeed a limiting coincidence of different marks from one chain would be an exact equality already, by irrationality of $z$ in the slot lifts. There are boundedly many cells meeting each slot. A minimizing test exists by finite linear optimization and interpolation in OrderedPressure §3. If the marks are separated by a positive constant in the limit, the mass lower bound in each slot gives a uniform positive lower bound in (1). The same argument proves the stated concentration consequence of (2). We now prove the estimate.

## 2. Refining the finite core

Take $Y'$ of PricedRows §3, with the **original** adjusted centers. Thus it has at least the original separation, and for $b=f-f^0$ at $Y'$
$$
                  \sum_{d(I)>R_0}(|b_I|-K_0\log k/N)_+=O(1/k).
                                                                    \tag{4}
$$
We may use the constants of PressureRecovery and PairedCorrection for this packing. The medians need not coincide exactly with the adjusted centers. In particular (5) of FiniteRecovery holds with those centers, and its cumulative functions are monotone. For each fixed $c_0>0$ we have
$$
                    \sup_{d(I)\ge c_0 k}|b_I|=O_{c_0}(\log k/N).
                                                                    \tag{5}
$$
Average (4) over at least $c_0 k/3$ offsets back toward the center on the same side, using that monotonicity up to errors $O(1/N)$.

We detail the changes to the proof of [FiniteRecovery §§2–4](FiniteRecovery.md) needed at this scale. Put
$$
   \tau=C_0 b_k+4\rho,\quad
    r_I^0=(|b_I|-K_0\log k/N)_+,
$$
where $\rho$ is the $(A_0+1)$st largest $r_I^0$ and $A_0>h(2R_0+3)$ is a sufficiently large **fixed** integer chosen below. In particular $\tau=O(1/k)$ by (4). Use the tilt and trimming (7) of FiniteRecovery with $\lambda_i$ increasing within each half by $C_2\log k/N$, centered to respect reflection. Only a fixed number of cumulative entries survive on either side of a center. Indeed a surviving tail requires $|b_I|\ge 3\tau/4-O(1/N)$, hence $r_I^0>2\rho$ on all such entries, which are consecutive on each side. Take a fixed radius $R$ including them. At their short and long tests the conjugate endpoints are at distances at least $c_0 k$ from the centers by PhysicalPrices. Thus (5) suffices for this tilt, with $C_2$ sufficiently large. In detail, for a conjugate with low binary label the original long difference at the affected start is bounded below by $-C_3\log k/N$ by the horizontal comparison. Use the same truncation on the two cumulative functions after tilting. High conjugates allow any difference, and the links between halves have diverging margins. The new laws satisfy the comparisons on the table by the angular margins of GridPressure §1. This changes the finite laws by $O(1/k)$ from directly clamping at a sufficiently large fixed radius. The constants of the tilt can be fixed independently of $A_0$ because bounded shifts have the same physical exclusion after decreasing $c_0$ once.

Write $H^c$ for the tilted short labels and $D_I^c=\theta'_k\mathcal G(H^c_{TI})$. Fix any sufficiently small $\xi>0$. For $K$ between $(K_0+1)\log k$ and $C_4\log k$ define
$$
   t_I=[b_I]_{K/N},\quad r_I=[b_I]_\tau-t_I,\quad
   R_1=\sum|r_I|,\qquad
     L_v=\sum_I\theta'_k(A-2H_I^0)(v_{I+T}-v_I).
$$
As usual $[\,]_x$ denotes clipping at $\pm x$. We claim that one can take $K$ so that
$$
 \begin{split}
   L_r&\ge c_5 R_1-O(\xi R_1)-C_\xi\tau,\\
   \nabla\chi_I&\ge\beta/N+D_I^c\quad(I\ne C_i),\\
   \nabla_Z\chi_I+\nabla_Z\chi_{TI}&\ge -C_6\xi R_1-C_\xi\tau
                                         \quad\text{on eligible pairs},\\
   \frac GN\sum_{Y_I^0=0}\nabla_Z\chi_I
        &=L_t+O(\xi R_1)+O_\xi(\tau),\qquad
                \|\chi\|_\infty+\operatorname{Var}\chi=O_\xi(\log k),\\
   \beta&=\mathcal Q\Gamma(\delta(Y'))+L_t+L_r .
 \end{split}                                                       \tag{6}
$$
The constants multiplying $\xi R_1$ and those in $O_\xi(\tau)$ here can be taken independent of $A_0$. We explain the estimates to ensure this order of choices.

Use $n_K=\#\{|F_I|>K-C_7\}$ with $F_I=Nb_I$ and $C_7$ covering the fixed shift from PairedCorrection. The geometric decrease argument of FiniteRecovery (11) gives $n_K/N\le\xi R_1+\tau$ in the indicated range, since $\log(1/\tau)=O(\log k)$ and $N\tau\gg\log k$. The first inequality of its (10), unchanged, gives the first assertion of (6). For the second inequality in (10) the new errors have the following bounds.

* The tilted comparison (9) there costs $O(\tau+n_\tau\log k/N)$ where $n_\tau=\#\{|b_I|>\tau/2\}\le 3R_1/\tau$. The same proof works because $K/N=o(\tau)$ and each tilt has size $O(\log k/N)$. In particular the last term is $o(R_1)$, uniformly for $C_0\ge1$. The difference of the squares still costs $O(\tau)$ in absolute sum.
* The mixing error for $t$ is $O(K\log N/N)=O_\xi(\tau)$ by the variation estimate there. The fixed-block mixing for $r$ costs at most $\xi R_1+C_\xi\tau$. The diagonal coefficient error is $O(1/N)$ in sum.

Thus the interval error in PairedCorrection (1) with required increments $\beta/N+D_I^c$ is $O(\xi R_1)+O_\xi(\tau)$. The sum of their absolute values is bounded independently of $A_0$ by the original moment bounds and the contraction of the cumulative tails in trimming. This also fixes $C_7$ before selecting $K$. The lemma now gives the first two increment assertions in (6) and the variation bound. For the mean use its normalized absolute error $O(\xi R_1)+O_\xi(\tau)$ relative to $Nt$, with the bound on $n_K/N$. Use GridPressure (7), including the $O(K/N)$ difference between binary short and long cuts and the change of step. This proves (6). In this comparison the number of cuts for the **binary** reference is fixed by the seed, independently of the profile radius.

Finally, if $4\rho>C_0 b_k$, then
$$
                            R_1\ge A_0\,\tau/16                   \tag{7}
$$
for all large grids. Indeed $K/N=o(b_k)$ and $\tau<8\rho$, so every one of the first $A_0$ indices contributes at least $\tau/16$. Otherwise $\tau=O(b_k)$. This will absorb the errors in (6).

## 3. Putting large negative slopes on the walls

Write $\delta=\Delta(U)$. We may suppose $\delta\ge k^{-1/2}$. Otherwise (2) follows already from GridPressure (2) because the change to the fixed laws is $O(1/k)$ at a bounded number of rows. We will use a test allowed to have downward jumps. All identities with its derivative below are finite summation or Stieltjes identities, not an extension of the limiting inequality by weak convergence.

At the marks keep $W_i(\tau)=U_i(\tau)-\tau$ for every slot, including values on constant extensions. These arrays are nondecreasing in $i$, nonincreasing in time and satisfy the common lift rule. Between each two distinct consecutive marks proceed as follows.

* If the length is at least $\delta$, interpolate $W$ linearly.
* Otherwise hold its left value, jump down at one common time for all slots, then hold the right value. Choose the time among $(dk)/E'$ with integral $d$ and $E'=hZ-p_0 N=Ne'$. Include a fixed buffer in index units at both ends sufficient for all the actual steps of the groups. Require physical starts $O_i+dk$ for every relevant slot, where $O_i=(i+1/2)Z$. This is possible by WallSampling §3 and the mark separation in GridPressure §1, and can be repeated with the lift rule.

Apply pointwise clipping to the resulting $W_i$ between
$$
              [S^k_{i-q+1}-a]_\tau,\quad [S_i^k]_\tau,
          \qquad [v]_\tau=\max(-\tau,\min(v,J-\tau)).
$$
Here the subscript $\tau$ in this displayed notation denotes the moving interval, as in OrderedPressure §4. Both bounds respect the two orders and lifts. Clipping preserves mark values since the original test satisfies the bounds. Then $U_i=W_i+\tau$ satisfies (3) of OrderedPressure with downward jumps allowed and with unchanged values at the marks. The total deficit of a slot on any mark cell has not changed. Indeed it is the length inside low minus the increment of $U_i$ on the whole cell, since $U_i$ is constant off low. In particular a cell of length at least $\delta$ has deficit at least $\delta$ on some slot, without an atom there.

For actual sampling repeat just the clipping of the interpolants with $S'_i$ in place of $S_i^k$ and $a'=l'-J$, $l'=(c'-qz')/e'$ using $hc'-qp_0=1$. The bounds change by $O(1/N)$, uniformly. Thus the same nonsingular cell has deficit at least $\delta-O(1/N)$. Write $\widetilde U$ for this last test, with the **actual** site midpoints and low gaps. At the phase sample $y=(i+1/2)z'+e'\tau$ use
$$
   G'=1/(J(e')^2)=G+O(1/N),\qquad
     C(y)=G'e'(\widetilde U_i-\widetilde U_{i-1})(\tau),\qquad
                  dw(y)=G'e'\,d\widetilde U_i(\tau)
$$
in gap $i$. Define $C=0$ on the sites and $dw=0$ on high. This is consistent since the clipped test is constant outside low and has no jumps at its own low endpoints. More precisely a jump at the left endpoint is ruled out by nonnegativity and the left extension by zero, and one at the right endpoint by the upper bound $J$ and its right extension. As in OrderedPressure §2, $\int C=1$ by telescoping, $C\ge0$, and
$$
            dC=dw-dw(\cdot-z'),\qquad
       d\mathfrak n=G'\mathbf1_{\rm low}\,dy-dw\ge0.              \tag{8}
$$
The translated derivative in (8) denotes translating the measure forward by $z'$. The verification at jumps is the same as for slopes: on translating an adjacent slot the time is unchanged when the source is low, and the derivative vanishes otherwise. Both differences defining $C$ tend to zero at its gap ends by the bounds there. All variations and total masses in (8) are bounded by constants depending only on the seed, since the upward slopes are at most one and time lengths are bounded.

The nonnegative measure $\mathfrak n$ consists of atoms at the chosen **physical self-conjugate** starts, and a density $v(y)$, supported on low. The atoms are at index points $I/N$ with $I=O_i+dk$. For the density,
$$
            \|v\|_\infty+\operatorname{Var}v\le C_R/\delta,
                            \qquad \int v\ge c_8\delta .          \tag{9}
$$
On the larger cells use linear interpolation over length at least $\delta$ with bounded endpoints in the relevant lifts, and on the smaller cells use constant $W$ away from the jump. The clipping introduces only a bounded number of additional affine pieces on each. This proves the first bound. The second follows from the nonsingular cell above. We choose the values of $v$ at its breaks by one-sided limits, setting it to zero on endpoints of low. Its total integral has an upper bound independent of $R$.

## 4. Paired sampling of the density

View $\chi$ as a step function on cells of width $1/N$ centered at $I/N$. Write
$$
      V(y)=\chi(y+z')-\chi(y),\quad V_I=V(I/N),\quad
                 A_I=v(I/N),\quad m=N^{-1}\sum_I A_I .
$$
Thus $V_I=\nabla_Z\chi_I$ and the paired bound of (6) is $V_I+V_{TI}\ge-\varepsilon$ at eligible pairs, with $\varepsilon=C_6\xi R_1+C_\xi\tau$. Enlarging by fixed factors in $\varepsilon$ is harmless, independently of $R$. The atomic contribution to $\int V\,d\mathfrak n$ is at least $-O(\varepsilon)$ by self-conjugacy. We prove
$$
                     \int v V\ge -O(\varepsilon)
                              -O_{\xi,R}(b_k/\delta^3).           \tag{10}
$$
The leading $O(\varepsilon)$ constant does not depend on $R$ or $\delta$.

The step convention and (9) give $m\ge c_8\delta/2$ for all large grids, and $m=O(1)$ uniformly since $\delta\ge k^{-1/2}$. Use the weight $A_I A_{TI}\ge0$. When nonzero, both arguments are low, though the start need not be physical. We have
$$
  \sum_I A_I A_{TI}(V_I+V_{TI})\ge
    -\varepsilon\sum_I A_I A_{TI}
        -O_{\xi,R}((\log k+k\varepsilon)/\delta^2).              \tag{11}
$$
For completeness, the nonphysical starts satisfy $I\equiv -1\bmod M$. The set is invariant under $T$ and has spacing $M$. A low start there has a physical self-conjugate start in the same low interval within $3k$ indices unless within $3k$ of an endpoint. Indeed the multiples of $k$ are self-conjugate and two successive ones cannot both be excluded. At the new start (6) gives $V\ge-\varepsilon/2$. Transfer to the old start by variation within $3k$ steps. These intervals have bounded overlap, the total variation of $V$ is $O_\xi(\log k)$, and the bounded number of exceptional starts cost the same order by the supremum bound. The sum of the negative parts over the missing low starts is therefore $O_\xi(\log k+k\varepsilon)$. Apply this to both coordinates and use (9) to obtain (11).

By $T^2=1$ the two sums on the left of (11) agree. The bounded-type discrepancy estimate of MovingPeak (6) gives
$$
 \begin{split}
  \sum A_I A_{TI} V_I&=m\sum A_I V_I+
                              O_{\xi,R}((\log k)^2/\delta^2),\\
       \sum A_I A_{TI}&=N m^2+O_R((\log k)/\delta^2).
 \end{split}                                                       \tag{12}
$$
Indeed use the grid step function with values $A$ and multiply by $AV$ or $A$ using summation by parts. Divide (11) by $2Nm$. In using the cost of the nonphysical starts, the term $k\varepsilon$ may be omitted from the error by treating their $\varepsilon$ bound as part of the first term of (11): the transfer above gives $-\varepsilon/2$ at each coordinate **plus** a variation cost. At the exceptional starts the negative parts are covered entirely by the supremum bound. Thus the first term on the right of (11) and the variation term $O_{\xi,R}(\log k/\delta^2)$ alone suffice. Since $\varepsilon=O(1)$, (12) proves (10) after an additional $O_{\xi,R}(\log k/(N\delta))$ error for the integral of the density against the step function. In the leading term we used $\varepsilon m=O(\varepsilon)$ with the uniform upper bound on $m$.

## 5. Diagonal summation

The measure $d\chi$ has jumps at $(I+1/2)/N$, while all atoms of $dC$ are at ordinary sample points $I/N$. There are no shared jumps. At a reset $C$ is zero by the definition with $S'$. At any of the finitely many sampled steps in a group the value of $C$ differs from $Ge(U_i-U_{i-1})(\tau_p)$ for its mark by $O_R(1/(N\delta))$. The phase of such a step differs from the marked position in time by $O_R(1/N)$, and all jump locations have a sufficient buffer. Between them the absolute slopes are $O_R(1/\delta)$ and the final clipping changed the mark value by $O(1/N)$. The group sum is $-\mathcal Q f_p+O(1/N)$ as in GridPressure §4. Using (6), the mean of $C$ and its bounded variation we obtain
$$
 \begin{split}
  \beta-\mathcal Q Ge\,\mathcal D(U)-O_R(1/(N\delta))
     &\le\int C\,d\chi=\int V\,dw\\
     &\le L_t+O(\xi R_1)+O_\xi(\tau)+O_{\xi,R}(b_k/\delta^3).
 \end{split}                                                       \tag{13}
$$
Here the second line follows from (8), (10), the atomic estimate and the low mean in (6). Low endpoints are cell boundaries, and replacing $G'$ by $G$ costs $O_\xi(\log k/N)$ at most. The coefficient of $\xi R_1$ and the constant in $O_\xi(\tau)$ can be taken independently of $A_0$ by §4. All errors involving the number of rows or subdivision cells were kept in the last term.

Insert the lower estimate for $L_r$ in (6) and choose $\xi$ sufficiently small to retain at least $c_5 R_1/2$. Now choose $A_0$ sufficiently large to absorb the $O_\xi(\tau)$ term by (7) whenever $4\rho>C_0 b_k$. Otherwise this term is $O_\xi(b_k)$. This gives (2) since the original separation is no greater than $\delta(Y')$. Here $\delta(Y')$ in the separation notation denotes the actual minimum distance, distinct from the test parameter in §3. The $O(1/k)$ change in the laws costs $O(1/k)$ or less in price units, and the lower recovery still uses GridPressure §5. This proves Theorem 1. $\square$

The result controls an error in **pressure** using the geometry of a minimizing test. It does not assert that all such tests have a diffuse part. The exceptional case requires concentration in each slot, a stronger condition than the coincidence of two arbitrary rows.

### Integer regression

Run
~~~sh
python3 -B scripts/peak_paths/paired_tests.py
~~~
This checks the two orders, the common lift, both endpoint conditions and conservation of deficit on every cell of a rational interpolation, including its atomic part. There are 270 synthetic tables, 288,176 samples and 3,466 downward jumps. This is an arithmetic check of §3 only.
