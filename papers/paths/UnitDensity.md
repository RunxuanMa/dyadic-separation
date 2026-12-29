# Unit density and the integer constraints from concentrated cuts

We sharpen the denominator in the paired test from the cube of the spread to its **first power**. At the scale of a displacement across a physical band, exceptional tests then force exact relations among integer centers, with only polylogarithmically many possible constants per relation. The relations can involve reflected chains.

## 1. The estimate

Use all hypotheses, extractions and the refined laws of [PairedTests §§1–2](PairedTests.md), including $4\mid h$, $h>4$, and the small-loss range of [PricedRows](PricedRows.md). Put $b_k=(\log k)^2/N$. Write $d=\Gamma(t)/(Ge)$ for the input pressure and $d_Y=\Gamma(\delta(Y))/(Ge)$ for the actual pressure, with $Y$ the optimizer or allowed approximation, including those for the strict trace. Write $\mathcal D(U)$ for the signed test on the finite laws and $D_k$ for its minimum.

Use the same **mark cells** as PairedTests. Take all the rows in the fixed finite list, including the zero weights, repeat the times by unit translations, and use consecutive distinct times as endpoints. Gap endpoints do not split cells. Write
$$
  I_i=(A_i,B_{i+1})=(-S_i^k,l-S^k_{i-q+1}),\qquad
  d\nu_i=\mathbf1_{I_i}(1-U_i')\,d\tau,\qquad
  \Delta(U)=\max_{i,Q}\min(|Q|,\nu_i(Q))
$$
over mark cells $Q$ and slots $i$ modulo the common lift. Here $U$ satisfies (3) of [OrderedPressure](OrderedPressure.md). In particular $\nu_i(I_i)=a+S_i^k-S^k_{i-q+1}\ge a>0$. The number of cells meeting any slot is bounded. All cells have length at least $c_0/k$ by [GridPressure §1](GridPressure.md) and at most one. We take the fixed radius at least one. Consequently $\Delta(U)\ge c_1/k$ with constants independent of $U$.

**Theorem 1.** For every such test,
$$
                 d\le d_Y\le \mathcal D(U)
                         +C\,b_k/\Delta(U).                       \tag{1}
$$
The comparison with $d$ uses a packing feasible at the indicated separation. No positivity of the signed weights is required.

## 2. Interpolation with a prescribed wall

On a cell $(L,L+r)$ choose one common interior wall time $L+w$, $0<w<r$, as in PairedTests §3. Namely it is a multiple of $k/E'$ with $E'=hZ-p_0N$, all needed starts $O_i+(L+w)E'$ are physical and there is a fixed buffer for the row groups at both ends. This is possible by [WallSampling §3](WallSampling.md), with the same choice on translated cells under the common lift.

Keep the original values of $W_i=U_i-\tau$ at the marks. In one slot write $u=W_i(L)$ and $v=W_i(L+r)$, so $u\ge v$. At $x=\tau-L$ take
$$
 F(x)=\max(v,u-x),\qquad
 W_i^0(L+x)=
 \begin{cases}
    F(x)&0\le x<w,\\
    \min(F(x),v+r-x)&w\le x\le r .
 \end{cases}                                                     \tag{2}
$$
It has the prescribed endpoints, is nonincreasing, is nondecreasing in both $u,v$, and commutes with joint translations of the values. Thus both orders and the common lift hold. The slopes are zero or $-1$ and the downward jump has size $(u-v-r)_+$. The moving bounds $-\tau\le W_i^0\le J-\tau$ hold. Indeed $u-x\ge-\tau$, $v+r-x\ge-\tau$, and both $u-x$ and $v$ are at most $J-\tau$. Clip to the two further bounds
$$
         [S_{i-q+1}^k-a]_\tau,\quad [S_i^k]_\tau,\qquad
            [b]_\tau=\max(-\tau,\min(J-\tau,b)).
$$
This preserves the orders, lift, slopes and mark values. Denote the resulting function plus $\tau$ by $\widehat U_i$. In $I_i$ the two additional restrictions beyond the moving bounds are static. Outside $I_i$ the two bounds coincide and force the required extension.

The deficit of $\widehat U_i$ on this cell has **density zero or one** off the wall, and its diffuse mass is exactly
$$
                              \min(r,\nu_i(Q)).                  \tag{3}
$$
Indeed its total is unchanged, since that total is $|Q\cap I_i|$ minus the increment of $U_i$ between the marks. There can be no downward jump at a low endpoint by the extensions and $0\le\widehat U_i\le J$. For a cell contained in low, both endpoints lie between the static bounds and (2) stays between $u$ and $v$. The total is $u-v$, and subtracting $(u-v-r)_+$ gives (3). If the cell meets the left endpoint from outside then $u=-L$, hence $u-v\le r$. At the right endpoint from outside one has $v=J-L-r$, again giving $u-v\le r$. In either case there is no jump and the density bound proves (3). A cell outside has zero deficit. These cases suffice since the length of low is at least $J>1$.

For actual sampling repeat just the last clipping of (2) with $S'$ and $a'$ from PairedTests §3. The values change by $O(1/N)$ uniformly, including both sides of the wall. The diffuse mass on each cell changes by $O(1/N)$, by the total-mass formula and the difference of the two jumps. There are a bounded number of affine pieces per cell. Thus for the density $v(y)$ in (8)–(9) of that note, after passage to the phase coordinate,
$$
 \|v\|_\infty+\operatorname{Var}v\le C_R,\qquad
              \int v\ge c_2\Delta(U),\qquad \int v\le C_3 .        \tag{4}
$$
The last constant can be taken independently of the radius $R$, by the total slot deficits. The diffuse density is nonnegative and the remaining atoms are on physical self-conjugate starts.

## 3. Pairing

We give the dependence on the spread in detail. Use (6) of PairedTests with the same $\xi,A_0,R_1,\tau$ there, writing $\varepsilon=C_6\xi R_1+C_\xi\tau$. In this paragraph $\tau$ in the error denotes the trimming level of that estimate. Take the step function $\chi$, $V(y)=\chi(y+z')-\chi(y)$ and
$$
             A_I=v(I/N),\qquad m=N^{-1}\sum_I A_I .
$$
Use one-sided values, zero at low endpoints. By (4), $c_4\Delta(U)\le m\le C_4$ for large grids since the quadrature error is $O_R(1/N)$. The upper bound is uniform in the radius once the grid is sufficiently large. For the atomic part self-conjugacy gives a lower bound $-O(\varepsilon)$ on the integral of $V$.

On the diffuse part apply the physical comparisons with weights $A_I A_{TI}$. As in PairedTests §4, the missing starts are spaced by $M$, invariant as a set under $T$, and each low one can be compared to a physical self-conjugate low start within $3k$ steps except at a bounded number of endpoints. The transfer costs a bounded multiple of the variation and supremum of $V$, which are $O_\xi(\log k)$. Keep $-\varepsilon/2$ per transferred coordinate in the paired bound. Using (4) gives
$$
    2\sum A_I A_{TI}V_I
               \ge-\varepsilon\sum A_I A_{TI}-O_{\xi,R}(\log k).
$$
Bounded-type discrepancy and summation by parts as in (12) of PairedTests give
$$
 \sum A_I A_{TI}V_I=m\sum A_I V_I+O_{\xi,R}((\log k)^2),\qquad
 \sum A_I A_{TI}=Nm^2+O_R(\log k).
$$
Divide by $2Nm$ in the paired bound and pass to the integral with error $O_{\xi,R}(\log k/N)$. Thus
$$
          \int vV\ge -O(\varepsilon)
                           -O_{\xi,R}(b_k/\Delta(U)).
$$
The coefficient on $\varepsilon$ is independent of $R$. The integration by parts of PairedTests §5 applies unchanged. In particular actual step values of the test at each group differ from the marked values by $O_R(1/N)$ by the slope bound in (2), the wall buffers and the final change of clipping. No atom of the derivative of the test is at a jump of $\chi$. This gives (13) there with errors $O_R(1/N)$ on the left and $O_{\xi,R}(b_k/\Delta(U))$ in the last term on the right. Absorb $O(\xi R_1)$ and $O_\xi(\tau)$ in the same order, first choosing $\xi$ and then $A_0$ by (7) there, with the alternative $\tau=O(b_k)$. This proves (1). $\square$

## 4. Concentration at almost all cut heights

For clarity we state the cut implication at a general scale. Suppose that **every** minimizing test has $\Delta(U)\le\delta$ with $\delta=o(1)$. Call a mark cell short if its length is at most $\delta$. On each slot all but $O_R(\delta)$ of the deficit of each minimizing test is on short cells. There is a stronger statement.

**Proposition 2.** Outside a set of heights $x\bmod 1$ of length $O_R(\delta)$, for **every** minimizing cut of [OrderedPressure §1](OrderedPressure.md), each internal cut $t_i$, $P\le i<R_x=p(x+a)+q$, is in the closure of a short cell. At a mark use the cell immediately to its left. In particular no internal cut is at either outer time. The exceptional set can be chosen independently of the minimizing cuts.

**Proof.** Refine the event subdivision of that integral in $x$ using $-\tau_p,J-\tau_p$ for all marks in the relevant lifts, even those in other slots. There are boundedly many events per period. For a choice of minimizing cut ranks constant on each open event interval, use the interpolation (5) of OrderedPressure, with nonzero slopes for the internal cuts and the corresponding lift rule. One may take the ranks in open mark cells. A cut at a row can move slightly left with its tied cuts by convention (1) there. In the absence of an event an internal cut at an outer endpoint may equally be put just inside it. Use the common subdivision by **all** marks for these choices. At a prescribed rank between two fixed marks there is room for a small affine movement, and positions in a cell truncated by an outer endpoint can be chosen between its affine boundaries. Thus the minimizing test exists for each such choice.

For this test the deficit in slot $i$ is precisely the image of Lebesgue measure on
$$
                  S^k_{i-q+1}-a<x<S_i^k
$$
under $x\mapsto t_i(x)$, using actual lifts on the line. Indeed this is the range $P\le i<R_x$. Put $b=S^k_{i-q+1}-a$. In $-S_i^k<\tau<J-b$ formula (5) there gives
$$
       U_i(\tau)-\tau=b+
           \int_b^{S_i^k}\mathbf1_{\tau<t_i(x)}\,dx .
$$
For $x<b$ the cut is at $J-x$ and for $x>S_i^k$ at $-x$. In extending the integral to the full active range one adds the part $x<-\tau$ with value one and $x>J-\tau$ with value zero, giving the displayed identity. All active values lie in the closed low interval, and there are no endpoint atoms by the slope choices.

If an event interval has length greater than $\delta$ and an internal cut of some minimizing rank is in a cell of length greater than $\delta$, retain this rank throughout that interval. Feasible ranks and their weights are constant there. The image formula gives a cell with both mass and length greater than $\delta$, a contradiction. The union of the shorter event intervals has length $O_R(\delta)$. Also omit heights at which an outer time is within $\delta$ of a mark. This proves the proposition. $\square$

One can force a relation involving **nonzero** rows at each of the retained heights with internal cuts. Take a minimizing vector of ranks. Fix one internal cut, and take the maximal consecutive string of short cells containing its rank. Among minimizing rank vectors with that cut still in the string, take the smallest possible rank of this cut. Let $j$ be the first internal cut of this same rank in that vector. Moving $t_j$ back by one cell is allowed. If $j$ is earlier than the chosen cut, use a vector also minimizing the sum of the ranks subject to the preceding choices. If $j$ is the chosen cut, a move beyond the string enters a longer cell, which the proposition excludes. The preceding cell is available since both outer times are in longer cells. Thus this move must strictly increase cost. If $f_i(\tau)$ denotes the weight at time $\tau$ in slot $i$, with zero for absence, the left boundary $\tau_-$ of this rank satisfies
$$
                         f_{j+1}(\tau_-)>f_j(\tau_-).
$$
Indeed the row transfers its charge from slot $j$ to slot $j+1$ in the cut rule. Apply the reversed argument with the largest possible rank, maximizing the sum secondarily and moving the last tied cut $t_v$ forward. The right boundary $\tau_+$ of that rank satisfies
$$
                         f_v(\tau_+)>f_{v+1}(\tau_+).
$$
These are distinct marks at distance at most $O_R(\delta)$ in the same string. They need not come from the same minimizing vector. Distinct marks from one chain have a positive minimum separation independent of the grid, since their differences are fixed on the finite lifted table. Hence for large grids this pair involves different chains, possibly reflected ones. This argument also works when some of the charges are negative.

## 5. Counting the resulting integer relations

Use $W=\sqrt{k/\log k}$ and $\rho=W/k$ as in [PellComparison](PellComparison.md). Consider the exceptional points where
$$
                             d>D_k+W/N .                          \tag{5}
$$
By (1) every minimizing test has spread at most $\delta=C(\log k)^2/W$. This is also true, with twice the constant, for every test within $W/(2N)$ of the minimum. In particular Proposition 2 applies. At each retained height with internal cuts there is a pair of marks of different chains satisfying the strict inequalities above within $O_R((\log k)^2/W)$ of each other.

Group by the data of PellComparison §3, with the refined laws and radii as in §1. There are at most $\exp(O(\sqrt{\log k}))$ groups. Within each group choose a reference center for each independent chain and write $p_j$ for the integer shift from it, using the first center and the assigned lifts. We have $|p_j|=O(W)$. Each relation
$$
                     0<|\tau_p-\tau_{p'}|
                                    \le C_R(\log k)^2/W
$$
between distinct marks gives, with prescribed signs,
$$
                       \sigma_i p_i-\sigma_j p_j=m_{ij},
                    \qquad \sigma_i,\sigma_j\in\{1,-1\},          \tag{6}
$$
with at most $O_R(1+(\log k)^2)$ choices of the **exact integer** $m_{ij}$ per pair, allowing $i=j$ for reflections. In fact the mark-time difference multiplied by $e$ is a fixed constant plus $\zeta(\sigma_i p_i-\sigma_jp_j)$ modulo one up to $O_R(1/N)$, where $\zeta=T/N$. The values of $\zeta m$ modulo one for distinct $|m|\le C_R W$ are separated by $\gg_R 1/W$ by quadratic irrationality and $\zeta-z=O(N^{-2})$. A reflection of a chain has the opposite sign. The possibilities in (6) follow, without a discretization error in the relation itself. A mark within this same distance of a prescribed slot endpoint gives a one-variable relation with the same count, since the endpoints change by $O_R(W/N)$ in a group.

Record all these pairs and any such endpoint relations, with their right sides, at total cost only $(1+\log k)^{O_R(1)}$ per group. In each connected component of the resulting graph, one root value determines all the shifts as signed copies plus integers. An endpoint relation pins the root. A cycle whose product of sign ratios is negative pins it as well, including a relation with a reflected copy of the same chain. The number of choices per component is therefore one or $O_R(W)$, according as it is pinned or unpinned.

**Corollary 3.** The part of (5) with every component pinned, including the corresponding strict traces, occupies total loss length at most $k^{-1/2+o(1)}$. The same estimate holds if each remaining root is confined to $k^{o(1)}$ choices per group. Indeed use the price interval $O_R(\rho)$ per tuple from PricedRows. Off (5) the pressure strips of [PellComparison Theorem 1](PellComparison.md) have width $O(W/N)$ in $d$, apart from the stated loss intervals there.

A component with no pin may still have a common integer translation. The result does not bound continuous loss on those translations or inside the remaining pressure strips.

### Integer check

Run
~~~sh
python3 -B scripts/peak_paths/unit_density.py
~~~
The program checks (2)–(3) on 270 artificial ordered arrays with 1,199,640 samples, 1,923 downward jumps and 2,620 cells crossing a low endpoint, counting slot incidence. It checks the two orders on both sides of the walls, the lift, endpoint constraints and conservation of the deficit. The upper bound for actual packings uses the analytic argument above.
