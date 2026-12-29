# Concentration of the rows charged by contact equilibrium

A cut value is a sum of signed row weights. Its near constancy alone does not fix the rows in that sum. Here we use the common first-variation inequality of [LoadCuts](LoadCuts.md) to get a finite list of **row vectors**, with a weighted squared error. The list is independent of the heights, angles, cut multipliers and objective slope. A discrete assignment argument keeps the exact group multiplicities when passing from paired cuts to ordinary assignments.

## 1. Weighted linearized maxima

Let $P$ be a nonempty compact polytope of laws. Use finitely many row functions $f_a$, each a positive multiple of a squared norm of an affine function plus a constant. For the application take
$$
              f_a(u)=\tfrac12\sum_{i=0}^{m_a}
                 (u_{i+1}(a)-u_i(a))^2-\tfrac12
$$
with $u_0(a)=0,u_{m_a+1}(a)=1$. Write $u_a$ for the vector of internal entries. In the general statement let $u_a$ denote the affine argument of the squared norm. For the displayed rows the change of that argument controls $|u_a-v_a|$ by summation from the fixed endpoint, so we may use the internal entries throughout.

Use a fixed finite list of nonempty finite sets $\mathcal A_j$ of nonnegative vectors $n_{j\alpha}$, $\alpha\in\mathcal A_j$. Write
$$
    q_{j\alpha}=n_{j\alpha}\cdot f,\qquad
     g_j=\min_{\alpha\in\mathcal A_j} q_{j\alpha},
       \qquad D_w=w\cdot g,\qquad V(w)=\max_P D_w .
$$
Allow arbitrary $w\ge0$. Let $\lambda_{j\alpha}\ge0$ sum to $w_j$ in each list and write $b=\sum_{j,\alpha}\lambda_{j\alpha}n_{j\alpha}$. Define
$$
 \begin{aligned}
  E_1&=V(w)-D_w(u),\\
  E_2&=b\cdot f(u)-D_w(u),\\
  E_3&=\max_{v\in P} b\cdot D f(u)[v-u].
 \end{aligned}
$$
All three terms are nonnegative. They measure the pressure deficit, excess cost and advantage of a direction in the linearized test, respectively.

**Theorem 1.** There is a fixed finite $\mathcal F\subset P$ such that for every $u\in P$ and every $w,\lambda$ as above, some $v\in\mathcal F$ satisfies
$$
             \sum_a b_a |u_a-v_a|^2\le C(E_1+E_2+E_3).           \tag{1}
$$
There is no factor involving the shortest event length. For algebraic data the list can be taken algebraic.

**Proof.** First, for each $j$ there is a choice of $t_j$ from a fixed finite list such that
$$
                        w_j|g_j(u)-t_j|\le C E_1 .                \tag{2}
$$
Use [CutValues Theorem 3 (8)](CutValues.md) with $\theta=w_j/(2s)$, $s$ the fixed bound on the number of generators there, dropping zero weights. The projected points can be different for different $j$. Since $g_j$ is Lipschitz, the stated bound follows. If $w_j=0$ take an arbitrary fixed value. As every $q_{j\alpha}-g_j$ is nonnegative, we get
$$
       \sum_{j,\alpha}\lambda_{j\alpha}
                     |q_{j\alpha}(u)-t_j|\le CE_1+E_2 .          \tag{3}
$$

Take a fixed defining list $h_i\ge0$ for $P$ consisting of affine functions, using both signs for affine-hull constraints. By linear programming duality in $E_3$ there are numbers $\xi_i\ge0$ such that
$$
    \sum_{j,\alpha}\lambda_{j\alpha}\nabla q_{j\alpha}(u)
                   +\sum_i \xi_i\nabla h_i=0,\qquad
                        \sum_i \xi_i h_i(u)=E_3 .
$$
In fact choose the multipliers at an attaining point of the linear maximization and evaluate at $u$. Combining with (3), let $Q_s$ denote all $q_{j\alpha}-t_j,h_i$ and $m_s$ their weights. The resulting list of polynomials belongs to a fixed finite family, and
$$
     \sum_s m_s\nabla Q_s(u)=0,\qquad
          \sum_s m_s|Q_s(u)|\le E:=CE_1+E_2+E_3.                 \tag{4}
$$

For each subset $I$ with a simultaneous zero in $P$ choose **one** such zero and put it in $\mathcal F$. Include the empty subset. If a subset has no such zero, the minimum over $P$ of $\max_{s\in I}|Q_s|$ is positive. Thus there is a common $r>0$ such that the subset $I=\{s:m_s>E/r\}$ always has a zero in $P$, by (4). The argument includes $E=0$. Take its chosen point $v$. For every other $s$ we have $m_s\le E/r$ and $Q_s(v)$ bounded. Taylor expansion gives
$$
 \frac12\sum_s m_s (v-u)^t (\nabla^2 Q_s)(v-u)
                     =\sum_s m_s (Q_s(v)-Q_s(u))\le C' E ,        \tag{5}
$$
where the Hessians are constant matrices. The equality uses the zero total gradient from (4). The terms on the left are all nonnegative. Expanding the individual squares proves (1). The construction of the finite list only requires the choices in CutValues and points of finitely many nonempty semialgebraic sets, which gives the assertion for algebraic data. $\square$

The normal inequality is used through $E_3$. Even at an exact maximum, an arbitrary minimizing test need not obey it. For example on $[0,1]^2$, take $g(x,y)=\min(0,x^2+y^2-1)$. On the open unit arc with $x,y>0$ both cuts attain the minimum and the value is maximal. Charging only the second cut gives continuously varying rows. Its linearization improves in feasible directions.

## 2. Reading a paired cut on the ordinary table

Fix the setup of [StepRecovery](StepRecovery.md), including the actual centers, their chains and a fixed radius $R$. Use the actual paired coefficients $\gamma\in\mathcal D$ of LoadCuts §1. For the ordinary table of [GridPressure §1](GridPressure.md) take $w_j$ the height event lengths, $n_{j\alpha}$ the multiplicities of the rows charged in an allowed assignment, including their lifts and counting both halves separately. The notation of §1 gives $D_k(u)=D_w(u)$, the ordinary pressure, and $V_k=V(w)$. The row functions can take both signs.

**Lemma 2.** For every $\gamma\in\mathcal D$ there are ordinary assignment weights as in §1 with
$$
                          \|b-\gamma\|\le C/N.                   \tag{6}
$$
The comparison is in this direction only.

**Proof.** Use the actual paired cuts of [PairedCuts §3](PairedCuts.md). There $O_i=(i+1/2)Z$, $E'=N e'$, an integer time $n$ specifies vertex $O_i+n$ in slot $i$, and a step at $n$ has midpoint time $(n+1/2)/E'$. At height $x$ let the available slots be $P_x,\ldots,R_x$ and use the extended cut integers $n_i$ from (9)–(10) there. They are nondecreasing. A step at $n$ in this window is charged at its slot $i$ if $n_{i-1}\le n<n_i$. Internal cuts at starts in $T\mathcal A$ are forbidden since $\mathcal A$ is exempt in [PairedProgram §1](PairedProgram.md) and pairs are required. This holds for almost every choice at almost every height, by the zero cut amounts.

Discard a set of heights of length $O(1/N)$ per period so that the available slots are the same as for the ordinary table, and so that no ordinary mark is within $C_0/E'$ of either outer time. This uses the endpoint, height and mark changes $O(1/N)$ from GridPressure and $J_k-J=O(1/N)$. Choose $C_0$ sufficiently large for the fixed lists. The discarded set contributes $O(1/N)$ to every coefficient, regardless of the assignments, since there are boundedly many lifts. Elsewhere every step of a group is inside the time window or every step is outside, as prescribed by the ordinary mark.

Consider one distinct ordinary time $\tau$ in this window. By the regular angles and irrationality in GridPressure it belongs to one chain, with first center $C$ and $m$ columns, and there is a single integer $r$ such that each row at this time in slot $i$ has offset $j=i-r$. Indeed equality of the two lifted times requires their differences of offsets and of slots to agree. In every available slot with $-R< i-r\le R$ this row really occurs. To see this, the angle relation $y+jz=(i+1/2)z+e\tau\bmod 1$ propagates with $i,j$ increasing together. And for every available slot $A_i\le -x<\tau<J-x\le B_i$ in the ordinary coordinates, by the slot rule. Thus the angle is in its prescribed gap. In the remaining slots treat this time as having no row. One may include zero weights among the rows throughout.

Use a lift such that the step times of these groups, expressed as integer indices before the half-step addition, are
$$
                     n=L_0-i+l,\qquad -1\le l\le m-1 ,            \tag{7}
$$
with the **same** $L_0$ for all the slots at this time. In fact the group consists of $TC+jT+l$ and subtracting $O_i$ gives (7) with $L_0=TC-rT-Z/2$ modulo $N$. Choose the representative within $O_R(1)$ of $E'\tau$ allowing for the bounded lifted indices and the seed. It exists from any occurring row by GridPressure, including the reflected rows. Formula (7) is the same representative throughout, since the slot increments subtract exactly one. All the samples are within the required gaps by the outer time buffers.

Fix $l$ and put $v=L_0+l$. In each slot with a row the condition for charging its step is
$$
                     n_{i-1}+i-1<v<n_i+i .                       \tag{8}
$$
The boundary integers $n_i+i$ are **strictly** increasing, and those at the two outer cuts bracket $v$ strictly. Thus (8) specifies one slot, possibly empty, unless $v=n_i+i$ at an internal cut. In this latter case the cut is at
$$
                     O_i+n_i=TC+(i-r)T+l\bmod N .
$$
For $-R\le i-r\le R$ this belongs to $T\mathcal A$ by $T^2=1\bmod N$, impossible. The two adjacent slots are therefore both empty at this time and we may choose either one. In particular the one-step offset of equal-time groups neither charges a pair of slots nor loses the only available fee.

Choose $l$ uniformly from this chain's $m+1$ values, separately per time if desired. The expected ordinary multiplicities are exactly the averages over each charged step group. These are simultaneous valid assignments. In fact the integers $v$ for earlier times are strictly smaller than those for later times by the separation in GridPressure §1. The same strictly increasing sequence of boundaries is used for all of them, so their assigned slots are nondecreasing. Take the choices measurably in one height period, use arbitrary assignments on discarded heights and integrate the assignment probabilities over the ordinary event intervals. This gives $\lambda$ with the required sums. The constant multiplier for passing from these step probabilities to the coefficients of PairedCuts (6) is $\mathcal Q'_k e'/(\mathcal Q e)=1+O(1/N)$. This and the discarded heights prove (6). $\square$

## 3. Concentration at optimizing configurations

In the setting of [LoadCuts Theorem 1](LoadCuts.md) keep its single test $\gamma$ and slope parameter $\mu$. Put $\rho=W/k$ and for the law $u$ there set
$$
                         E_* = |d-D_k(u)|+(V_k-d)_+
                                         +1/N+\mu\rho .
$$

**Theorem 3.** There is a law $v$ from a fixed finite list such that
$$
             \sum_a\gamma_a |u_a-v_a|^2\le C E_* .                \tag{9}
$$
In particular, outside losses of measure $o(1/\log k)$ in the logarithmic band, one may replace the right hand side by $C/k$ at every continuously attained loss. At any fixed positive charge threshold the indicated rows are then within $O(k^{-1/2})$ of their prescribed entries. At true jumps (9) holds with $\mu=0$ on every closed optimizer in the band.

**Proof.** Use Lemma 2. The assignment weights give
$$
      E_1+E_2=V_k-D_k(u)+d-D_k(u)+O(1/N+\mu/k),
               \qquad E_3\le C(1/N+\mu\rho)
$$
by (1)–(2) of LoadCuts. The change of coefficients costs $O(1/N)$ in both value and derivative since the radius is fixed. The price variation on $P$ is $O(\rho)$ by the increment bound in PricedRows. Apply Theorem 1, then (6) again. There are only finitely many combinatorial lists since the radius, lifts and seed are fixed and the angular comparisons have only finitely many orders.

For the rate, discard the exceptional set of LoadCuts (12) and the loss intervals of [FaceRounding (6)](FaceRounding.md) with $R=\exp(C_0\sqrt{\log k})$ there for large fixed $C_0$. Then $\mu\rho=O(1/k)$, $(V_k-d)_+\le k^{-2+o(1)}$ and $d-D_k(u)\le C/k$ by StepRecovery (14). Use $D_k(u)\le V_k$ for the opposite sign. This proves all the assertions. $\square$

For example let $T$ be a set of rows with $\gamma_a\ge b>0$. In computing the full affine price, replacing only their entries by those of $v$ costs at most
$$
                              C\rho\sqrt{E_*/b}.                  \tag{10}
$$
Use the linear expression in cumulative entries for each first moment. This partial replacement is only for evaluation, since truncating the change of a law need not preserve its order constraints. At the rate $E_*=O(1/k)$ and fixed $b$ this price error is $O(1/k)$, within the accuracy of StepRecovery. Small charges remain significant. For example a two-column row $(v,0)$ followed by $(1,v)$ gives weights $v^2,(1-v)^2$. If neither row is charged the common test alone has no sensitivity to this parameter. Nor does (9) fix absolute center translations. No passage from the price estimate to a genuine jump is made here.

### Replay

Run
~~~sh
python3 -B scripts/peak_paths/charged_rows.py
~~~
The checks enumerate 295,694 synthetic integer cut vectors with group staggering and the internal exclusions. Of 867,532 admitted assignment tests, 89,924 fall on a boundary with both neighboring slots empty. There are also 600 checks of the weighted Taylor identity on rational data with vanishing and small multipliers. The uniform finite-list proof uses compactness, independently of the checks.
