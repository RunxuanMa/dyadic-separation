# A pressure surplus and recovery to one grid step

We obtain the upper and lower comparisons with the same precision for the program of [PairedCuts](PairedCuts.md), including when all the ordinary cuts concentrate. In pressure units the error is $O(1/N)$, and in normalized loss it is $O(1/k)$. We keep a positive term on the upper side measuring the mass removed from the actual primitive. Taking the conjugate difference removes the logarithmic factor in the estimate for a discrepancy sum.

## 1. Statement

Use the setting of [PairedProgram §1](PairedProgram.md), with $4\mid h$, $h>4$, $W=\sqrt{k/\log k}$, $N=2Mk$ and the loss interval
$$
                         \eta/\log k\le L\le c/\log k .
$$
Here $L$ is the normalized optimum at $t=t(d)\ge t^0$, either closed or the strict right trace. Choose any packing $Y$ feasible for that comparison with $\mathcal L_k(Y)\le L+1/k$. The tolerance can be multiplied by a fixed constant. Recall $d=\Gamma(t)/(Ge)$ and $D_*=D_{\rm reg}(S^*)>0$. Use the actual adjusted centers $C_i$ in exact chains of step $T$, and the notation
$$
    b_I=f_I-f_I^0,\quad F_I=N b_I,\quad
        \operatorname{dist}(I)=\min_i |I-C_i|_N
$$
of [PressureRecovery §2](PressureRecovery.md), with $f$ the restored odd primitive of $Y$ and $f^0$ the unsplit reference. Write $\mathscr P_\infty$ for the unboxed program and $B_k(C,u)$ for the full affine price of [PricedRows (2)](PricedRows.md).

**Theorem 1.** After the usual extractions there are fixed $K_2,R,C_1,c_1'>0$ and laws $u$ of radius $R$ at these centers satisfying the finite horizontal comparisons such that, with
$$
                  D_{\rm tail}
                =\sum_{\operatorname{dist}(I)>R}(|b_I|-K_2/N)_+ ,
$$
one has
$$
 \begin{split}
           d\ \le\ d_Y:=\Gamma(\delta(Y))/(Ge)
             &\le \mathscr P_\infty(C,u)+C_1/N-c_1'D_{\rm tail},\\
          \mathcal L_k(Y)&= B_k(C,u)+O(1/k).
 \end{split}                                                       \tag{1}
$$
If $d>\mathscr P_\infty(C,u)-C_2/N$ with any fixed $C_2$, the entire signed mass array differs from that of the selected core by $O(1/N)$ in absolute sum. There is no regularity assumption on the pressure test or the winning branch.

Conversely [PairedCuts (3)](PairedCuts.md) at any law with $\mathscr P_\infty$ bounded below by a positive constant supplies a packing of separation **strictly greater** than $t(\mathscr P_\infty-C_3/N)$ at loss $B_k(C,u)+O(1/k)$. Thus taking the minimum $H_\infty(s)$ of $B_k$ over the selected tables and all their laws with $\mathscr P_\infty\ge s$ gives
$$
         H_\infty(d-C/N)-C/k\le L\le H_\infty(d+C/N)+C/k .        \tag{2}
$$
Use a common finite collection on the grid covering the points in question, with the uniform extraction constants as in [FaceRounding §1](FaceRounding.md), and $+\infty$ if empty. The upper bound uses strict recovery at the higher threshold. Here and below $d=D_*+O(1/W)$ by PricedRows (3). The estimates are at fixed seed.

## 2. A fixed cap and a tail inequality

We give a comparison valid before choosing the laws. The relevant estimates of PressureRecovery §2 are
$$
 \sum |b_I|\le C,\qquad |b_I|\le C/(1+\operatorname{dist}(I)),
       \qquad \sum_{I\ne C_i}(\nabla F_I)^-\le C .                \tag{3}
$$
Use $\mathcal B=\{I:Y_I^0=0\}$ and call a pair eligible if physical with both starts in $\mathcal B$. For now omit **none** of these pairs. In every string of $J_0+1$ low starts there is an increment $\nabla_Z F\ge-C$ for a fixed $J_0$ by [PairedCorrection (3)](PairedCorrection.md).

Let $w_I$ be required increments with $\sum |w_I|\le C_4$. Let $p$ be a periodic array satisfying $\|p\|_\infty\le1$, $\|\nabla_Z p\|_\infty\le D_0/N$ with $D_0$ fixed. Suppose for $\epsilon\le1$ that
$$
            (F-p)_b-(F-p)_a
                    \ \ge\sum_{I=a}^{b-1}w_I-\epsilon             \tag{4}
$$
on every segment of diagonal steps off the centers. Use $[x]_z=\max(-z,\min(x,z))$.

**Lemma 2.** There is a sufficiently large fixed $K_2$ such that for any $4K_2/N\le\tau=o(1)$ put
$$
       v_I=[b_I]_\tau,\qquad t_I=[b_I]_{K_2/N},\quad
                 r=v-t,\qquad D_r=\sum |r_I| .
$$
There exists an array $\chi$ of bounded supremum and variation with $\nabla\chi_I\ge w_I$ off centers, nonnegative paired $Z$-increments on every eligible pair, and
$$
        \frac GN\sum_{\mathcal B}\nabla_Z\chi
               \le G\sum_{\mathcal B}\nabla_Z v
                    -c_5 D_r+C_5\epsilon+O_{D_0}(1/N).           \tag{5}
$$
The constants $K_2,c_5,C_5$ require only the fixed bounds in (3), the physical comparisons, gap data and $C_4$, and can be fixed **before** $D_0$. We use $v,t,r$ locally for the arrays in this comparison, distinct from the scalar parameters in the square.

**Proof.** Subtract the partial sums $g$ of $w$ in each gap and apply the running maximum from the first sample of that gap to $F-p-g$, then add back $g$. Denote the result by $F^*$. Thus $F-p\le F^*\le F-p+\epsilon$ and $F^*-g$ is nondecreasing in each gap. Clip this last array exactly as in [PairedCuts §5](PairedCuts.md) and add back $g$, calling the result $U$. The constants of the clipping and path repair there work for (3) and $\|p\|_\infty\le1$. In detail, the bound away from ends follows from (3), as do the one-sided bounds in the two half gaps. The good increment in any string of $J_0+1$ low starts has at worst a fixed further loss by $|F^*-F|\le2$. Use this bound in choosing the path length, marked pairs, margins and $H$ of that proof. Use a fixed sufficiently large clipping cap $K$ afterwards. Then $\nabla U_I\ge w_I$ off centers and
$$
               \nabla_Z U_I\ge\min(H,\nabla_Z F_I^*)
                                               \quad(I\in\mathcal B).
$$
If both clipped increments of an eligible pair are less than $H$, both original increments of $F$ there are bounded **above** by $H+3$. The argument of PairedCorrection §3, equation (7), gives a lower bound $-C_H/N$ on their sum. Indeed the two original long labels have upper bound $(H+3)/N$. The restored horizontal bound with the wall retreat estimate first gives lower bounds $-O_H(1/N)$, then $N(Y_I+Y_{TI})\ge-O_H(1/N)$ since $N\asymp k^2$. Thus the clipped sum is at least $-2\epsilon-O_{H,D_0}(1/N)$ by the $Z$ difference of $p$. Use the path repair of PairedCuts §5. Its initial positions and total addition are bounded as there. At a pair with no source raised it preserves this lower bound if both increments were below $H$, and gives a nonnegative sum otherwise. If either source is raised the sum becomes nonnegative. Add a multiple $O(\epsilon)+O_{H,D_0}(1/N)$ of $-f^0$, which increases every allowed diagonal increment and has fixed positive $Z$-increment $A e_Z$ on low. The resulting array $\chi$ has the claimed feasibility. Its normalized low sum is at most that of $U$ plus $O(\epsilon)+O_{D_0}(1/N)$.

We prove a quantitative version of the sign comparison PairedCuts (14). The coefficient of a vertex $I$ in $\sum_{\mathcal B}\nabla_Z U$ is
$$
                  a_I=\mathbf1_{I-Z\in\mathcal B}
                                      -\mathbf1_{I\in\mathcal B}.
$$
It is nonnegative in a right strip and nonpositive in a left strip. Fix a constant $K_3$ larger than $\|U\|_\infty+4$ and large enough that $F_I>K_3$ implies proximity to a right endpoint in such a strip, and $F_I<-K_3$ to a left endpoint. This follows from (3) as in PairedCuts §4. Take $K_2>K_3$, increased below. Then
$$
     a_I(Nv_I-p_I-U_I)
               \ \ge\ |a_I|(|Nv_I|-K_3)_+-\epsilon .             \tag{6}
$$
For large absolute values use the bound on $U$ and the strip signs. Otherwise $Nv_I=F_I$ and the change from $F-p$ to $F^*$ costs at most $\epsilon$. Raising by clipping is confined to the left, lowering to the right.

Every excess above a sufficiently large $K_2$ in $|Nv|$ is paid for by the terms in (6) with $|a_I|=1$, with bounded multiplicity. Here is the positive case. Start at $Nv_I>K_2$ in a right strip. If the start is high it already has $a_I=1$. If low and the next $J_0+1$ starts including this one are low, move forward inside the gap to a good increment, and take its horizontal step. The new $F$ value is at least the old one minus a fixed constant by (3) and the good increment. If the low segment runs out sooner, move to its first following high start. This is still in the same gap since **every** right high interval has at least one sample. In fact its length in steps is one plus a nonnegative short margin, using exact $T$ inside chains. This last step of the argument would fail for an arbitrary list allowing a $Z$ advance at a center.

Continue by the same rule. The number of horizontal steps is bounded by the gap order, and the number of intervening diagonal steps is bounded per horizontal step. Thus by making $K_2-K_3$ sufficiently large, all visited vertices have $F>K_3$, and the terminal vertex $I'$ has $a_{I'}=1$ and
$$
                  (Nv_I-K_2)_+\le (Nv_{I'}-K_3)_+ .
$$
Use the contraction of clipping at $N\tau$ for the latter inequality. There are boundedly many possible starting vertices per terminal vertex by the path length. The negative case follows by $I\mapsto-I$, since $b$ is odd and $a_{-I}=-a_I$. This proves
$$
         N D_r\le C \sum_I |a_I|(|Nv_I|-K_3)_+ .
$$
Sum (6), using also $|\sum_{\mathcal B}\nabla_Z p|\le D_0$, and include the repair cost. This proves (5). $\square$

## 3. Selecting the rows of the original packing

We use (3) at the **original** $Y$. By [PricedRows §3](PricedRows.md), outside a fixed number of entries $b_I=o(1)$ in supremum. Fix an integer $A_0$ larger than that number, to be increased by a fixed amount below. Let $\sigma$ be the $(A_0+1)$st largest $|b_I|$ and use the threshold $\tau=o(1)$ given by
$$
                        \tau=\max(16K_2/N,4\sigma),\qquad
              \tau>16K_2/N\ \Longrightarrow\ D_r\ge A_0\tau/8 .
                                                                    \tag{7}
$$
In fact in this case each of the largest $A_0$ entries by absolute value contributes at least $\tau/4-K_2/N$. The lower bound required by Lemma 2 holds.

Use the normalized cumulative columns $U_i(j)$ from [FiniteRecovery (5)](FiniteRecovery.md), in mass units from $0$ to $A$, with
$$
                 b_{C_i+j}=U_i(j)-A\mathbf1_{j>0}+O(1/N)
$$
on the nearest-center arcs. First trim with zero tilt as in FiniteRecovery (7), replacing the column by
$$
              \frac A{A-2\tau}\min(A-2\tau,(U_i(j)-\tau)_+).
$$
The new primitive relative to $f^0$ is denoted by $c^0$. On each side nontrivial tails after trimming require $|b_I|>\tau/2$, choosing $K_2$ larger than the fixed errors. There are at most $A_0$ such samples, consecutive for the retained tails on the respective sides by monotonicity. We may take radius $R=A_0+3$. All $|b_I|>\tau$ are inside this radius by the same argument. The estimate of FiniteRecovery (9) now gives
$$
        \|b-c^0\|_\infty\le C\tau,\qquad
        \sum|b-c^0-v|\le C\tau+O_{A_0}(1/N).                    \tag{8}
$$
Indeed the rescaling costs at most $C\tau$ times the sum of the original cumulative tails, which is bounded by the first moments, and the $O(1/N)$ cumulative errors affect only the $O(A_0)$ samples above the clipping threshold, allowing its $O(1/N)$ ambiguity. The coefficients of $\tau$ are independent of $A_0$.

To enforce the horizontal comparisons we need the following bound for any fixed $c_0>0$:
$$
       \sup_{\operatorname{dist}(I)\ge c_0 k}|b_I|
                    \le K_2/N+C_{c_0}(1/N+D_r/k).                \tag{9}
$$
At these indices $v_I=b_I$. For positive $b_I$ take at least $c_0 k/3$ successive samples starting there toward the right in its gap, and for negative $b_I$ toward the left. They stay outside the fixed radius for large grids. By (3) every resulting magnitude in the chosen sign is at least $|b_I|-C/N$. Sum their contributions to $D_r$. This proves (9).

At the fixed-radius internal comparisons with low conjugate use [PhysicalPrices (1)](PhysicalPrices.md) and (9) at both conjugate endpoints. By FiniteRecovery (6) and the physical horizontal inequality, at a step within a chain the original cumulative values satisfy
$$
            U_{i+1}(j+1)\ge U_i(j)-O(1/N+D_r/k).
$$
Here the step is in an open tile, the unmodified conjugate long label is zero and both actual labels are bounded. Applying the same increasing trimming function with bounded Lipschitz constant preserves this accuracy. The resulting finite laws satisfy exactly all the other monotonicity and support conditions and reflection. We may change the entries by $O_{A_0}(1/N+D_r/k)$ to enforce all the ordinary comparisons exactly. For example mix with the uniform laws on the radius, whose internal differences on $-R\le j\le R$ are $A/(2R+1)$. The other differences are automatic. Use the corresponding probabilities as the laws $u$.

Let $c=f^c-f^0$ denote the relative primitive of these laws, and $D_I^c=\theta'_k\mathcal G(H^c_{TI})$ with $\mathcal G(H)=H(A-H)$. Then
$$
 \begin{split}
   \|b-c\|_\infty+\sum |b-c-v|&\le C\tau+O_{A_0}(1/N+D_r/k),\\
                       \sum |c|+\sum |D_I^c|&\le C .              \tag{10}
 \end{split}
$$
The first follows from (8) and bounded support. The second uses $\sum|b|\le C$, contraction, binary $H^0$, and $H^c-H^0=\nabla_T c$. Its bound can be fixed independently of $A_0$ for all sufficiently large grids at the chosen fixed parameters.

## 4. A second primitive before applying the cap

Write
$$
     \mathcal B_I(u')=\theta'_k(A-2H_I^0)\nabla_T u'_I,\qquad
                      L_{u'}=\sum_I\mathcal B_I(u')
$$
for any array $u'$. Use (10) to expand the diagonal penalties, obtaining
$$
 \sum_I\left|\theta'_k\mathcal G(H_{TI})-D_I^c
                         -\mathcal B_{TI}(v)\right|
                         \le C\tau+O_{A_0}(1/N+D_r/k).            \tag{11}
$$
For the difference of squares use the supremum of $\nabla_T(b-c)$ times the sum of the absolute differences from $H^0$ of the two short label arrays. The latter sum is bounded by (3) and (10).

In the notation of Lemma 2 put
$$
 \begin{split}
       \beta&=\mathcal Q\Gamma(\delta(Y))+L_v,\qquad
                          w_I=\beta/N+D_I^c,\\
       \nabla p_I&=\mathcal B_{TI}(t)-L_t/N,\qquad \sum_I p_I=0 .
 \end{split}
$$
Both $|\beta|$ and $\sum |w_I|$ have fixed bounds independent of $A_0,K_2$. Use (10), $\sum|v|\le\sum|b|$, and the bounded actual pressure from PricedRows. In particular one can supply $C_4$ to Lemma 2 before choosing the cap.

The arrays $t,r,v$ have variations $O(K_2/N),O(\tau),O(\tau)$ respectively, by their monotone contractions and (3) off the fixed number of center steps. Thus $\operatorname{Var}\mathcal B(t)=O(K_2/N)$. Bounded-type discrepancy as in [MovingPeak (6)](MovingPeak.md) gives
$$
              \|p\|_\infty=O(K_2\log N/N)=o(1).
$$
For the paired comparisons **no logarithm is lost**. In fact
$$
        \operatorname{Var}(\nabla_T p)
            =\sum_I|\mathcal B_{TI+1}(t)-\mathcal B_{TI}(t)|
                              =O(K_2/N),\qquad
                         \|\nabla_Zp\|_\infty=O(K_2/N).
$$
Use $T^2=1\bmod N$, the zero mean of $\nabla_T p$ and the single-step equation for $p$. This permits $D_0$ to be chosen after $K_2$.

For $r$ use the fixed-block estimate of [FiniteRecovery Lemma 3](FiniteRecovery.md). On every interval of diagonal steps,
$$
          \left|\sum_{I\ {\rm in\ interval}}
                  (\mathcal B_{TI}(r)-L_r/N)\right|
                                  \le \xi D_r+C_\xi\tau           \tag{12}
$$
for any fixed $\xi>0$. Indeed $\sum|\mathcal B_I(r)|\le C D_r$ and its variation and supremum are $O(\tau)$. Partition the index of $\mathcal B$ into blocks of fixed sufficiently large length, replacing by the block averages. The cost is $O_\xi(\tau)$ by variation. In each complete block the fraction of conjugates in the specified interval differs from its normalized length by an arbitrarily small amount by the irrational limit of $T/N$. Use the involution to sum over the conjugate order.

Off centers $\nabla F_I=N x_I$. Use the actual diagonal inequality of PressureRecovery (3), (11) and (12). The positive factor $1+O(1/N)$ in the diagonal bound costs $O(1/N)$ summed error by the bounded absolute penalty sum. Hence (4) holds for
$$
              \epsilon=\xi D_r+C_\xi\tau+O_{A_0}(1/N+D_r/k),
$$
where $C_\xi$ is independent of $A_0$. For small enough fixed $\xi$ this is at most one on large grids. By variation of $v$,
$$
                       L_v=G\sum_{\mathcal B}\nabla_Z v+O(\tau).
$$
Indeed replace $\nabla_T$ by $\nabla_Z$, $H^0$ by $Y^0$ at the bounded number of different starts, and $2\theta'_k A$ by $G$ using $\sum|v|\le C$. The formula follows by zero total increment.

Apply Lemma 2 to get the lower increments $w_I$ and the actual paired comparisons. Restrict to $\mathcal E$ and replace the individual group requirements by their averages as in [PairedProgram §2](PairedProgram.md), at cost $O_{A_0}(1/N)$ in the objective. Equations (5) and (11)–(12) give
$$
 \mathcal Q Ge\,\mathscr P_\infty(C,u)\ \ge\
       \mathcal Q\Gamma(\delta(Y))+
      (c_5-C_5\xi)D_r-O_\xi(\tau)-O_{A_0}(1/N+D_r/k).
$$
First choose $\xi$ small, then $A_0$ large enough in (7), and finally take sufficiently large grids. This gives
$$
                 d_Y\le\mathscr P_\infty(C,u)-c_6D_r+C/N .        \tag{13}
$$
All choices of the constants can be made in this order by the independence noted in Lemma 2 and (8)–(12). Since $v=b$ outside the radius, $D_r\ge D_{\rm tail}$, proving the pressure comparison.

## 5. The price

We first record the elementary wall comparison
$$
             \mathscr P_\infty(C,u)
                        \le D_k(u)+O(1/k)\le D_*+O(1/W).          \tag{14}
$$
Here $D_k$ is the **ordinary** finite table of GridPressure §1. For the first inequality use [PairedCuts (6)–(10)](PairedCuts.md) with height $J_k$. In the ordinary minimizing assignments discard exceptional heights of total length $O(1/k)$ in a period, where either outer time is within $4k/E'$ of a time mark, or where the choices of slots change on replacing the table endpoints by the exact grid endpoints and $J$ by $J_k$. The latter changes cost only $O(1/N)$ by GridPressure §1. Elsewhere place all cuts between consecutive distinct marks at admissible self-conjugate walls. There is room for the bounded offsets of the whole groups since the separation of distinct marks in these units exceeds $2k$ plus any fixed constant. There is also room between the outer times and the extreme marks. Repeated cuts are allowed. On the exceptional heights use the wall choices of PairedCuts §3. At every other height a charged row group is charged at all its step midpoints in the prescribed slot, and no other step of the group is charged. Thus (6) there costs the ordinary value up to $O(1/k)$, using $\mathcal Q'_k e'/(\mathcal Q e)=1+O(1/N)$. The second inequality of (14) follows from the site transfer of [GridPressure §4](GridPressure.md) for the fixed support, using the actual site bound of that result. Together with (13) and $d\ge D_*-O(1/W)$ this proves
$$
                         D_r+\tau=O(1/W).                        \tag{15}
$$

Recall [PricedRows (8)](PricedRows.md), with the first-half average $p_k^{\rm av}$ of the positive normalized cluster prices. We need the lower estimate
$$
                        \mathcal L_k(Y)\ge B_k(C,u)-O(1/k).       \tag{16}
$$
Use in each arc the price relative to $P_{C_i}$. At bounded offsets the changes on passing to the selected laws are $O(\tau+D_r/k+1/N)$ in each cumulative value. Their cost in fixed-radius averages is $O(1/k)$ by (15) and $|\Psi_{C_i}|\le C W/k$, since
$$
                 P_{C_i+j}-P_{C_i}=j\Psi_{C_i}+O_R(1/k)
                                      \qquad(|j|\le R).
$$
All these estimates apply to the adjusted centers by BandMinima and PricedRows. Outside the radius but within $c_0 k$ steps with sufficiently small fixed $c_0$, one has
$$
                  P_{C_i+j}-P_{C_i}\ge -C(W/k)|j|
$$
by the increasing diagonal increments in the physical interior of [BandMinima §2](BandMinima.md). The first moment of the original positive law on these offsets is at most
$$
                             C_R(\tau+D_r+1/k).
$$
Indeed on either side, sum its cumulative tails from radius $R$ to $c_0k$, adding the first tail times $R$. The relevant cumulative tails beyond the radius are bounded by $(|b_I|+C/N)/A$ by (5) of FiniteRecovery. For the positive offsets the first such index is $C_i+R+1$, and for the negative ones $C_i-R-1$. At these indices and farther out $b_I=v_I$, with $|v_I|\le\tau$ and $|v_I|\le K_2/N+|r_I|$. This proves the moment bound and gives cost from below $-O(1/k)$ by (15). For the remaining offsets the relative price is bounded below by a negative constant by bounded price of the centers, and the mass is $O(1/k)$ by the original first moments. These estimates give (16) using the bounded normalization error in PricedRows (8).

If $d\le\mathscr P_\infty-C_3/N$ for the strict recovery constant, its packing proves $\mathcal L_k(Y)\le B_k(C,u)+O(1/k)$ by optimality and the allowed tolerance. Otherwise (13) and (7) give $D_r+\tau=O(1/N)$. In this case
$$
          \operatorname{Var}(b-c)
              \le \operatorname{Var}(v)+2\sum |b-c-v|=O(1/N)
$$
by (10) and the variation estimate in §4. This is the asserted absolute mass error, with the same proof for any fixed $C_2$. Taking positive parts and normalizing in each arc costs at most this order, since the core is nonnegative with arc masses $A$. The price error is $O(k/N)$ by the uniform bound on $P$. The core itself has the stated affine price to $O(1/k)$ as before. This proves (1) and (2). $\square$

## 6. Scope

The estimates compare all actual data to finite arrays with a two-sided pressure tolerance corresponding to boundedly many index steps, at fixed seed. In particular the proof of (13) did not discard a set of prices, or assume a spread lower bound for any test. The tolerance still matters. The estimates do not separate pressure thresholds of different center tuples at scale $1/N$, while the first moments can have a larger price effect than $1/k$. An estimate of how much of the resulting price range can be traversed continuously remains necessary.

### Checks

Run
~~~sh
python3 -B scripts/peak_paths/step_recovery.py
~~~
The integer checks use six Pell grids with 311,800 steps in total. They follow 17,664 excesses to the endpoint coefficients in §2, including 14,784 carried to a different index, and verify the exact conjugate variation identity of §4. There are 8,470 rational comparisons for trimming. The arrays for these regressions are synthetic. The estimates for all optimizers are proved above.
