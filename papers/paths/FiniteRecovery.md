# The square-root error in the prices of global optimizers

We sharpen [PressureRecovery](PressureRecovery.md) to the scale of one diagonal step. The error below is $O(k^{-1/2})$ in the loss units of [DigitPrices](DigitPrices.md), hence $O(k^{-3/2})$ in the distance sum. Two features of the argument are a contraction of the cumulative mass on each site arc, and a repair on the two conjugate meshes using [PairedCorrection](PairedCorrection.md). The number of rows treated individually can grow with the grid.

## 1. Results

Use the notation of PressureRecovery, on a fixed even primitive ordinary orbit. Impose $\delta(Y)\ge t^0$ and a fixed upper bound on $\mathcal L_k(Y)$. For the reference price use medians $m_i^0$ of any one optimizer at $t^0$ and set
$$
      \Lambda_k(m)=\sum_{i<r}(p_{m_i}-p_{m_i^0}),\qquad
       p_m=(P_m-\min P)/c_1 .
$$
We use this finite reference to avoid a sorting error when several individual minima have the same limiting phase.

**Theorem 1.** For every optimizer at a separation $t\ge t^0$ in this range, uniformly,
$$
                    \mathcal L_k(Y)=\Lambda_k(m)+O(k^{-1/2}).     \tag{1}
$$
The same holds at score distance $O(k^{-3/2})$ from the optimum, including for strictly feasible packings at this score distance from the strict trace. In particular, in the interval of [ExtraRows (2)](ExtraRows.md) the optimal scores corresponding to any fixed tuple of median indices are contained in an interval of length $O(k^{-3/2})$. Indices can be shifted by bounded amounts in these statements.

We prove a more flexible comparison. Use the adjusted centers $C_i$ and the primitive error $b_I$ in PressureRecovery §2, and write $d(I)=\min_i|I-C_i|_N$. On each nearest-center arc let the positive mass be normalized to total $A$.

**Proposition 2.** On any sequence as above, after extraction there are fixed positive constants $C_0,C_1,c$ with the following properties. For
$$
                C_0/k\le\tau=o(1),\qquad
      R_\tau=\sum_I \min\big(\tau,(|b_I|-C_1\log k/N)_+\big),    \tag{2}
$$
if $R_\tau\ge C_1\tau$ there is a packing $\widetilde Y$ with
$$
              \Gamma(\delta(\widetilde Y))\ge\Gamma(\delta(Y))+c R_\tau .
                                                                    \tag{3}
$$
Except for an error of total absolute mass $O((\log k)/N)$ its masses are obtained by deleting a fraction $O(\tau)$ at the two ends of each normalized positive mass distribution and scaling the rest to mass $A$. End atoms can be partially deleted. The retained masses lie within $C_1/\tau$ indices of their centers. In particular
$$
   \mathcal L_k(\widetilde Y)=
        \Lambda_k(m)+O\left(k^{-1/2}+\frac{1}{k\tau}\right).      \tag{4}
$$

We give the proof with constants on extracted sequences. All constructions are on the original finite grids. Constants in (1) are uniform by contradiction and further extraction using the fixed seed and loss bound.

## 2. Trimming the distributions

Write $[x]_a=\max(-a,\min(a,x))$. In each arc let $U_i(j)$ be the normalized mass strictly before offset $j$ from $C_i$, taking values from 0 to $A$, extended by the two endpoint values. Then
$$
 b_{C_i+j}= U_i(j)-A\mathbf1_{j>0}+O(1/N)                        \tag{5}
$$
in the arc, by the midpoint bounds, negative mass and normalization errors of PressureRecovery §2. At cuts with $d_i=T-(C_{i+1}-C_i)\ge0$ use the chosen lifts. In an $o(N)$ neighborhood of either $C_i$ or $C_{i+1}-T$, at $I=C_i+j$,
$$
        Y_I=U_{i+1}(j+d_i+1)-U_i(j)+O(1/N).                      \tag{6}
$$
Indeed both ends are within the corresponding arcs since $d_i\le(e+o(1))N$ and every gap has length at least $(le-o(1))N$ with $l>2$. Substitute (5) and the long binary label, which cancels the two reference steps. The short version omits the $+1$.

For numbers $\lambda_i$ of absolute value at most $C_2/k$ set
$$
     U^c_i(j)=\frac{A}{A-2\tau}
                 \min(A-2\tau,\max(0,U_i(j)-\tau+\lambda_i)).
                                                                    \tag{7}
$$
Choose $C_0>4C_2$. This deletes $\tau-\lambda_i$ from the left and $\tau+\lambda_i$ from the right. The retained masses are supported within $C_3/\tau$ indices of $C_i$ by the first moments, with $C_3$ independent of $C_2,C_0$ for this ratio. Realize the new masses by the odd primitive $f^c$ of CornerScale §3, using opposite $\lambda_i$ on reflected sites. Its short and long labels are $H^c,Y^c$.

Here is the choice ensuring
$$
                      Y_I^c+Y_{TI}^c\ge0                          \tag{8}
$$
everywhere. The changed long starts have $I$ or $I+Z$ within $C_3/\tau+2$ of a center. Their conjugates and the corresponding conjugate endpoints are at distance $\gtrsim k$ from all centers by [PhysicalPrices (1)](PhysicalPrices.md) if $C_0$ is sufficiently large. These starts are in open reflected squares. In particular $Y^c_{TI}=Y^0_{TI}$ and $Y_{TI}=Y^0_{TI}+O(1/k)$ by (4) of PressureRecovery. If the conjugate is high, (8) follows since each new difference in (6) without the error is at least $-A$. If it is low, (6) and the actual comparison imply
$$
                   U_{i+1}(j+d_i+1)\ge U_i(j)-C_4/k .
$$
The constant is fixed using half the original exclusion distance in PhysicalPrices. Let $\lambda_{i+1}-\lambda_i=C_4/k$ **within each half**, centering the arithmetic progression at zero. These choices have the required symmetry and a fixed $C_2$. At the two links between halves the limiting high lengths are strictly positive. There the new difference cannot be negative since the transition ranges in (7) are separated and $d_i$ has order $N$. At the remaining links monotonicity of the common clipping in (7) gives (8). Outside the changed starts and their conjugates the assertion is immediate.

### The primitive after trimming

Set $c_I=f^c_I-f_I^0$. It is exactly $U_i^c(j)-A\mathbf1_{j>0}$ on each arc, since these formulas give an odd primitive, zero between transition regions. Define
$$
                    n_\tau=\#\{I:|b_I|>\tau/2\}.
$$
Then
$$
 \begin{split}
     \|b-c\|_\infty&\le C\tau,\\
     \sum_I|b_I-c_I-[b_I]_\tau|
             &\le C\tau+C n_\tau/k .                             \tag{9}
 \end{split}
$$
For $j\le0$ the input is $U_i(j)$ and the reference value zero. Up to constants the difference between $U_i^c(j)$ and $(U_i(j)-\tau)_+$ is bounded by
$$
            C\tau U_i(j)+C|\lambda_i|\mathbf1_{U_i(j)\ge3\tau/4}.
$$
This follows directly from (7), including at upper saturation since then $U_i(j)\ge A/2$. The $O(1/N)$ error in (5) affects the positive part only where $|b_I|>\tau/2$ for large $k$. Apply the reflected argument for $j>0$, and use (4) of PressureRecovery. In particular $\sum|c_I|=O(1)$ also directly by the moment bound for the retained masses. Here and in what follows constants multiplying $n_\tau/k$ are independent of $C_0$ after the preceding choices.

The array
$$
                       D_I=\theta'_k\mathcal G(H^c_{TI})
$$
has $\sum |D_I|\le C$, and its support has size $O(1/\tau)$ since $H^0$ is binary and the changed primitive is supported near the centers. All horizontal and short labels have bounded supremum and total variation.

## 3. A quantitative surplus

Let $K$ be between $\log k$ and $C_5\log k$, where $C_5$ will be fixed. Put
$$
 \begin{gathered}
     t_I=[b_I]_{K/N},\qquad r_I=[b_I]_\tau-t_I,\qquad
     R=\sum|r_I|,\qquad n_K=\#\{I:N|b_I|>K-C_6\},\\
     \mathcal B_I(v)=\theta'_k(A-2H_I^0)(v_{I+T}-v_I),\qquad
                    L_t=\sum_I\mathcal B_I(t).
 \end{gathered}
$$
Here $C_6$ will cover the fixed offset in PairedCorrection (2). We have $n_\tau\le 3R/\tau$ on large grids. The sum of the absolute values of $\mathcal B_I(t)$ is bounded by a fixed constant by (4) of PressureRecovery.

**Lemma 3.** There is a $c_0>0$ such that for every fixed $\omega>0$,
$$
 \begin{split}
      L_r:=\sum_I\mathcal B_I(r)
             &\ge c_0 R-C(\tau+n_K/N),\\
  \sum_{a\le I<b}\big(\theta'_k\mathcal G(H_{TI})-D_I\big)
      &\ge (L_t+L_r)(b-a)/N
              -\omega R-C_\omega(\tau+R/(k\tau)).
 \end{split}                                                      \tag{10}
$$
The second estimate is uniform on intervals of length at most $N$.

**Proof.** The two scalar maps $b\mapsto t,r$ are nondecreasing contractions. Each transformed array has variation bounded by a constant times its amplitude bound $K/N$ or $\tau$, respectively. Indeed on the gaps the total negative variation of $b$ is $O(1/N)$, and one uses the amplitude at the finitely many reset steps.

At starts with $H_I^0=A$, the positive part of $r_{I+T}-r_I$ is $O(1/N)$ by $H_I\le A+C/N$ and contraction. At starts with $H_I^0=0$, except for boundedly many within $J+2$ indices of a cut, (3) of PairedCorrection gives a long increment of $b$ at least $-C/N$ within $J$ steps, so the same holds for $r$. Replacing this increment by $r_{I+T}-r_I$ costs $O(\tau)$ in the sum by variation and bounded overlap. The exceptional cuts cost $O(\tau)$ as well. The $O(1/N)$ errors need only be counted where $r_I$ or $r_{I+T}$ is nonzero. Therefore
$$
       L_r\ge \theta'_k A\sum_I|r_{I+T}-r_I|-C(\tau+n_K/N).
$$
Among $I+jT$ for $0\le j\le h$ at least one stays a fixed phase distance from all centers by irrationality, hence has $r=0$ for large $k$ by PressureRecovery (4). Telescoping proves the first estimate of (10).

Expanding the two quadratic penalties about $H^0$ gives
$$
 \sum_I\left|\theta'_k(\mathcal G(H_I)-\mathcal G(H_I^c))
                          -\mathcal B_I(t)-\mathcal B_I(r)\right|
                   \le C(\tau+R/(k\tau)).
$$
Use (9) for the linear term. The difference of the squares costs $O(\tau)$ by the supremum bound in (9) times the sums of the absolute label errors.

For mixing the $t$ term has variation $O(K/N)$ and therefore error $O(K\log N/N)=o(\tau)$ on all intervals by [MovingPeak (6)](MovingPeak.md), whose denominator proof applies to this fixed quadratic irrational $z$. The $r$ term has variation $O(\tau)$ and absolute sum $O(R)$. Given $\omega$, partition the $I$ indices of $\mathcal B_I(r)$ into blocks of a sufficiently large **fixed** length. On each block the fraction with $TI$ in the testing interval differs from the length fraction by as little as desired, uniformly on large grids by irrationality. Replacing the values by their block means costs at most the block length times total variation, including the possible last shorter block by the supremum bound. Thus the error is at most $\omega R+C_\omega\tau$. Use $T^2=1\bmod N$ to conclude (10). $\square$

### The clipping level

Given any fixed $\omega>0$ and $C_6$ we can choose $K$ in the stated range, with sufficiently large fixed $C_5$, so that
$$
                   n_K/N\le\omega R+\tau .                       \tag{11}
$$
Indeed as a function of $K$, $R$ is decreasing and initially bounded by a fixed constant. In a step of size $D>C_6+1$ ending at $K$, it decreases by at least $n_K/N$ since $N\tau\gg\log k$. If (11) fails at each endpoint then the new value is at most the old one divided by $1+\omega$, with an additional decrease of $\tau/(1+\omega)$. This is impossible after $O_\omega(\log k)$ steps. We use the resulting $K$. With $C_1$ in (2) sufficiently large compared with $C_5$ we have $R\ge R_\tau/2$, since $K/N=o(\tau)$.

## 4. A finite construction

Write $\gamma=\Gamma(\delta(Y))$ and set
$$
                  \beta=\mathcal Q\gamma+L_t+L_r .
$$
It is bounded. For $F_I=N b_I$ apply PairedCorrection to the required increments
$$
           w_I=\beta/N+D_I+(C_7/N)\mathbf1_{H^c_{TI}\ne H^0_{TI}} .
$$
The indicated set has size $O(1/\tau)$ and contains all indices with changed labels even if a new label is binary. The last constant will be chosen large and fixed. On an interval avoiding the centers the original diagonal comparison PressureRecovery (3) and (10) prove (1) of PairedCorrection with
$$
                 \epsilon\le \omega R+C_\omega(\tau+R/(k\tau)).
                                                                    \tag{12}
$$
In fact the additional increments cost $O(C_7/(N\tau))=O_{C_7}(\tau)$ and division by $d_I$ in the original test costs $O(1/N)$ in the sum. The bound on $\sum|w_I|$ can be fixed before choosing $C_7$, since the additional term tends to zero. It is independent also of $C_0,C_5,C_6,\omega$ under the preliminary lower bounds on $C_0$. Consequently we can take $C_6$ large enough for PairedCorrection and take the constants in that lemma fixed before choosing the final $\omega,C_0$.

Let $\chi^0$ be its odd correction. Add a sufficiently large constant times $(\epsilon+1/k)U$ with $U$ the sawtooth of PressureRecovery §6.3, taking the odd part. The result $\chi$ has
$$
 \begin{split}
   \nabla\chi_I&\ge w_I\quad (I\ne C_i),\\
   \nabla_Z\chi_I+\nabla_Z\chi_{TI}&\ge 1/k
                               \quad\text{on eligible starts},\\
   \|\chi\|_\infty+\operatorname{Var}\chi&=O(K),\\
   \sum_I|\chi_I/N-t_I|
               &\le C(\epsilon+1/k+K/N+n_K/N).                   \tag{13}
 \end{split}
$$
Indeed the sawtooth increases by one on every low horizontal step and has positive slope off the centers.

To provide a strict margin at every originally high horizontal pair, replace the core by
$$
             f^d=(1-\zeta)f^c+\zeta f^0,\qquad \zeta=C_8 K/N .
$$
Its masses remain nonnegative and every center now has mass at least $\zeta A$. A pair with at least one high binary label has sum of long labels at least $\zeta A$ by (8). On the other pairs the sum is nonnegative. The changes of the short penalties obey
$$
    \sum_I|D_I^d-D_I|=O(K/N),\qquad D_I^d=\theta'_k\mathcal G(H^d_{TI}).
$$
This follows by the bounded sum of the short label errors relative to the binary list. For the diagonal tests add to $\chi$ the mean-zero primitive of
$$
                |D_I^d-D_I|-N^{-1}\sum_J|D_J^d-D_J|.
$$
It is odd and has variation and supremum $O(K/N)$. This loses $O(K/N^2)$ in the lower bound on its increments after replacing $D_I$ by $D_I^d$, and leaves at least $1/(2k)$ in the paired bound. The change in the last estimate of (13) is absorbed there.

Define
$$
     L_I=\theta'_k(A-2H^d_I)(\chi_{I+T}-\chi_I),\qquad
                 \bar L=N^{-1}\sum_I L_I .
$$
By (13) and the bounded absolute sum of $H^d-H^0$,
$$
           |\bar L-L_t|\le C(\epsilon+1/k+K/N+n_K/N).
$$
Thus by (10)–(12), first taking $\omega$ sufficiently small, then $C_0$ sufficiently large, and finally requiring $R_\tau\ge C_1\tau$ for sufficiently large $C_1$,
$$
                  \beta-\bar L-\mathcal Q\gamma\ge c_0R/2.        \tag{14}
$$
The choice of $C_8$ only needs to dominate the supremum constant in (13) in the preliminary construction. Terms depending on this fixed choice times $K/N$ are $o(\tau)$. Likewise the additive term involving $C_7$ in (12) is absorbed by increasing $C_1$. The same choices ensure $\epsilon\le1$.

### Exact spacing

Take the target $\Gamma'=\gamma+c_0R/(4\mathcal Q)$ and use
$$
       p'_{I+1}-p'_I=(L_{TI}-\bar L)/N^2,\qquad
                \widetilde f=f^d+\chi/N+p'
$$
with mean-zero $p'$ and zero wall retreats. The variation and supremum of $L_I$ are $O(K)$. Thus $p'$ is odd, its supremum and variation are $O(K/N)$ and its $T,Z$ differences are $O(K/N^2)$ as in PressureRecovery §7. On the physical horizontal starts with a high binary label choose $C_8$ large enough that the $\zeta A$ margin dominates the $O(K/N)$ changes of the long labels. On all other physical starts (13) gives a sum at least $1/(3kN)$ after correction. Both suffice since the target increase over $u$ is $O(B/N^2)$ in enlarged units.

The right side of the exact diagonal test at index $I$ is
$$
                D_I^d+(\mathcal Q\Gamma'+L_{TI})/N+O(K^2/N^2).
$$
Away from the centers, $N$ times the new mass is at least
$$
     D_I^d+(\beta+L_{TI}-\bar L)/N
              +(C_7/N)\mathbf1_{H^c_{TI}\ne H^0_{TI}}-O(K/N^2).
$$
The coefficient $\widetilde d_I=1+O(1/N)$ is positive. Multiplying this lower bound costs at most $C|D_I^d|/N+O(K/N^2)$, absorbed by taking $C_7$ large and using (14) and $K^2/N=o(\tau)$. The constant in this coefficient bound is uniform since the labels and masses are uniformly bounded and the corrections tend to zero in supremum. At a center the lower bound $\zeta A$ on the core mass dominates the corrections by the choice of $C_8$, increasing it if necessary, and leaves the diagonal strict. All other lengths keep their fixed margins. This proves (3). The mass errors from $f^c$ to $\widetilde f$ have total magnitude $O(K/N)$ by (13), the mixing and the bound for $p'$.

## 5. Scores

At any bounded-price center we have
$$
 \begin{split}
       P_{C_i+j}-P_{C_i}&\ge-C\quad\text{for all }j,\\
       |P_{C_i+j}-P_{C_i}|&\le C(|j|/\sqrt k+j^2/k)
                                     \qquad (|j|\le c_2 k)      \tag{15}
 \end{split}
$$
by [PhysicalPrices (2)](PhysicalPrices.md) and its proof, taking a sufficiently small fixed $c_2$ to stay in the interior. The second bound follows also by summing $|\Psi_{C_i+j}|\le C(k^{-1/2}+|j|/k)$ there. Here and in the proof we use the $O(1)$ price bound of DigitPrices §2.

For every packing in the hypotheses,
$$
 S(Y)-S(X)\le -\frac{nB}{4\ell}
                  \left(2A\sum_{i<r}P_{m_i}+O(k^{-1/2})\right).    \tag{16}
$$
In the score identity in PressureRecovery §4, negative masses and cluster total errors cost $O(k/N)$ in the parenthesis. Inside $\sqrt k$ use the first moment and (15). Outside use the first bound there and total mass $O(1/\sqrt k)$. Bounded shifts of the medians cost $O(1/\sqrt k)$. At an optimizer for $t^0$, (16) is two-sided to its error since the adjusted whole-atom centers $C_i$ are themselves feasible there.

For the constructed packing the $O(K/N)$ mass changes cost $O(K k/N)$ in primitive units. The retained masses are within $C_3/\tau$ of their centers, inside the range of (15) by the choice of $C_0$. Their first moments are bounded. Thus (16) for this packing with the **original** $m_i$ is two-sided with error $O(k^{-1/2}+1/(k\tau))$ inside the parenthesis. The score Taylor formula applies directly with zero normal retreats. For both comparisons subtract the reference optimum before replacing the common multiplier of the price difference by its limit of one. The multiplier is $1+O(1/k)$ by $A=A_*+O(1/N)$, $n=(M+1)(k+1)/2$ and the expansions of $B,\ell$. The price differences are bounded. This proves (4) and finishes Proposition 2.

### Application to every optimizer

Take $\tau=k^{-1/2}$. If $R_\tau\ge C_1\tau$, (3)–(4) and (16) prove (1) by competition at the same spacing, including when the original comparison used a strict trace. If $R_\tau<C_1\tau$, (16) is two-sided to its error for the original packing. Here are details.

Choose a fixed large $C_9$ so that $|b_I|\le\tau$ when $d(I)\ge C_9\sqrt k$ by (4) of PressureRecovery. Then
$$
      \sum_{C_9\sqrt k\le d(I)\le 2k}|b_I|
                    \le R_\tau+O(k\log k/N)=O(k^{-1/2}).
$$
Use the absolute first moment and (15) up to distance $2C_9\sqrt k$. For a mass at distance $d>2C_9\sqrt k$, the absolute price difference is at most $C\min(d,k)$ by bounded increments and $\|P\|_\infty=O(k)$. This weight is bounded by a constant times the number of cumulative tails counting the mass at distances from $C_9\sqrt k$ to $2k$ on its own side. Each tail is bounded by $|b_I|+O(1/N)$ by (5). This proves the two-sided estimate in the remaining case and finishes Theorem 1. $\square$

## 6. What is left for counting jumps

For any fixed seed of ExtraRows (2), let $A_k$ be a set of tuples of first-half median indices containing a choice for every attained optimal score on the comparison interval. In the original distance sum the total continuous loss there is at most
$$
                         C k^{-3/2}|A_k| .
$$
Indeed (1) covers the attained scores by that total length, and change of variables on the semialgebraic pieces bounds the continuous loss. The same cover works if each tuple represents a fixed bounded neighborhood of indices. Equal-score switches are included. Thus if there is no genuine jump, the optimizers must use at least $c\sqrt k$ distinct tuples, even after grouping bounded neighborhoods. This lower bound counts **required placements**, not genuine jumps. The possible choices of medians provided by PhaseCodes are still too numerous to conclude the jump claim from this count alone.
