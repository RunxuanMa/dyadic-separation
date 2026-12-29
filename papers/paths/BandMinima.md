# Independent diagonal minima and the fine scale at the reference spacing

Consider the ordinary primitive even seeds of [EvenReturns (1)](EvenReturns.md). This note removes the additive $O(\sqrt{\log k/k})$ in the squared-increment estimate of [SecondSeparation (8)](SecondSeparation.md). The comparison is to a packing made by **independently** rounding the minima in the physical bands of a given competitor. Its successive advances in any single local group are exactly $T$ or $T+1$. No estimate for the error in sorting different limiting return coordinates is needed.

## 1. Results

Use the prices, loss $\mathcal L_k$ and indices of [DigitPrices](DigitPrices.md), with $h=2r$, $N=2Mk$ and $Z=T+1$. All comparisons concern sequences $Y$ with $\delta(Y)\ge t^0$ and **bounded** normalized loss. We use the usual symmetry, median labels $m_i$ and lifts after extraction. Fix a small constant $c_0>0$ as below. On each first-half diagonal interval $|j|\le c_0 k$ choose
$$
                a_i\in\arg\min_{m_i+j} P_{m_i+j}.
$$
Use the reflected copies $-1-a_i$. We use the same reflected choice at any tie. Write
$$
     \Psi_I=P_I-P_{I-1},\qquad p_I=(P_I-\min P)/c_1 .
$$
The probability law $\mu_i$ on the arc of median $m_i$ is its positive mass divided by the positive mass total there, as in [PricedRows](PricedRows.md). Use $j$ for an offset from $m_i$ within the arc.

**Theorem 1.** For every sufficiently large grid in such an extraction, the following hold.
* The minimizers are internal, $|a_i-m_i|=O(\sqrt k)$, and $|\Psi_{a_i}|=O(1/k)$. Between consecutive indices, using successor lifts, either
$$
                 a_{i+1}-a_i\in\{T,Z\}
             \quad\text{or}\quad T-(a_{i+1}-a_i)\ge c_2 k .       \tag{1}
$$
The choices give a feasible whole-atom packing at $t^0$, including the case of a $Z$ advance.
* With constants for the fixed seed and loss bound,
$$
 \sum_{i<r}\left(|m_i-a_i|^2+k^2|\Psi_{m_i}|^2+
          \sum_{|j|\le c_0 k} j^2\mu_i(j)\right)
                         \le C(1+k\mathcal L_k(Y)).               \tag{2}
$$
In particular $k|\Psi_{m_i}|^2\le C(\mathcal L_k(Y)+1/k)$. For $\mathcal L_k(Y)=O(1/k)$ each median is within **boundedly many steps** of the diagonal minimum and the local second moments are bounded. At this loss every break between different extracted chains has margin $\gg k$.
* On grids with $\mathcal L_k(Y)\le L_k=O(1)$, the joint count of all the possible first-half median tuples is at most
$$
   \exp(O(\sqrt{\log k}))\, (1+\sqrt{k L_k})^r .                  \tag{3}
$$
In particular it is subpower for $L_k=k^{-1+o(1)}$. These conclusions apply to closed optima and to strict packings approaching right traces in the same bounds.

A whole-atom test in the theorem is at the reference spacing. It is used to compare scores there, without assuming that its spacing can be increased.

## 2. Two discrete derivatives in the same interior tile

Let $\mathcal U$ be the mean distance from the unit square and use
$$
   \psi=2\mathcal U_x+(2/s)\mathcal U_y,\quad s=\sqrt3,\qquad
   \kappa_+=(s^{-1}\partial_x+\partial_y)\psi,\quad
   \kappa_-=(s^{-1}\partial_x-\partial_y)\psi .
$$
Use the compact minimum set $K$ of $\Phi$ and $\pi(I)=(I/M,I/k)\bmod1$. On a fixed closed interior neighborhood of $K$ one has, with a positive margin,
$$
         \kappa_+>0,\qquad \kappa_-<0,\qquad
                   \kappa_++\kappa_->0.                          \tag{4}
$$
Indeed the first two follow from [PhysicalPrices §2](PhysicalPrices.md) and SecondSeparation (5). On $K$ the zero equation $\psi=0$ gives opposite signs of the centered coordinates, since each partial derivative of $\mathcal U$ has the sign of its centered coordinate. In these quadrants $\mathcal U_{xy}\ge0$ by SecondSeparation §2, so $\partial_x\psi>0$. Use compactness and interiority.

We need a difference version, since changing an index by just one step costs as much as the $O(1/k)$ error in $\Psi_I=\psi(\pi(I))+O(1/k)$. Uniformly on compact interior subsets,
$$
 \begin{split}
 k(\Psi_{I+1}-\Psi_I)&=\kappa_+(\pi(I))+o(1),\\
 k(\Psi_{I+T}-\Psi_I)&=\kappa_-(\pi(I))+o(1),\\
 k(\Psi_{I+Z}-\Psi_I)&=(\kappa_++\kappa_-)(\pi(I))+o(1).           \tag{5}
 \end{split}
$$
Here all indices and any fixed neighboring steps used in the formulas have representatives in the same tile. To verify (5), use the rectangular formula in [DigitPrices §2](DigitPrices.md) with no wall factors. The two argument changes on the grid are $(1,1)$ and $(1,-1)$, since $T\equiv1\bmod M$ and $T\equiv-1\bmod k$. The parity of the checkerboard in that formula is unchanged. The $Z$ move is their sum. Thus the differences of the direction averages can be computed over **the same** checkerboard. This works for both grid parities. For the unit direction kernel $p\mapsto p/|p|$, assigning value zero at coincidence, multiply the difference by $k$. Off a fixed $\epsilon$ ball around the evaluation point the sum converges uniformly to the corresponding differentiated integral by the ordinary Riemann estimate. Within $O(1/k)$ the normalized sum costs $O(1/k)$ since there are boundedly many terms of size $O(k)$. On the remaining annuli use $C/|p|$ and the bound $O(k^2 r^2)$ on counts in balls of radius $r\ge1/k$, giving $O(\epsilon)$ in total. The integral has the same small-ball bound. Let $\epsilon\downarrow0$ and use $M/k\to s$, $1/v\to2$ and $2\xi\to2/s$ in the discrete formula. This proves (5).

## 3. Rounding and order

At the medians $p_{m_i}=O(1)$ and $|\Psi_{m_i}|=O(k^{-1/2})$ by DigitPrices §2 and PhysicalPrices (2). Their physical limits lie in $K$. Take $c_0$ sufficiently small that all indices up to $3c_0k$ steps either side stay in the neighborhood of (4), even after any fixed number of $T$ shifts. By (5), $\Psi$ increases on these diagonal intervals in increments between $b_0/k$ and $B_0/k$ for fixed $0<b_0<B_0$. It therefore crosses zero within $O(\sqrt k)$ steps. Every minimizing $a_i$ satisfies
$$
     \Psi_{a_i}\le0\le\Psi_{a_i+1},\qquad
       |\Psi_{a_i}|\le B_0/k .
$$
For all $I$ within the original interval summing the increments gives
$$
       P_I-P_{a_i}\ge
                   \frac{b_0}{2k}|I-a_i|(|I-a_i|-1).             \tag{6}
$$
This allows either index at a tie. Reflection preserves the minimum by $P_{-1-I}=P_I$.

Initially $m_{i+1}-m_i\le T+O(1)$ by StrictLinks, with the lifts of EvenReturns §2. Thus $a_{i+1}-a_i\le T+O(\sqrt k)$. If its difference from $T$ is within $c_0 k$, then
$$
 \Psi_{a_i+T}<\Psi_{a_i}\le0,\qquad
 \Psi_{a_i+Z+1}>\Psi_{a_i+1}\ge0
$$
by (4)–(5). The diagonal increment is positive throughout the intervening neighborhood. This leaves just $a_i+T$ and $a_i+Z$ as possible minimizers there. Otherwise the margin is at least $c_0 k$, proving (1). The first and last reflection margins have order $N$ since all limiting first-half coordinates are in the interior by DigitPrices. In particular none of the shifts affects the choice of the half-period.

Use the whole-atom array at the $a_i$ with the odd primitive of [CornerScale §3](CornerScale.md). The signed-interval rule with long length $Z$ gives binary long labels $Y^0\in\{0,A\}$, since the long transition lengths $Z-(a_{i+1}-a_i)$ are nonnegative and the complementary low intervals have positive limiting lengths. To see the rule also for zero lengths, the upward jumps of the long window are at the shifted centers and the downward jumps at the centers. Paired jumps at one index cancel. The high lengths sum to $hZ-pN$ by the successor lifts and thus the mean agrees with $Ae_Z$. Consequently $H_I^0=Y_I^0-x^0_{I+T}$ belongs to $\{-A,0,A\}$. The short penalty $H_I^0(A-H_I^0)$ is nonpositive and the masses are nonnegative. With zero wall retreats the comparisons (7) of CornerScale give a packing at separation at least $t^0$. Denote it by $Y_a$.

## 4. Comparison with the global reference

Set
$$
     P^{\rm av}(Y)=\sum_{i<r}\sum_j\mu_i(j)p_{m_i+j},\qquad
                            B_a=\sum_{i<r}p_{a_i}.
$$
We use $P^{\rm av}$ for an average of the normalized scalar prices. All prices at the $a_i$ are bounded since the minima are at most the respective median prices. On the rest of the arc outside $|j|\le c_0k$ use only $p_I\ge0$. Its mass is $O(1/k)$ by the first moments. Thus (6) gives
$$
        P^{\rm av}(Y)-B_a
        \ge \frac{c_3}{k}\sum_{i<r}
            \sum_{|j|\le c_0k} \mu_i(j)|m_i+j-a_i|^2-C_3/k .     \tag{7}
$$
The estimate retains the median shifts as well. Indeed the mass on each side of a positive-mass median, counting the median on both sides, is at least $1/2$. On the side away from $a_i$ at least $1/2-O(1/k)$ of it remains in the diagonal interval. Therefore the right side of (7) controls a constant times
$$
            k^{-1}\sum_{i<r}\left(|m_i-a_i|^2+
                        \sum_{|j|\le c_0k} j^2\mu_i(j)\right)
$$
up to $O(1/k)$, by the triangle inequality. Adjustments by bounded integers can also be allowed at an additional $O(1/k)$ in this lower bound.

With the bounded mass, moment and wall estimates of [PressureRecovery §§2,4](PressureRecovery.md) the comparison in PricedRows (8) gives
$$
       \frac{32 k}{D A_*c_1}\,[S(Y_a)-S(Y)]
                  =(1+O(1/k))(P^{\rm av}(Y)-B_a)+O(1/k).
$$
For $Y_a$ this also follows directly from [FourOrbits (3)](FourOrbits.md), since there is no negative mass or wall retreat. The left side is at most $\mathcal L_k(Y)$ by feasibility at $t^0$. This proves the first and third bounds in (2), and the second follows by $|\Psi_{m_i}|\le B_0(1+|m_i-a_i|)/k$.

In particular if $\mathcal L_k=O(1/k)$, (1) and the bounded median shifts prove the break assertion. More generally the margin $T-(m_{i+1}-m_i)$ is either $O(1+\sqrt{k\mathcal L_k})$ in absolute value or $\gg k$. For the count (3) start with the joint physical bands in [ZeroDimension Corollary 2](ZeroDimension.md), of width $O(\sqrt k)$ in diagonal steps. Within such a band, (5) and (2) give a width $O(1+\sqrt{kL_k})$ by comparing the increments of any two selected indices. Taking the product and using the joint band count proves (3). $\square$

## 5. The local price in an exact chain

For an extraction with $\mathcal L_k=O(1/k)$, let $C_i=C+iT$ within an adjusted chain, now numbering its columns from zero. We have $k\Psi_C=O(1)$. Extract limits $k\Psi_C\to b$ and $\pi(C)\to z_0\in K$. For every fixed offset $j$, (5) and summation give
$$
 \begin{split}
   k(P_{C_i+j}-P_{C_i})&\longrightarrow
        j\big(b+i\kappa_-(z_0)\big)+\tfrac12\kappa_+(z_0)j(j+1),\\
   \frac{-\kappa_-(z_0)}{\kappa_+(z_0)}&\in(0,1).                 \tag{8}
 \end{split}
$$
Thus the independently minimizing offsets in the limiting quadratic problem are the integer roundings of
$$
                -\tfrac12-b/\kappa_+(z_0)
                          -i\kappa_-(z_0)/\kappa_+(z_0).
$$
The finite-grid conclusion (1) covers ties without any assumption on this limiting progression. The local second moment bound also implies finite second moments for all limiting offset laws by taking increasing finite sums.

The price formula (8) is for bounded offsets. At this precision a signed mass of order $1/N$ elsewhere can still cost order $1/k$ in unscaled primitive units. Neither (8) nor the independent whole-atom comparison removes this contribution from the optimization.

## 6. Integer replay

Run the [integer check](../../scripts/peak_paths/band_minima.py) from the repository root.

~~~
python3 -B scripts/peak_paths/band_minima.py
~~~

The script tests 3,600 reflected arrays in both grid parities, including 5,184 rounding ties. It checks the 48,240 internal forward steps of the first halves and the short and long labels on 218,160 intervals with constant memberships. The number of negative short labels agrees in each array with the number of zero-length long transitions. These are regression tests of the rounding and signed-window rules. The derivative signs and score comparison use the arguments above.
