# A power saving for the number of physical bands

We transfer the porosity estimate in [PorousMinima](PorousMinima.md) to the actual prices on the finite mesh. It is important here to compare the primitive at the **midpoint** of the diagonal step and to retain the wall terms. We apply the result both with unrestricted conjugate phase and with a restriction on that phase.

## 1. Statements

Use the notation of [DigitPrices](DigitPrices.md) at any fixed primitive even ordinary level, $N=2Mk$, $\ell=Mv$, $h_0=\ell/k$, $H=Z/2$, $T=Z-1$, $s=\sqrt3$, $\pi(t)=(t/M,t/k)\bmod1$ for real $t$. Write $\epsilon_k=\sqrt{\log k/k}$, and let $\sigma>0$ be the absolute constant in PorousMinima Theorem 1.

**Theorem 1.** The mean-zero grid primitive satisfies
$$
              \max_m |P_m-\ell\Phi(\pi(m+1/2))|=O(\log k).        \tag{1}
$$
For each fixed price bound, all $m$ with $p_m=(P_m-\min P)/c_1$ at most that bound lie in $O(\epsilon_k^{-1+\sigma})$ squares of physical side $\epsilon_k$. This includes all medians of bounded-loss packings in the normalization of DigitPrices.

**Theorem 2.** Fix a bound on $\mathcal L_k$ and take all admissible packings at or above $t^0$. For any fixed $\gamma<\sigma/2$, their possible medians, after the usual symmetry and labeling, satisfy the following bounds.
* There are $O(k^{1/2-\gamma})$ bands of width $O(\sqrt k)$ in diagonal indices, with gaps at least $c k$. One may use the connected bands in [PhysicalPrices Proposition 2](PhysicalPrices.md) for the selected indices.
* There are $O(k^{1-\gamma})$ indices in total. In any conjugate interval of length $w\le1$ on the circle of $Tm/N$, the number is at most
$$
               C k^{1/2-\gamma}(1+w\sqrt k).                      \tag{2}
$$
For $w=O(\epsilon_k)$ the right side can be replaced by $O(k^{1/2-\gamma})$ by initially taking a slightly larger exponent $\gamma<\gamma'<\sigma/2$.

These bounds include the finite angles of [PricedRows](PricedRows.md), with any fixed bounds on the center adjustments. They are uniform in the location of the conjugate interval. Restricting the second phase to a fixed number of intervals of length $O(\epsilon_k)$ therefore excludes the possibility of carrying the loss there by varying just **one** center with all others fixed. We state the precise covering consequence in §5.

## 2. Residual force on the physical rectangle

The period of $P$ is $Mk$. Write $i=m\bmod M$, $j=m\bmod k$. Let $W(i,j)$ be the grid average of unit directions as in DigitPrices §2, with checkerboard of parity $i+j$, and $U=\nabla\mathcal U$ the vector of ordinary derivatives inside the square, with one-sided boundary values. When computing residuals at the boundary we take only tangential components. At interior samples we have
$$
 \Psi_m=P_m-P_{m-1}=W_x(i,j)/v+2\xi W_y(i,j),
       \qquad 1/v=2+O(k^{-2}),\quad 2\xi=2/s+O(k^{-2}).
$$
On a single wall the normal term is suppressed and the tangential term is doubled, and at a corner both vanish. These are the folded grid formulas of DigitPrices. We first show that the error
$$
                      E(i,j)=W(i,j)-U(i/M,j/k)                    \tag{3}
$$
has supremum $O(1/k)$ and on every interior row, separating the two parities of $i$, has variation $O(1/k)$ in $i$ on $1\le i<M$. Only the allowed tangential components of (3) are meant on walls.

The pointwise bound is a Riemann sum estimate for the direction $\mathcal K(u)=u/|u|$, set to zero at the origin. Pairing columns within each source row gives cells of diameter $O(1/k)$ and area $2/(Mk)$ for the chosen checkerboard, up to a boundary region of area $O(1/k)$. On the cells outside a disk of radius $C/k$, integrate the bound $O(1/(k|u|))$ for pointwise changes, and on the others use boundedness. The normalization error is $O(1/k)$ as well. This works for either parity, including coincidence at a source.

Here are details of the variation bound. In the difference from $i$ to $i+2$ the interior source columns cancel. On each source row $l$ there remains one entering and one leaving value of $\mathcal K$, with vertical argument $(j-l)/k$. The entering horizontal argument is in $[i/M,(i+2)/M]$, the leaving one in $[i/M-1,(i+2)/M-1]$. The analogous difference of the integral is exactly
$$
      \int_{i/M}^{(i+2)/M}\int_0^1
       \big(\mathcal K(x,j/k-y)-\mathcal K(x-1,j/k-y)\big)\,dy\,dx .
$$
In each end term first replace the horizontal argument in the discrete value by its average over the respective interval of length $2/M$. For a fixed $l$, the sum of absolute errors over all the steps of one parity is bounded by a constant: the intervals have disjoint interiors and each component of the direction has bounded variation on any line, including a line through zero. After summing in $l$ and normalizing, this costs $O(1/k)$. The vertical sum for each averaged term differs from the corresponding integral by $O(1/k)$ **before** multiplication by $2/M$, by the same line variation property. Its total cost over the row is again $O(1/k)$. Replacing the normalization $1/n$ by $2/(Mk)$ in these differences costs $O(1/k)$ in total since the relative change is $O(1/k)$ and there are $O(k^2)$ end values. This proves the variation assertion.

## 3. Integration of the error

Put
$$
       R_m=\Psi_m-\ell\big(\Phi(\pi(m+1/2))-\Phi(\pi(m-1/2))\big).
$$
At every interior sample
$$
        R_m=2E_x(i,j)+(2/s)E_y(i,j)+O(k^{-2}\log k).              \tag{4}
$$
In fact replace the step $(1/M,1/k)$ centered at the sample by $(1/(sk),1/k)$. As $M/k=s+O(k^{-2})$ and $\Phi$ is Lipschitz by PorousMinima, this costs $O(k^{-2})$ after multiplication by $\ell$. Use the directional equation there on the new segment, with $\ell(2/s)/k=1+O(k^{-2})$. Its average of $\psi$ differs from the center value by $O(k^{-2}\log k)$ by symmetric integration. For the derivative bound in this assertion, second derivatives of the mean distance are uniformly bounded since the inverse-distance kernel is integrable. Differentiating a second derivative once more in an interior coordinate leaves two boundary integrals of kernels bounded by $C/|u|$, by translation of the integration rectangle. They are $O(\log k)$ at distance at least a constant times $1/k$ from the walls, which holds along these interior half steps. This proves (4).

At $j=0,\ i\ne0$, the same segment average equals $2U_x(i/M,0)+O(1/k)$: the normal terms have opposite signs on the two halves and the tangential terms agree at the wall. Use the one-sided Hessian bound. The doubled tangential grid force therefore gives
$$
                     R_m=2U_x(i/M,0)+O(1/k).
$$
At $i=0,\ j\ne0$ the corresponding formula is $(2/s)U_y(0,j/k)+O(1/k)$. Each displayed wall main term has bounded variation along the wall. The single corner costs $O(1)$.

For every cyclic interval of indices the sum of $R_m$ differs from the fractional length times its complete sum by $O(\log k)$. Indeed the membership test for a fixed row and parity has step $2H/(Mk)=2Z/N$ modulo one, since
$$
                         m=Hi+(1-H)j\bmod Mk .
$$
This step differs from $2z$ by $O(k^{-2})$. For the vertical wall use the step $(1-H)/(Mk)$, within $O(k^{-2})$ of $-z$, and the horizontal wall has step $H/(Mk)$ near $z$. The discrepancy in counts for any subsegment of $O(k)$ steps is $O(\log k)$ by denominator blocks of the respective quadratic irrationals. The $O(1/k)$ change of argument across a segment is absorbed by testing arcs enlarged or shortened by this amount. Apply summation by parts and (3)–(4) on every row and parity, with $O(1/k)$ supremum plus variation for the main terms. The total of the absolute remainders in (4) is $O(\log k)$, and the wall errors cost $O(1)$ in total. This proves the assertion, and the complete sum is zero.

Hence $P_m-\ell\Phi(\pi(m+1/2))$ has oscillation $O(\log k)$. Its mean is $O(1)$ since the grid of midpoints is a full $M$ by $k$ rectangle on the torus, $\Phi$ is Lipschitz with mean zero, and $P$ has mean zero. This proves (1). There is a grid midpoint at distance $O(1/k)$ from any minimum, so at bounded price $\Phi(\pi(m))\le\min\Phi+O(\log k/k)$. Apply PorousMinima Theorem 1 with $r=\epsilon_k$ to obtain the rest of Theorem 1. $\square$

## 4. Using both phases in a physical box

In a square of side $\epsilon_k$ choose a reference index $m'$ among the selected ones. Work with lifts of the physical rectangle, splitting the square at the seams if necessary. The vertical and horizontal differences in lattice units are integers $a$ and $a+b$, both $O(k\epsilon_k)$. Consequently
$$
             m-m'=a+bH\bmod Mk,\qquad
       \frac{2m+1}{N}-\frac{2m'+1}{N}=b z+O(\epsilon_k/k)\bmod1.
                                                                    \tag{5}
$$
By DigitPrices Theorem 2 the first phase $(2m+1)/N$ belongs to a union of at most a polynomial in $\log k$ intervals of length $O(\epsilon_k)$. This uses the finitely many position labels and reflection. Because of bad approximability of $z$, distinct $b$ in this range give circle positions separated by at least $c/(k\epsilon_k)$. Thus there are at most a polynomial in $\log k$ possible $b$, using $k\epsilon_k^2=\log k$.

At fixed $b$ all the indices in (5), modulo $Mk$, lie in a single interval of length $O(k\epsilon_k)=o(k)$. By PhysicalPrices (3) with zero transverse displacement any two such selected indices differ by at most $O(\sqrt k)$ modulo $Mk$. Use two copies on the full period if needed. This proves the claimed band count by Theorem 1, absorbing the logarithms into $k^{\sigma/2-\gamma}$. For disjoint bands join indices at distance at most $c k$ as in the proof of PhysicalPrices Proposition 2. Each component still has width $O(\sqrt k)$ and each covering interval meets at most one component. On a band, $Tm/N$ moves in steps $z+O(N^{-2})$ so distinct indices have conjugates at distance at least $c'/\sqrt k$ by bad approximability. This gives (2), the claimed strengthening at $O(\epsilon_k)$ and the count over all angles. Bounded center adjustments cost at most a fixed factor by applying the same counts to the corresponding translates. This proves Theorem 2. $\square$

## 5. A consequence for continuous loss

Use the normalized interval $[\eta/\log k,c/\log k]$ and the orbits of PricedRows. Prescribe finitely many first-half median tuples on each grid, with the number of prescribed tuples bounded independently of the grid. Allow bounded perturbations, and in addition allow **one chain per tuple** to change its first center arbitrarily with all its remaining indices at the prescribed differences up to bounded errors. Require the conjugate of this first center to lie in a bounded number of intervals of length $O(\epsilon_k)$, also allowed to move with the grid. The total length of the set of normalized optimal losses in the interval obtainable in this way is
$$
                           O(k^{-\gamma}/\sqrt{\log k})            \tag{6}
$$
for every fixed $0<\gamma<\sigma/2$, hence $o(1/\log k)$. In fact apply Theorem 2 to the variable center and the per-tuple bound of PricedRows Theorem 1 to each resulting tuple. More generally (6) is multiplied by the number of prescribed choices if that number grows and the other constants stay fixed. This is a bound on actual score values, so includes switches between different configurations at a common score.

There can be several independently moving chains and the pressure need not restrict every phase to the intervals in this application. The result counts neither all the possible tuples by the number for one coordinate nor a pressure change as a jump. The extra power saving in (2) is a single-coordinate estimate.
