# A finite pressure program with the physical pairs retained

For a fixed tuple and row law there is a linear program on the actual two diagonal orders. It captures pressures of **both** traces to $O((\log k)^2/N)$ in the comparison below, even if all minimizing ordinary tests concentrate on collapsing cells. Its dimension grows with the grid. The law enters only through one signed weight per row, as in [OrderedPressure](OrderedPressure.md). The new program allows a negative horizontal correction paid for by its conjugate.

## 1. The program

Use [PricedRows §1](PricedRows.md) with the finite support and refinement of [PairedTests §§1–2](PairedTests.md). The seed is fixed, ordinary primitive, $4\mid h$, $h>4$. Use $d=\Gamma(t)/(Ge)$, $N=2Mk$, $b_k=(\log k)^2/N$, $\omega_k=(\log k)/k$. Work at the closed or strict optimum with normalized loss $L$ in
$$
               [\eta/\log k,c/\log k],\qquad 0<\eta<c,
$$
where $c$ is sufficiently small. Use the same near optimizers $Y$ as in PricedRows. We allow the usual extraction, including exact $T$-chains of centers $C_i$, the radius $R\ge1$, and averages $B_k(C,u)$ of [PricedRows (2)](PricedRows.md). The laws $u$ are cumulative probabilities supported on $[-R,R]$ in offset units, with reflection and [the usual horizontal comparisons](ImplementRows.md) using the actual low memberships of GridPressure §1.

Write $P=1$, $Q=T$, $Z=T+1$ for the grid steps, $f^0$ for the unsplit primitive and $H^0,Y^0$ for its binary labels. On $\mathbb Z/N$ use the two sets
$$
 \begin{split}
  \mathcal B&=\{I:Y_I^0=0\},\\
  \mathcal E&=\{I:I,TI\in\mathcal B,\ I\text{ physical},
                                      \ I,TI\notin\mathcal A\}.
 \end{split}
$$
Here physical means that the horizontal step does not cross a vertical wall in its interior, as in [PressureRecovery §2](PressureRecovery.md). For each chain of $m$ centers starting at $C$, include in $\mathcal A$ the starts
$$
         C+iT+j,\qquad -1\le i<m,\quad -R\le j\le R.
$$
Use both halves throughout. The modified core of [ImplementRows §2](ImplementRows.md) differs in its long labels from $Y^0$ only on $\mathcal A$. Both $\mathcal B$ and $\mathcal E$ are invariant under $I\mapsto-I-Z$ and $\mathcal E$ is also invariant under $T$.

For a chain and $-R<j\le R$, let $a$ index this row, write $u_0(j)=0,u_{m+1}(j)=1$ and put
$$
  f_a=\frac12\left(\sum_{i=0}^m (u_{i+1}(j)-u_i(j))^2-1\right),
  \quad G_a=\{TC+jT+i:-1\le i<m\},\qquad
                       \mathcal Q'_k=2\theta'_k A^2 .
$$
Define $r_I=-\mathcal Q'_k f_a/(m+1)$ on $G_a$, zero elsewhere. These are disjoint groups of consecutive diagonal **steps**, away from the center steps. Regard $f_a$ as a signed weight, distinct from a grid primitive. The program has variables $\beta\in\mathbb R$ and a real array $\chi$, with $\nabla,\nabla_Z$ denoting forward differences by $1,Z$. Let $K=C_0\log k$ and define
$$
 \begin{split}
 \mathscr P(C,u)&=\frac{1}{\mathcal Q Ge}
    \max\left\{\beta-\frac GN\sum_{I\in\mathcal B}\nabla_Z\chi_I\right\},\\
 |\beta|,\ \|\chi\|_\infty&\le K,\\
 \nabla\chi_I&\ge \beta/N+r_I\qquad(I\notin\{C_i\}),\\
 \nabla_Z\chi_I+\nabla_Z\chi_{TI}&\ge0\qquad (I\in\mathcal E).
 \end{split}                                                       \tag{1}
$$
The $\mathcal Q$ in the normalization is the constant $2\theta A_*^2$. The program is symmetric under $\chi_I\mapsto-\chi_{-I}$, using $r_{-1-I}=r_I$, hence we may take odd arrays. The program is feasible for all these laws on sufficiently large grids. Indeed integrate $|r_I|$ inside each gap between center steps, starting afresh after each center, and add a sufficiently large fixed multiple of $-f^0$. This last array has increment $hA/N$ off centers and $Z$-increment $A e_Z$ on $\mathcal B$, where $e_Z=hZ/N-p_0\to e>0$. Take $\beta=0$ and use the fixed radius. The maximum exists by compactness.

**Theorem 1.** One can choose the fixed constants, including $C_0$, so that for each such $Y$ there are laws with
$$
          d\le \frac{\Gamma(\delta(Y))}{Ge}
                          \le \mathscr P(C,u)+O(b_k),\qquad
                \mathcal L_k(Y)=B_k(C,u)+O(\omega_k).             \tag{2}
$$
Conversely, for **every** law at these centers with $\mathscr P(C,u)$ bounded below by a positive constant there is an actual packing $\widetilde Y$ such that
$$
           \delta(\widetilde Y)>t(\mathscr P(C,u)-C_1 b_k),
        \qquad \mathcal L_k(\widetilde Y)=B_k(C,u)+O(\omega_k).   \tag{3}
$$
The same construction applies to other tuples with the fixed geometric margins used below, the same price and derivative bounds, and any fixed $C_0>0$. The upper comparison includes all global competitors approaching either optimum in the stated range. The maximizing program values in (3) need not be attained as actual separation parameters.

## 2. Lumping the diagonal requirements

Let $f^c$ be the core primitive with the given probabilities and no correction. Put $D_I^c=\theta'_k H_{TI}^c(A-H_{TI}^c)$ with its short labels. On a group $G_a$ the values of $H_{TI}^c$ are precisely $A$ times the successive differences in the formula for $f_a$. Hence
$$
            \sum_{I\in G_a}D_I^c=-\mathcal Q'_k f_a
                                     =\sum_{I\in G_a}r_I .        \tag{4}
$$
Outside all groups $D_I^c=0$. The formulas, disjointness and constancy of conjugate memberships use [GridPressure §1](GridPressure.md) and ImplementRows (5). We need only fixed sufficiently large break margins at each fixed radius and the stated separations of the conjugates from the centers and from different groups in a gap. The full $-R\le j\le R$ range in $\mathcal A$ is important.

One may replace the lower increments $D_I^c$ by $r_I$, or conversely, by adding to $\chi$ the partial sums of their difference inside each group. Use zero before and after it. This addition is odd by the reflection of the steps and (4). It is bounded by a fixed constant, supported on a bounded number of vertices, and changes the normalized low sum in (1) by $O(1/N)$. No term at a retained horizontal constraint changes. Indeed each intermediate vertex is $v=TC+jT+i$ with $0\le i<m$. Both $v$ and $v-Z$ are in $T\mathcal A$, using $i-1,j-1$ for the latter. They cannot occur as sources of the comparisons in $\mathcal E$ or their conjugates. This proves the assertion for both incoming and outgoing comparisons at $v$. When using this observation we allow the fixed change in the box bound on $\chi$ on the receiving side.

## 3. An upper bound for both traces

Use the refined laws and intermediate packing $Y'$ of PairedTests §2. In particular $\delta(Y')\ge\delta(Y)$, and the price assertion of (2) holds for the **original** packing by PricedRows and the $O(1/k)$ refinement of the laws. With the notation of PairedTests (6), there are $\beta,\chi$ with the required diagonal increments $D_I^c$ off centers, $|\beta|+\|\chi\|_\infty=O_\xi(\log k)$, and
$$
 \begin{split}
  \nabla_Z\chi_I+\nabla_Z\chi_{TI}&\ge-\varepsilon
                                      \qquad(I\in\mathcal E),\\
  \beta-\frac GN\sum_{\mathcal B}\nabla_Z\chi
    &\ge\mathcal Q\Gamma(\delta(Y'))+c_5R_1
                                  -O(\xi R_1)-O_\xi(\tau),\\
       \varepsilon&=C_6\xi R_1+C_\xi\tau .
 \end{split}                                                       \tag{5}
$$
Here $R_1$ is the absolute sum in PairedTests, $\tau$ its trimming level and $\xi$ its small constant. The coefficients of $\xi R_1$ are independent of the order statistic $A_0$, and for fixed $\xi$ the coefficients of $\tau$ are independent of $A_0$ too. The parameter $\beta$ is bounded there by the absolute sums in the clipping estimates and the bounded separation parameter.

Add $\varepsilon(-f^0)/(2A e_Z)$ to $\chi$. This gives the required paired inequality, improves every allowed diagonal increment and costs at most a fixed multiple of $\varepsilon$ in the objective, independently of $A_0$. Choose $\xi$ small enough and then $A_0$ large enough. Indeed by PairedTests (7) either $\tau=O(b_k)$ or $R_1\ge A_0\tau/16$. Thus the last two errors, including this change, are absorbed up to $O(b_k)$. Now use §2 to replace $D_I^c$ by $r_I$. These last constants may depend on the fixed radius. Take $C_0$ large enough to include the resulting array and $\beta$. This proves (2).

## 4. Strict recovery from the program

Take an odd optimizer in (1) and return to the individual requirements $D_I^c$ by §2. Write $K_1=\log k$. Then
$$
                     \|\chi\|_\infty+\operatorname{Var}\chi=O(K_1).
$$
In fact the negative variation off centers is at most $|\beta|+\sum |D_I^c|$, and the center steps contribute at most $2h\|\chi\|_\infty$. Use periodicity for the positive variation.

Mix each law with the uniform law on $[-R,R]$ with fraction $C_2 K_1/N$. Denote the resulting primitive and labels by $f^b,H^b,Y^b$ and use $D^b$ in the same way as $D^c$. The core mass at each center and the core long sum on every pair meeting $\mathcal A$ are at least
$$
                         \frac{A C_2 K_1}{(2R+1)N}.               \tag{6}
$$
For low conjugates use the nonnegative original difference $u_{i+2}(j+1)-u_{i+1}(j)$, for high conjugates its lower bound $-1$. The uniform laws have strictly positive differences including the two exterior comparisons for $-R\le j\le R$. These facts also show that no additional pair with both binary labels low needs protection outside $\mathcal E$ and the exempt set, apart from nonphysical starts where there is no edge to check.

The diagonal lower requirements change on the groups by $O(C_2 K_1/N)$ per step and nowhere else. Modify $\chi$ by $O((1+C_2)K_1/N)$ in supremum and variation to have
$$
 \begin{split}
  \nabla\chi_I&\ge\beta/N+D_I^b+(K_1/N)\mathbf1_{\bigcup_a G_a}(I)
                                               &&(I\ne C_i),\\
  \nabla_Z\chi_I+\nabla_Z\chi_{TI}&\ge C_3 K_1/N
                                               &&(I\in\mathcal E). \tag{7}
 \end{split}
$$
Here $C_3$ can be arbitrarily large and fixed, with the modification constant also depending on $C_3$. Integrate the required increases from zero after each center, take the odd part, then add a suitable nonnegative multiple of $-f^0$ as in §1. In particular the leading bounds $O(K_1)$ on $\chi$ and its variation may be fixed **before** choosing $C_2,C_3$, for large enough grids.

Use the second primitive of [PressureRecovery §7](PressureRecovery.md), setting
$$
 \begin{split}
  R_I&=\theta'_k(A-2H_I^b)(\chi_{I+T}-\chi_I),\qquad
       \bar L=N^{-1}\sum_I R_I,\\
  \nabla p'_I&=(R_{TI}-\bar L)/N^2,\qquad
              f=f^b+\chi/N+p'
 \end{split}
$$
with mean-zero $p'$. As there, $p'$ is odd, has supremum and variation $O(K_1/N)$, and has $T,Z$ differences $O(K_1/N^2)$. For the latter assertion the variation of the $T$ difference is bounded by $\operatorname{Var}(R)/N^2$ using $T^2=1\bmod N$, and this difference has mean zero. The leading constants here are independent of $C_2,C_3$. The change from (1) to the true mean gives
$$
              \beta-\bar L=\mathcal Q Ge\,\mathscr P(C,u)
                                              +O(K_1/N).          \tag{8}
$$
Indeed $H^b$ differs from $Y^0$ on a bounded number of steps and the sum of the absolute changes in replacing $\nabla_T$ by $\nabla_Z$ is $O(K_1)$. Now use zero total increment and $2\theta'_k A=G+O(1/N)$. Include the changes of $\chi$ in §§2 and 4. The error constant in (8) can depend on $C_2,C_3$.

Choose target $d'=\mathscr P(C,u)-C_1 K_1^2/N$, so $|d'|=O(K_1)$ by the box. Use zero normal retreats and [CornerScale (6)–(7)](CornerScale.md). Outside $\mathcal A$ and its conjugate any physical long pair with positive core sum has fixed margin. On the exempt pairs use (6) with $C_2$ sufficiently large. On the remaining physical comparisons use (7) with $C_3$ large, covering the $Z$ differences of $p'$ and the required increase $O(B K_1/N^2)$ in enlarged length. Indeed the increase from $u$ of CornerScale in the horizontal component is $B/(2v)$ times the new long sum. These choices make all required horizontal lengths strictly greater than the target.

On the diagonals the right side of CornerScale (7) for this target is
$$
             D_I^b+(\mathcal Q Ge\,d'+R_{TI})/N
                                                +O(K_1^2/N^2).
$$
This uses the short difference bound on $p'$ and the exact quadratic expansion. On centers the core contribution to $N x_I$ dominates the corrections by (6) for $C_2$ sufficiently large. Elsewhere $N x_I$ is at least
$$
          D_I^b+(\beta+R_{TI}-\bar L)/N
                            +(K_1/N)\mathbf1_{\bigcup_a G_a}(I)
$$
by nonnegativity of the core and (7). Multiply this **lower bound** by the positive factor $1+O(1/N)$ in CornerScale. On the groups the resulting $O(1/N)$ error in $D_I^b$ is covered by $K_1/N$. Off the groups $D_I^b=0$. By (8) a sufficiently large $C_1$ covers the remaining $O(K_1^2/N^2)$ errors with strict room. All non-neighbor distances retain fixed margins, and the reflected displacements with zero normal retreats respect the walls.

The absolute mass change from the initial core is $O(K_1/N)$ by the variation estimates and the mixing fraction. In the price formula of [PricedRows §4](PricedRows.md) this costs $O(\omega_k)$ since $\|P\|_\infty=O(k)$. The fixed-radius core contributes $B_k(C,u)+O(1/k)$ using the same reference and the bounded-offset expansion. This proves (3). $\square$

## 5. How the law enters

For one fixed grid and center tuple the value $\mathscr P$ is a concave polyhedral function of the signed vector $(f_a)$ on the box of possible row weights. It is nondecreasing in every coordinate. In fact that box can be enlarged by any fixed amount and feasibility still holds as in §1. In the dual of (1) all coefficients of $f_a$ in the upper bounds are nonnegative because relaxing a diagonal bound uses a nonnegative multiplier. Feasibility and the fixed boxes give the minimum of a finite list of these affine upper bounds by linear programming duality. Consequently $\mathscr P(C,u)$ is a minimum of finitely many sums of squares of affine forms in $u$ plus constants. A nonnegative multiple of a single row weight has this form by definition.

For instance, consider a finite collection of tuples with the uniform comparisons (2)–(3), covering all the actual data. Write
$$
   H_{\rm pair}(d)=\min\{B_k(C,u):\mathscr P(C,u)\ge d\},
$$
using all their laws and $+\infty$ for the empty set. Then at each of the two traces in the loss range,
$$
      H_{\rm pair}(d-C b_k)-C\omega_k
                      \ \le\ L\ \le\
      H_{\rm pair}(d+C b_k)+C\omega_k .                            \tag{9}
$$
Use (2) for the left inequality and strict recovery from a minimizing tuple at the higher threshold for the right inequality. The relevant $d$ tend to the positive $D_*$ by PricedRows. Uniform finite choices of the extraction constants with their own break thresholds are justified by the finite-union argument of [FaceRounding §1](FaceRounding.md).

The fixed-grid convex hull and concavity arguments of [PriceCurves](PriceCurves.md) apply to (1), using just one cut coordinate for its minimum. There is no grid-independent bound here on the number of its supporting quadratics. In particular (9) does not transfer the affine face formula of [FaceMotion](FaceMotion.md) to the new program. The difference of (1) from the ordinary pressure table, and possible continuous variation inside the remaining pressure errors, still matter for a jump proof.

### Replay

Run with SciPy and NumPy
~~~sh
python3 -B scripts/peak_paths/paired_program.py
~~~
On 24 profiles on Pell grids the script checks 192 groups, the two exemptions at each of 1,920 intermediate samples, reflection of the primitive changes, and the horizontal core margins at 2,640 modified starts. It also checks primal and dual witnesses over the rationals for 144 small programs with synthetic diagonal fees. In 14 comparisons the optimum with physical pairs is strictly above the value obtained by imposing nonnegativity at each individual low start. These comparisons need not come from square optimizers. The proof of the pressure estimates is analytic.
