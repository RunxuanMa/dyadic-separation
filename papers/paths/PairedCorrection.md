# Bounded propagation of paired horizontal corrections

This is a quantitative replacement for the strip extension in [PressureRecovery §6](PressureRecovery.md). A large negative horizontal increment may be paid by a positive increment on its conjugate. Independent clipping of the values at the four endpoints can destroy this comparison. We give a repair by paths of bounded length even when the values before clipping are arbitrarily large.

## 1. Setup and statement

Use a sequence in PressureRecovery §§1–2, with the extractions there. Fix its seed. Write $F_I=N(f_I-f_I^0)$ for the array called $B_I$ there. The binary **long** labels are $Y_I^0$. Call a horizontal step $I\to I+Z$ low when $Y_I^0=0$, and eligible if it is physical in the sense of PressureRecovery §2 and both it and its conjugate are low. Eligibility is invariant under $I\mapsto TI$. Here $T^2=1$ and $TZ=Z$ modulo $N$. A diagonal step $I\to I+1$ is allowed except when $I$ is a center $C_i$. Use $\nabla,\nabla_Z$ for these forward differences.

Fix $C$ and an array of required increments $w$ with
$$
       \sum_I |w_I|\le C,\qquad
       F_b-F_a\ge\sum_{j=a}^{b-1}w_j-\epsilon                      \tag{1}
$$
on every segment of allowed diagonal steps, $0\le\epsilon\le1$. For $K\ge1$ write $[t]_K=\max(-K,\min(K,t))$.

**Lemma 1.** For any $K\to\infty$ with $K\le k$ there is an array $\chi$ satisfying
$$
 \begin{split}
    \nabla\chi_I&\ge w_I\qquad\text{on allowed steps},\\
    \nabla_Z\chi_I+\nabla_Z\chi_{TI}
       &\ge -C_1(\epsilon+k^{-2})\qquad\text{on eligible steps},\\
    \|\chi\|_\infty+\operatorname{Var}(\chi)&\le C_1 K,\\
    \frac1N\sum_I|\chi_I-[F_I]_K|
       &\le C_1\left(\epsilon+\frac K N+
                           \frac1N\#\{I:|F_I|>K-C_1\}\right).     \tag{2}
 \end{split}
$$
Here $C_1$ is independent of $K,k,\epsilon$. When $w_{-1-I}=w_I$, the array may be taken odd. Constants may depend on the fixed limiting sites, the uniform bounds of PressureRecovery and $C$.

## 2. Elementary comparisons

Use the gap coordinates of [PressureRecovery §6.1](PressureRecovery.md). A sample in gap $i$ lies at $\tau\in(A'_i,B'_i)$, a diagonal step inside it increases $\tau$ by $1/(Ne')$, and a low horizontal step moves to gap $i+1$ with the **same** $\tau$. Both endpoints are nonincreasing as $i$ increases. If a sample is in gap $i$, its horizontal step is low exactly when $\tau<B'_{i+1}$. These statements include the samples one half step from the endpoints.

Consider a path using allowed diagonals and low horizontal steps. Its horizontal count is bounded by a fixed $L$ since $B'_{i+h}=B'_i-1$, $\tau$ is nondecreasing, and the gap lengths are bounded. **All arrangements of the same steps** still stay in the indicated gaps and use low horizontal steps. Indeed all left endpoints are below the initial coordinate and all right endpoints are above the final one. This rearrangement need not preserve eligibility.

There is a fixed integer $J$ such that whenever $I,\ldots,I+J$ are low starts, for some $0\le j\le J$,
$$
                         \nabla_Z F_{I+j}\ge-C_2.                \tag{3}
$$
Choose a closed interval of positive length strictly inside a limiting low arc, away from the limiting cuts. The phases $T(I+j)/N$ hit this interval at least six times for a sufficiently large fixed $J$, uniformly in the starting phase by irrationality. In a fixed string for large grids there are at most three exclusions for proximity to vertical walls and one for a horizontal wall if the step must be in an open tile. At the selected start the conjugate long label is $O(1/N)$ by (4) of PressureRecovery. The ordinary horizontal inequality of CornerScale (7) gives (3) using boundedness of the labels. We also have
$$
  |F_I|\le C_3N/(1+\min_i |I-C_i|_N),\qquad
     \sum_{\rm allowed}(\nabla F_I)^-\le C_3                       \tag{4}
$$
by the mass and moment bounds.

## 3. First clipping

In each gap let $g$ start at zero at the first sample and have increments $w_I$ within the gap. Thus $|g|\le C$. Put
$$
           F_I^*=g_I+\max_{j\le I}(F_j-g_j),
$$
taking the maximum from the first sample of this gap. Then $F_I\le F_I^*\le F_I+\epsilon$ and $F^*-g$ is nondecreasing.

We describe the clipping with a fixed margin parameter $H>0$ to be chosen in §4. Use intervals $[-K+l_i,K+r_i]$ in gap $i$ and set
$$
             U_I=g_I+\max(-K+l_i,\min(K+r_i,F_I^*-g_I)).
$$
The constants $l_i,r_i$ are nonnegative, bounded in terms of $h,H,C$, and periodic with period $h$. Write $a_i,b_i$ for the respective limits of $A'_i,B'_i$. In any run of equal $a_i$ let $l_i$ start at zero and increase by $H+2C+1$ per index. Use equal $b_i$ and the same rule for $r_i$. The runs have length at most $h$.

Then $\nabla U_I\ge w_I$ on allowed steps. On any low horizontal step one has
$$
      \nabla_Z U_I \ \ge\ \min(H,\nabla_Z F_I^*) .                 \tag{5}
$$
In fact the only adverse clippings can be raising the source to the lower cap or lowering the target to the upper cap. In the former case the source must approach the limiting left endpoint by (4), since (4) also bounds the negative part in the right half of each gap by a fixed constant using the middle value. Likewise the latter case requires the target to approach its right endpoint. For a source at the lower cap the target is either in a compact part of its gap, near its left endpoint with the same limiting left endpoint, or near its right endpoint where its negative part is bounded. The ordered lower caps in the second case give a difference at least $H$. The other cases give this difference for large grids as well. The argument for a target at the upper cap interchanges right and left. This proves (5). We also have
$$
             \|U\|_\infty+\operatorname{Var}(U)=O(K),\qquad
             |U_I-[F_I]_K|\le\epsilon+C_H\mathbf1_{|F_I|>K-C_H}. \tag{6}
$$
For the variation use monotonicity after subtracting $g$ in each gap.

On every eligible step, with $a=\nabla_Z U_I,\ b=\nabla_Z U_{TI}$, we have
$$
       \text{either }\ \max(a,b)\ge H
       \quad\text{or}\quad a+b\ge-O(\epsilon+k^{-2}).             \tag{7}
$$
Indeed in the second case each difference is at least the corresponding raw difference of $F$ minus $\epsilon$. The physical length comparison, as in PressureRecovery (6), gives for the original long labels
$$
          N(Y_I+Y_{TI})\ge-C_4 (Y_I^2+Y_{TI}^2+k^{-2}).
$$
The actual vertical difference is $O(B(|Y_I|+|Y_{TI}|+1/k))$ using the wall retreat estimate there, and restoring the vertical walls only increases the oriented horizontal component. Since both labels are bounded and both upper bounds are $(H+\epsilon)/N$ by (5), the displayed inequality first gives lower bounds $-O_H(1/N)$ on the labels and then the required error.

## 4. Assigning margins to horizontal pairs

For a path as in §2 starting at $I$ and ending at $I'$ with $l$ horizontal steps and $d$ diagonal steps, if $d\ge Jl$ then
$$
           U_{I'}-U_I\ge\sum_{\text{original diagonal steps}}w_j-C_5.       \tag{8}
$$
Indeed rearrange the steps, using up to $J$ diagonal steps to find (3) before each horizontal one, and using the remaining diagonal steps at the end. The whole rectangle has the required low comparisons by §2. By (5) the horizontal costs in this arrangement are bounded below by $-C_2-1$ independently of $H$. The total absolute diagonal cost in either arrangement is at most $(L+1)C$ by splitting into ordinary segments. Thus $C_5$ is fixed independently of the clipping constants.

Let $P_0=(J+1)(L+1)+2$. We assign numbers $m_e\in[1,H]$ to eligible **pairs** $e=\{I,TI\}$. Call a pair marked if one of its two starting phases lies in a fixed small neighborhood of
$$
                            \mathcal A=\{X_i,X_i-z:0\le i<h\}.
$$
Use this relation on marked pairs. A successor is a marked pair containing an index of the form
$$
            I+Z+d+bZ,\qquad d,b\ge0,\quad d+b\le P_0 ,
$$
where $I$ is either index of the preceding pair. This relation has bounded path length and no cycles if the neighborhoods are sufficiently small. Indeed track both phases, allowing their order to be interchanged. In one step of the relation they advance by $(1+b)z$ and $(1+b+d)z$ up to $O_{P_0}(1/N)$, since $TZ=Z$. In a string of $2|\mathcal A|+1$ marked pairs, one of the two tracked phases would have to visit the same neighborhood twice. The distance of $jz$ to the integers has a strictly positive minimum over $1\le j\le(2|\mathcal A|+1)(P_0+1)$. Neighborhood radii less than a tenth of this minimum rule out the string for all large grids. This uses the **two** indices even when one pair is entered at one index and left at the other.

Set the unmarked margin $m_0>C_5+C_2+2$ large enough that any $\nabla_Z U_I<-m_0$ on an eligible start requires a marked pair. This is possible by (4)–(5), independently of $H$. On marked pairs use
$$
             m_e=m_0(2L+4)^{1+d_e}
$$
where $d_e$ is the maximum number of further steps of the marked relation from $e$. Now choose the fixed $H$ larger than all these bounds. Along any path of at most $P_0$ steps starting with a marked horizontal step of pair $e$, the sum of the margins of the **subsequent** eligible horizontal steps plus $C_5$ is strictly less than $m_e$. Each later marked pair on this path is a successor of $e$ and there are at most $L$ horizontal steps in total.

## 5. The repair

Use paths of allowed diagonal and eligible horizontal steps, starting with a horizontal step $I\to I+Z$ of pair $e$ such that
$$
                             \nabla_Z U_I<-m_e .                  \tag{9}
$$
It is marked. For a path ending at $I'$ put
$$
     r(\text{path})=U_I-U_{I'}-m_e
                      +\sum_{\text{diagonal steps}} w_j
                      +\sum_{\text{later horizontal steps}}m_{e'} .
$$
All paths of length exactly $P_0$ have strictly negative $r$, by (8) and the bound just proved, since $P_0-l\ge Jl$ for $l\le L$. Let $R_{I'}$ be the maximum of zero and the values of $r$ over the paths ending there of length **less** than $P_0$. Define $\chi=U+R$.

By extending a maximizing path by one step,
$$
 \begin{array}{ll}
    \nabla\chi_I\ge w_I &\text{on allowed steps},\\
    \nabla_Z\chi_I\ge m_e &\text{on eligible steps if } R_I>0,\\
    \nabla_Z\chi_I\ge-m_e &\text{on all eligible steps}.
 \end{array}                                                      \tag{10}
$$
For a path extended to length $P_0$, the zero in the definition of the maximum suffices. At $R_I=0$ the diagonal statement follows from that for $U$ and the last inequality follows from (9) by using just one step when needed. If either source in a pair has positive repair, (10) gives a nonnegative paired difference. If neither does, the differences can only have increased from (7), and when one of them was at least $H$ use (10) on its partner. Thus the horizontal conclusion in (2) holds, also at a self-conjugate start.

It remains to check the total cost of the repairs. Call $I$ a starting index if (9) holds. There are $O(K)$ starting indices. Except within $J+1$ steps of a low endpoint, (3),(5) give a horizontal difference at least $-C_2-1$ within $J$ steps. Reaching this difference from (9) requires at least one unit of variation on one or both of the two ordinary segments of length $J$ at the source and target, since $m_0>C_2+2$. These segments have bounded overlap, proving the count by (6). More generally on all low starts the sum of
$$
                       (-\nabla_Z U_I-C_2-1)_+
$$
is $O(K)$, by the same argument with the actual amount of variation and the trivial supremum bound at the bounded number of endpoints.

There are only boundedly many paths per starting index, and any fixed directed step occurs in boundedly many paths of lengths less than $P_0$. This last bound follows by reading the word of steps from the specified step in both directions. The positive part of each $r$ is bounded by the sum of the negative magnitudes of the $U$ increments on the path plus a constant. The variation bound (6), the preceding horizontal sum and the path count give $\sum R_I=O(K)$. Hence also $\operatorname{Var}R=O(K)$. This proves all the estimates in (2). For symmetric $w$ replace $\chi_I$ by $(\chi_I-\chi_{-I})/2$. Diagonal reflection is $I\mapsto-1-I$, horizontal reflection is $I\mapsto-I-Z$, and $[F]_K$ is odd. This proves Lemma 1. $\square$

The constant for propagation depends on the seed and need not be small. No bound on the number of active contacts or optimizing branches is part of the argument.

## 6. Finite stress test

Run
~~~
python3 -B scripts/peak_paths/paired_correction.py
~~~
The [integer regression](../../scripts/peak_paths/paired_correction.py) implements the path maxima by dynamic programming and tests (10) and the paired sums directly. It uses the actual permutations, center gaps and wall exclusions on four grids with 913,136 indices in total. The heights are synthetic. They have positive horizontal increments except for strings of two, four, seven and six isolated adverse steps at successive gap labels, each with a distinct compensating conjugate. There are 56 samples with a positive repair. These tests exercise the path rule, including simultaneous propagation. The lemma for arbitrary heights satisfying the hypotheses uses §§1–5.
