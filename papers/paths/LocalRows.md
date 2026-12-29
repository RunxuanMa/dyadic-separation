# A row comparison at unchanged separation

An active price can be used **before passing to the limit**. We move a finite run of actual vertices, balancing the changes of squared length on the other diagonal. This gives necessary inequalities on the laws contributing to the scores of [PricedRows](PricedRows.md). In particular a one-column chain has an integer mean offset up to the precision needed for the price estimate. For chains where the diagonal derivative exceeds the threshold in §2, any nonintegral rows remaining after a small projection must have a strictly profitable last such row, with an explicit form.

## 1. A test on the original points

Use the ordinary even primitive seed and the notation of [CornerScale §3](CornerScale.md), [PressureRecovery](PressureRecovery.md) and [BandMinima](BandMinima.md). In particular $P=1,Q=T,Z=P+Q$ denote steps, $x_I,H_I,Y_I$ the three labels, $B\asymp 1/N$, $N=2Mk$, and $\Psi_I=P_I-P_{I-1}$ uses the **score** primitive. Use bounded normalized loss at $t\ge t^0$. Test either a closed optimizer or a packing of separation strictly greater than $t$ with score at least $F_n(t+)-k^{-8}$. One can also allow the same score error at the closed optimum. All constants can depend on the fixed seed, loss bound and fixed size of the neighborhood.

Consider a fixed finite run $I_i=I_1+(i-1)T$, $1\le i\le m$, staying with its immediate neighbors in a compact subset of one open reflected tile in physical coordinates. We use the unfolded coordinates in that tile. Set
$$
 \begin{split}
    r_i&=\min(x_{I_i},Y_{I_i}+Y_{T I_i}),\\
    h_i&=H_{I_i}+\nu x_{T I_i},\qquad
             \nu=J\cdot\bar J/|J|^2,\\
    E_i&=\bar E_0+B(J H_{I_i}+\bar J x_{T I_i}),\qquad
    s_i=\frac{|E_i|^2-(\ell t)^2}{B^2|J|^2}\ge0 .
 \end{split}                                                       \tag{1}
$$
Here $J,\bar J$ are the vectors in CornerScale (6), $\bar E_0$ the reflection of $E_0$ in the horizontal direction (change the sign of its second coordinate). For $h_i,E_i,s_i$ use also $i=0$. These are actual edges in the enlarged square, expressed after unfolding. Wall restoration changes none of them.

**Theorem 1.** If $\Psi_{I_i}\ge 1/k$ throughout the run, then
$$
             \min_{1\le i\le m} r_i
                           \le (h_m-h_0)_+ + O(1/N).             \tag{2}
$$
More precisely let $v_0=v_{m+1}=0$, $0<v_i\le r_i-C/N$ for $1\le i\le m$, $V=\max v_i\ge 1/N$, and $\nabla v_i=v_{i+1}-v_i$. For a sufficiently large fixed $C$,
$$
 \sum_{i=0}^m\big((\nabla v_i)^2+2h_i\nabla v_i\big)
                   +\min(V,\sum_{i=0}^m s_i)\le C V/N .           \tag{3}
$$
In particular the slack on the other diagonal can make the test stronger. All subruns are allowed.

**Proof.** Move vertex $I_i$ in the enlargement by
$$
                     B(v_i J+B w_i\bar J),
$$
where $w_0=w_{m+1}=0$ and $|w_i|\le C_0 V$. The indexed vertices are distinct in the same tile. Fold the moved points back into the square. A non-neighbor distance has a uniform margin, since before displacement the only directions of length tending to one are $\pm P,\pm Q,\pm Z$ and all displacements are $O(B)$. The only affected $Q$ edges are (1).

Choose $0\le s_i'\le s_i$ with sum $\min(V,\sum s_i)$. CornerScale (6) gives $2\bar E_0\cdot J=-BA|J|^2$ and $\bar E_0\cdot\bar J=1+O(1/N)$. The change of the squared length of edge $i$, divided by $B^2|J|^2$ and augmented by $s_i'$, is
$$
 b_i+\frac{2\nabla w_i}{|J|^2}+O(V/N),\qquad
 b_i=(\nabla v_i)^2+(2h_i-A)\nabla v_i+s_i' .
$$
Set $\nabla w_i=|J|^2(\bar b-b_i)/2$ with $\bar b$ the arithmetic mean of the $b_i$. These increments sum to zero. They give the required bound with $C_0$ independent of $C$ since $V$ is bounded by the label bound. Also $\sum b_i$ is the left side of (3). Thus a violation of (3) makes every affected $Q$ edge strictly longer than $\ell t$.

Each incoming $P$ or $Z$ edge increases its length for $v_i>C_1 V/N$, since its scalar product with $J$ is bounded below by a positive constant. For a smaller $v_i$ the correction could matter. To ensure the sign for **all** $i$, first replace every $v_i$ by $v_i+C_2 V/N$ before doing the balancing, keeping $v_0=v_{m+1}=0$. Use the original $s_i'$ and $V$. For fixed $C_2$ this costs only $O(C_2 V/N)$ in the sum and the same uniform $C_0$ can be used (bound the new size by $2V$). Choose $C_2$ first to ensure the incoming sign. The outgoing $P$ and $Z$ edges have, after the move, squared lengths minus $(\ell t)^2$ equal respectively to
$$
       2B(x_{I_i}-v_i)+O(B/N),\qquad
       (Bu/v)(Y_{I_i}+Y_{T I_i}-v_i)+O(B/N).
$$
Here $u,v$ without indices are the reference lengths in CornerScale. This follows by the edge formulas there and $(\ell t)^2=u^2+O(B/N^2)$ by [StrictLinks (1)](StrictLinks.md). Hence these edges are also strictly feasible by choosing $C$ large after $C_2$.

Finally the directional derivative of the score in unit-square coordinates along the entire change is
$$
       \frac{nB}{2\ell}
             \left(\sum_{i=1}^m v_i\Psi_{I_i}+O(V/N)\right).
$$
Indeed at the reference grid the coefficient for $J$ is given by the interior rectangle formula of [DigitPrices §2](DigitPrices.md). The parity there is the parity after unfolding, and $\bar J$ has bounded coefficient. For the actual vertices the unit direction averages change by $O(B/\ell)$ since all physical displacements are $O(B/\ell)$ and the average reciprocal distance is bounded by summing on dyadic annuli down to the grid spacing. The derivative is at least $c V/k^2$ for large grids. Convexity of the sum of norms gives this much improvement, greater than the allowed score error. This proves (3) for both comparisons. Taking all $v_i=v_*$ gives $2v_*(v_*-h_m+h_0)$ before adding the nonnegative slack. Taking $v_*=\min r_i-C/N$ whenever it is at least $1/N$ proves (2). $\square$

For a **closed** optimizer there is an exact contact statement. At any interior $I$ with $\Psi_I\ge1/k$ and both outgoing $P,Z$ edges slack, both incident $Q$ edges must be tight. Otherwise use direction $J+\omega\bar J$ with $\omega=O(B)$ chosen perpendicular to the one tight $Q$ edge, or zero correction if neither is tight. Such a correction exists by the scalar product bounds above. The incoming edges open, a perpendicular motion increases the tight length, and an arbitrarily small positive step increases the score. This last infinitesimal argument is unnecessary for (2)–(3).

## 2. Consequences at the actual prices

Take the hypotheses of [PricedRows Theorem 1](PricedRows.md), including the loss interval $[\eta/\log k,c/\log k]$ with $4\mid h$, $h>4$. Use the score tolerances of §1, available for both traces. Work on the extracted fixed lists with radius $R$, centers $C_i$, cumulative laws $u_i(j)$ and error $\epsilon=\sqrt{\log k/k}$. For a chain of $m$ columns use local indices $1,\ldots,m$ and $u_0=0,u_{m+1}=1$. Let $H^b_j$ be one on high and zero on low at its row angle in [GridPressure §1](GridPressure.md). Put
$$
                U_i(j)=\min(u_i(j+1),u_{i+1}(j+1)+H^b_j).
$$

**Theorem 2.** In each independent chain either all its first moment price terms are $O(1/k)$, or we can choose the chain or its reflection so that the following holds. At every $-R\le j\le R$ and $1\le a\le b\le m$, suppressing $j$ in the entries,
$$
      \min_{a\le i\le b}(U_i-u_i)
               \le (u_{a-1}-u_a+u_{b+1}-u_b)_++O(\epsilon).      \tag{4}
$$
In this second case the laws can be changed by $O(\epsilon)$ in all entries to obey (4) with zero error and retain all the comparisons of [ImplementRows (1)](ImplementRows.md). This last projection is for computing the **price**, changing it by $O(1/k)$, with no claim of retaining the pressure to that precision.

**Proof.** By BandMinima (5), $\Psi$ varies by $O(1/k)$ between all bounded offsets of the chain. If $|\Psi_{C_1}|\le C_R/k$ the price assertion is immediate. Otherwise, choosing $C_R$ large enough, orient the chain with all the indicated $\Psi\ge1/k$. This is possible since $\Psi_{-I}=-\Psi_I$, reflected centers are $-1-C_i$ in reverse order, and the reflected cumulative entries are $1-u_{m+1-i}(1-j)$. Each row run $I_i=C_i+j$ stays in the physical interior by [PhysicalPrices](PhysicalPrices.md), since its centers approach the minimum set and any fixed number of $1,T$ steps stays in the same tile.

At these offsets we have, for the original packing,
$$
 \begin{split}
  x_{I_i}/A&=u_i(j+1)-u_i(j)+O(\epsilon),\\
  H_{I_i}/A&=u_{i+1}(j)-u_i(j)+O(\epsilon),\\
  Y_{I_i}/A&=u_{i+1}(j+1)-u_i(j)+O(\epsilon),\\
  Y_{T I_i}/A&=H^b_j+O(1/k),\qquad x_{T I_i}=O(1/k).
 \end{split}                                                       \tag{5}
$$
The short formula includes $i=0$ at $I_0=C_1-T+j$. The conjugate mass bound holds there too. For the first three use [FiniteRecovery (5)–(6)](FiniteRecovery.md) and the original-law comparison in PricedRows §3. At exterior cuts the other cumulative is within $O(\epsilon)$ of its endpoint, even for a break of size $o(k)$, by the diverging break margin and PricedRows (5). The last line uses the $ck$ separation of the conjugates and their translates from the centers and the cumulative tail bound in PressureRecovery (4). The resulting binary label is common throughout the run by GridPressure §1. Substitution into (2) gives (4).

With all choices fixed these conditions with zero error are a finite union of closed polytopes. More explicitly select a minimizing index and argument on the left of (4) and a maximizing argument on the right at the original law, retaining their linear order comparisons. Add the ordinary finite law constraints. If this choice occurs for arbitrarily large grids it is feasible at zero error by compactness. The linear error bound of [CutValues Lemma 2](CutValues.md) applied on the box gives a solution within $O(\epsilon)$, uniformly over the finitely many choices. Reflect back if needed. The moment prices change by $O(\epsilon/\sqrt{k\log k})=O(1/k)$ by PricedRows §4. $\square$

### The last fractional row

Take the projected laws in the orientation of (4). If any entry lies strictly between zero and one, consider the largest $j$ with such an entry. Then every maximal string of fractional entries in that row is a **constant dip** of length one or two, with both immediate neighbors equal to one. In particular
$$
                f_j=d+\sum_{\text{dips}}(1-v)^2>0,               \tag{6}
$$
where $d$ counts descents from one to zero and $v$ is the value on the respective dip.

Indeed at every fractional entry $U_i=1$ since the next row is binary and $U_i\ge u_i$. In a maximal string choose a maximal plateau of its largest value $v$. On this plateau (4) requires $1-v\le u_{a-1}+u_{b+1}-2v$. Either neighboring entry is one or strictly smaller than $v$, so both must be one. This accounts for the whole string. A plateau of length at least three would violate (4) at an interior singleton. Replacing the dips by ones now gives (6) by the sum of squared differences in OrderedPressure §1.

Thus if no row of the projected chain has positive weight, **all columns are integer atoms**. In particular, in the orientation of (4) this always holds for a one-column chain since then $f_j=-u_1(j)(1-u_1(j))$. Even in the first, small-price case of Theorem 2 one can use an arbitrary integer offset in the radius for its mean at cost $O(1/k)$. Hence the contribution of every singleton to PricedRows (2), with the reference subtracted separately, is
$$
                          p_{C_i+j_i}+O(1/k),\qquad |j_i|\le R
$$
for some integer $j_i$. This removes a continuous first moment from that price. Two consecutive two-column rows $(v,0),(1,v)$ already show why (4) alone permits fractional prices. With zero rows before them and full rows afterwards they obey (4) and the ordinary comparisons for every $0<v<1$ when all these transitions are low. Excluding continuous coverage still requires information beyond this test.

### Simultaneous projection with the cuts

In [FaceMotion Corollary 2](FaceMotion.md) one can require **the same approximating law** to satisfy the zero-error inequalities of Theorem 2 and the finite cut-vector conclusion there, with the same length thresholds.

Indeed use the proof of [CutValues (8)](CutValues.md) before selecting the vector on the long intervals. It gives a compact set $Z$ from a fixed finite list at distance $O(\epsilon)$ from the original law. Each $Z$ requires simultaneous maximization of fixed objectives $D_{a_i}$ on the law polytope. These are systems of convex quadratic lower bounds. The vectors on the specified long intervals already take finitely many values on $Z$. At a nearest point in $Z$ the chosen linear requirements of (4) and their order comparisons hold up to $O(\epsilon)$. The intersection is nonempty for any recurring choices by compactness as before. Apply CutValues Lemma 2 to the combined system at that nearest point. This preserves distance $O(\epsilon)$ from the original law and gives the assertion.

### Replay

Run
~~~sh
python3 -B scripts/peak_paths/local_rows.py
~~~
The checks use rational balancing on synthetic edge data and enumerate the last-row restrictions on a finite alphabet. The estimates for all real arrays above are analytic.
