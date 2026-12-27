# A matching five-layer construction

Use [FiveGrid §1](FiveGrid.md). We construct actual configurations at the upper bound there to within a bounded number of grid positions. The middle of each of the two moving pairs has **three** active short starts. The term at the second atom of a split cannot in general be replaced by a point charge when checking the horizontal lengths.

**Proposition.** Let $q/k$ be in any fixed compact subinterval of $(0,\infty)$ and $c=(1,Z-q)$. Impose the layer and offset condition (1) below. There is a packing with zero wall retreats and
$$
              5\Gamma\ge D_0-2Gp^2 q/N-O(1/N).
$$
Its masses differ in total absolute value by $O(1/N)$ from (5) of FiveGrid with $(l,h)=(p,r)$. In a sufficiently large fixed number of consecutive $q$'s one can always meet the condition.

## 1. Sites and split masses

Use midpoint phases $(a',(b+1/2)/N)$ for a mass at $I=(a',b)$. For nominal sites take $X_0=0$, $X_1$ the midpoint phase of $c-P$, $X_2$ that of $c+Q$, and $X_3=-X_2$, $X_4=-X_1$. Use the horizontal step in the successor rule, so
$$
 e'=5Z/N,\quad L'=1-e',\quad t'=(q+1/2)/N,\quad
 (s_0,\ldots,s_4)=(t',0,d,0,t'),\qquad d=e'-2t'.
$$
In this note the $s_i$ describe these lengths and $t'$ is only an offset. Write $D_j=\mathcal I(c+jP)$, $-1\le j\le1$. Require
$$
   D_0\text{ on layer }4,\qquad
   R=\text{midpoint offset of }D_{-1}\text{ after }X_3
                                  \ \in[.40,.43].                \tag{1}
$$
Here the subscript in $D_j$ denotes an index, distinct from the constant $D_0$ in the proposition. The layer fixes $q$ modulo five. The change in offset on incrementing $q$ by five tends to $-e\bmod1$ since the change of $X_3$ is $O(1/N)$. Irrational rotation, or a fixed finite dense set of those multiples, proves the bounded gaps.

Use $\epsilon=C_6/N$ with $C_6$ a large fixed constant. Put reference mass $A/2$ at $-P,0$ on layer zero. On the moving layers put
$$
 \begin{array}{c|ccc}
  &\text{indices in order}&\text{mass fractions in order}\\\hline
 1& c-2P,c-P,c &(p,1-p-r,r)\\
 2& c+Q-P,c+Q,c+Q+P &(p+\epsilon,1-p-r,r-\epsilon).
 \end{array}
$$
Reflect by $I\mapsto-I-P$ on the other two layers, giving $x^0$. Use the odd primitive $f^0$ by the signed interval rule in CornerScale §3, with the finite $A$ throughout. For example average that rule over choices of one placement per layer with these marginals. The interval differences are linear in the masses since the cuts between adjacent arcs retain their order away from the linked ends, or directly by the primitive and the total sum condition.

The long excesses $Y^0$ are nonnegative. Indeed couple the placements on the two moving layers using equal offsets under translation by $Z_0$ except for a fraction $\epsilon$ with the last placement on layer 1 and the first on layer 2. Thus the second placement is never late, and the gaps to the other chains have margin $\gg k$ in steps. Each such placement has binary long labels. In particular if $Y^0=0$ the start is in a nominal low interval, since both the central placement and either origin choice have positive weight. At an argument with $I=0$ or $I+Z_0=0$ the long excess is positive. Any positive long excess is at least a constant times $\epsilon$.

The two short starts $0,-Q$ at the fixed split have $H^0=A/2$ and their conjugates carry positive mass. Apart from these and the following three triples with their reflections, the short excesses are binary. At
$$
        c+jP-Q,\quad c+jP,\quad c+jP+Q,\qquad j=-1,0,1,
$$
the fractions of $A$ in $H^0$ are $(u_j,v_j-u_j,1-v_j)$ with
$$
       (u_{-1},u_0,u_1)=(p,1-r,1),\qquad
       (v_{-1},v_0,v_1)=(0,p+\epsilon,1-r+\epsilon).
$$
For the internal long excess at $c+jP$ one uses $v_{j+1}-u_j$, giving $A\epsilon$ for $j=-1,0$. These formulas follow either by the same coupling or by taking the cumulative masses strictly before the three starts.

## 2. A primitive with signed triples

Take
$$
 W=\mathcal Q p^2-C_1/N,\qquad
 \eta=C_2/N,\qquad \beta=(W+5\eta)/e',\qquad
 (w_{-1},w_0,w_1)=(W,W,W/2).
$$
Here $C_2$ is sufficiently large, then $C_6$ sufficiently large, then $C_1$ sufficiently large, all fixed. On $D_j-P,D_j,D_j+P$ put signed increments
$$
                     a_j,\quad -w_j-a_j-b_j,\quad b_j .            \tag{2}
$$
For each of the two outer entries at $I$ use $\theta'_k\mathcal G(H^0_{\mathcal I I})+\epsilon$ if the penalty is positive and zero otherwise. Thus $a_1=b_{-1}=0$ and the other outer entries are positive. Reflect these triples by $I\mapsto-I-P$. Their midpoint phases and their reflections stay a fixed distance from the sites and the distinct triples from one another. Indeed $D_{-1},D_0,D_1$ have layers $3,4,0$ and offsets $R,R-1/N,R+t'-2/N$, and $R$ is in (1). Every nonzero entry in (2) exceeds its required penalty by at least $\epsilon$. For the middle entries, the sum of required penalties is $-2\theta'_k A^2 F(u_j,v_j)$, where $F$ is from FiveTests. At $\epsilon=0$ the three factors are $p^2,p^2,p^2/2$. The changes of these terms are $O(\epsilon+1/N)$, so the assertion follows from the choice of $C_1$.

Define a piecewise affine primitive $\phi$ of slope $\beta$ on each layer. Put the jumps (2) at the midpoints of their mass indices. Allow a reset at each $X_i$, with value $V_i$ immediately to the right determined up to a common constant by
$$
                  V_{i+1}-V_i+\beta s_i=W\mathbf1_{i=2}+\eta .      \tag{3}
$$
The sum is consistent. Each layer has total signed increments $-W$ before the reset, so the reset is $W-\beta$ at each site. Take the global mean zero. The primitive is odd since its derivative including all jumps is even under simultaneous negation and (3) gives $V_i+V_{-i}$ constant. Sample at ordinary phases, taking the average of the two limits at the origin. Consequently the fixed reset is split over two positive masses, and the other resets always occur at positive masses. Both the supremum and the total variation are uniformly bounded with constants independent of the choices of large fixed numbers once $N$ is sufficiently large.

### The long comparison

Let $R^Z_I=\phi_{I+Z_0}-\phi_I$. First ignore changes over boundedly many steps at the individual impulses. On a low interval with offset $x$ after $X_i$ we compare to offset $x+s_i$ after $X_{i+1}$. With collapsed negative increments of magnitudes $w_j$ and the one-step misalignments ignored, the excess of $R^Z$ over $\eta$ is
$$
\begin{array}{c|l}
 0 & (W/2)\mathbf1_{R+t'<x<1-R-t'}\\
 1 & 0\\
 2 & W\big(\mathbf1_{x<R-d}+\mathbf1_{x>1-R}\big)\\
 3 & 0\\
 4 & (W/2)\mathbf1_{R<x<1-R-2t'} .
\end{array}
$$
In this display the low length on layer 2 is $1-d$. For instance the cuts on layers 3 and 4 are at $R$ and on layers 2 and 1 at $1-R$, while layer 0 has two half weights at $R+t'$ and $1-R-t'$. This proves the table off uniformly bounded cut sets. The total integral over low, with the five lengths summed, is
$$
                 W(2(R-d)+1-2R-2t')+O(1/N)
                                =W(L'-d)+O(1/N).                   \tag{4}
$$

Here is the exact horizontal check at the removed impulse cuts. Extend $D_j$ to $j=-2,2$ by the same translation, with $w_j=a_j=b_j=0$ at these extra indices. Write $h_j(m)$ for the cumulative sum of the three entries in (2) at offsets strictly below $m$. Thus
$$
 h_j(m)=0\ (m\le-1),\qquad h_j(0)=a_j,\quad
 h_j(1)=-w_j-b_j,\qquad h_j(m)=-w_j\ (m\ge2).
$$
At $D_j+mP$ for $-2\le j\le1$ with $m$ bounded, the local change from the value just before the cluster of cuts in the table is
$$
                         h_{j+1}(m+1)-h_j(m)
$$
because $D_{j+1}=D_j+Q$. The earlier value above $\eta$ is $W$ for $j=-2$, zero for $j=-1,0,1$. For $m\le-1$ the change is nonnegative. For $m\ge1$ it is at least $w_j-w_{j+1}$, which suffices. At $m=0$ it is $-w_{j+1}-b_{j+1}-a_j$. This still suffices at $j=-2,1$ since $b_{-1}=a_1=0$. The only possible deficits are therefore at $D_{-1},D_0$ and the reflected long starts. Their conjugates have $Y^0=A\epsilon$. Reflection preserves the comparison since the map of starts is $I\mapsto-I-Z_0$ and commutes with $\mathcal I$. At the nominal sites and their inverse translates there is no separate deficit at a zero long start. Away from the triples the affine comparison (3) is exact in low, the nonfixed resets are at midpoint coordinates, and a start sampling the fixed reset at an endpoint has positive $Y^0$.

## 3. The remaining correction

With $R^T_I=\phi_{I+Q}-\phi_I$ use
$$
 L_I=\theta'_k(A-2H_I^0)R^T_I,\quad
 m_{a'}=\frac1N\sum_{I\text{ on }a'} L_{\mathcal I I},\qquad
 \bar L=\frac1{5N}\sum L_I .
$$
As in [SixGrid §7](SixGrid.md), the variation of $L$ on each layer is bounded, and $m_{a'}=\bar L+O(1/N)$ since conjugation samples every fifth entry in each layer. Also
$$
                         5\bar L=GW(L'-d)+O(1/N).                 \tag{5}
$$
Indeed $R^T$ sums to zero. Replacing $R^T$ by $R^Z$ and the short labels by the nominal long labels costs only a bounded total error by variation and the bounded number of changed entries. Use (4). In $L_I$ itself use the **actual** signed triples, with no collapsing.

Take the mean-zero primitive $p'$ on each layer with
$$
 p'_{I+P}-p'_I=(L_{\mathcal I I}-m_{a'})/N^2 .
$$
It is odd by $L_{-I-Q}=L_I$ and the resulting equality of opposite layer means. Its supremum is $O(1/N)$ and its differences in $Q,Z_0$ are $O(1/N^2)$. Indeed differentiate the $Q$ difference along $P$ and use $\mathcal I Q=P$ and the bounded variations and layer mean errors. The derivative has absolute sum $O(1/N^2)$, and the difference has mean zero on each layer.

Use $f=f^0+\phi/N+p'$ in the displacement of CornerScale (6), so wall normals vanish. The long excesses are $Y^0+R^Z/N+O(1/N^2)$. All positive $Y^0$ dominate the corrections when $C_6$ is sufficiently large, including both entries of a comparison when the other is one of the possible deficits above. On the remaining zero starts $R^Z\ge\eta$. Thus the sum of paired long excesses always reaches the required large constant times $N^{-2}$ by taking $C_2$ sufficiently large. This proves the horizontal length bound for bounded $\Gamma$, including edges at the walls. Here $C_6$ can dominate the bounded $R^Z$ independently of $C_1$ for large $N$.

For the diagonals use $H=H^0+R^T/N+O(1/N^2)$. The required right side of the diagonal inequality in FiveGrid (6) before adding the slack is
$$
        \theta'_k\mathcal G(H^0_{\mathcal I I})+
                      (\mathcal Q\Gamma+L_{\mathcal I I})/N+O(1/N^2).
$$
At a positive reference mass the left side grows like $N$. At nonzero signed increments (2) the strict margin absorbs all the $O(1/N)$ errors by choice of the constants. At all remaining indices the first penalty vanishes, including the zero outer entries in (2), and the left side is
$$
                   (\beta+L_{\mathcal I I}-m_{a'})/N+O(1/N^2).
$$
Hence we may take $\mathcal Q\Gamma=\beta-\bar L-O(1/N)$ with sufficiently large fixed subtraction. As usual all other pairs have a fixed margin. By (5) and $GJ=A_*$ we obtain
$$
 5\mathcal Q\Gamma=(5/e'-G(L'-d))W+O(1/N)
                  =\mathcal Q Gp^2(e-a-2q/N)+O(1/N).
$$
The total absolute mass adjustment is $O(1/N)$. This proves the proposition. $\square$
