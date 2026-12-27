# Exactly two limiting return coordinates and the jump at order four

We use the primitive even ordinary levels of [EvenReturns](EvenReturns.md). There is a distinction between order four and **all larger orders** in that strip. The former has a jump with an explicit leading coefficient. At every larger order, the total loss, including any jump at the explicit spacing, is of smaller order on an initial interval of width comparable to $k^{-7}$. In particular one must look farther to account for the loss of [ThinPressure](ThinPressure.md).

## 1. Statements

Use the notation and hypotheses of EvenReturns (1) and put
$$
 d=2-s,\qquad R=(s-1)/2,\qquad \rho=1-2d,\qquad w=d^2=4d-1,
                      \qquad s=\sqrt3 .
$$
Here $r=h/2$, $e=(b+sh)^{-1}$, $D=3h^2-b^2$, $t^0=u/\ell$.

**Theorem 1.** Suppose $\delta(Y)\ge t^0$ and $F_n(t^0)-S(Y)=o(k^{-1})$. After the symmetries and extraction in EvenReturns, the limiting return coordinates $x_i=2S_i$, $0\le i<r$, satisfy
$$
    x_i=\begin{cases}
             R&2i<r-1,\\
             R\text{ or }1-R&2i=r-1,\\
             1-R&2i>r-1 .
          \end{cases}                                               \tag{1}
$$
The two choices at a middle index, when present, can be interchanged by reflection with a cyclic change of starting index. These coordinates specify the locations in the circle, without asserting uniqueness of the physical locations on a finite grid.

**Theorem 2.** At $h=4$ the seed is $(5,4)$, the same orbit as $(-2,3)$ with the exponent shifted by one. At the exact $a_4=t^0$ of [FourOrbits](FourOrbits.md) one has
$$
 \lim_{j\to\infty} k\,[F_n(t^0)-F_n(t^0+)]
       =\frac{23 c_1(2-\sqrt3)}{16}=.21091503\ldots,               \tag{2}
$$
where $c_1=(1-1/s)(\sqrt2-1+\log(1+\sqrt2))$. The limiting first-half coordinates along strict competitors within $o(k^{-1})$ of the right trace are either $(R,R)$ or $(1-R,1-R)$.

At $h>4$ there is a constant $\gamma>0$ depending on the seed such that, writing
$$
                t^1=\ell^{-1}\sqrt{u^2+2B\gamma/N^2},
$$
one has
$$
    t^1-t^0\asymp k^{-7},\qquad
                   0\le F_n(t^0)-F_n(t^1+)=o(k^{-1}).             \tag{3}
$$
At $h=4$ the same conclusion (3) holds with $F_n(t^0+)$ in place of $F_n(t^0)$. Thus the jump (2) accounts for the whole leading loss on $[t^0,t^1]$. All comparisons are for the full population. Neither (1) nor (3) excludes smaller jumps.

The [FourTransfer estimate](https://github.com/RunxuanMa/dyadic-separation/blob/8693299/papers/bulk-jumps/proofs/FourTransfer.md) gives a lower bound greater than $.189$ on the liminf in (2) and treats the deletion of a point. We use a different comparison at the original population, and make no assertion about unmatched competitors after a deletion.

## 2. A second induction of the rotation

In this section a return always means a rotation by $\rho$ on the unit circle, with cost
$$
 \begin{split}
 F(x)+H(y)-H(x),\qquad y=\{x+\rho\},\qquad
 H(x)=a x^2+B_0x,\\
 F(x)=w-4x+2{\bf1}_{x>d}+{\bf1}_{x>2d}.
 \end{split}                                                       \tag{4}
$$
A negative number of returns has the oriented sum, with the sign reversed. At a discontinuity use a consistent side throughout each finite test.

**Lemma 3.** Let $.288\le a\le.340$, $s/6\le a$, $-.680\le B_0\le0$. Suppose $.32\le x\le.68$ and no fixed finite number of returns, positive or negative, lowers the cost. Then $x\in\{R,1-R\}$, provided reflection $x\mapsto 1-x$ with the reversed returns is also available with coefficients in the same range.

**Proof.** We detail the finite tests, including the two ties in the rescaled problem. Define the contraction
$$
           S(x)=b_0+w x,\qquad b_0=(1-w)R=9-5s .
$$
The first return of $S(x)$ to $S((0,1))$ takes 13 iterates for $x<2d$ and 15 for $x>2d$. It ends at $S(y)$. The accumulated cost again has form (4) in $x,y$ with
$$
             a'=4w+w^2a,\qquad B_0'=10w+w(B_0+2a b_0).            \tag{5}
$$
In fact $13\rho=6+w\rho$, $15\rho=7+w(\rho-1)$. For the return time and the sum of the $F$ terms, cut at $0,d,2d,1$ and at any preimages in $(0,1)$ of $0,d,2d,b_0,b_0+w$ during steps 1 through 15 from $S(x)$. There are just the three open pieces with endpoints $0,d,2d,1$. On each,
$$
        \sum_{j=0}^{J-1} F(\{S(x)+j\rho\})=
                       F(x)+w(y-x)(4(x+y)+10),\qquad J=13,15
$$
with $J$ as above. This identity between affine functions follows by substitution at the two trisection points of each piece. Adding $H(S(y))-H(S(x))$ gives (5).

Here and below the substitutions and finite inequalities can be replayed by
```
python3 scripts/peak_paths/two_limits.py
```
in the repository root. It uses ordered pairs of rationals in $\mathbb Q(\sqrt3)$. Write $\epsilon=1/1000$, $X_\pm=R\pm dw$. The following table gives finite covers by **strict improvements**. The order bound means either sign is allowed up to that absolute value.

| $a$ | $B_0$ | Domain covered | Order bound | Affine tests |
| --- | --- | --- | ---: | ---: |
| $[.288,.340]$ | $[-.680,0]$ | $[.32,.68]$ outside the open $2\epsilon$ neighborhoods of $R,1-R$ | 48 | 412 |
| $[.288,.289]$ | $[.650,.789]$ | $[R-.03,R+.03]$ outside the open $2\epsilon$ neighborhood of $R$ and the open $\epsilon$ neighborhoods of $X_\pm$ | 69 | 496 |

For reproducibility, at step $j$ the cost is an oriented sum of $F$ plus
$$
               \delta_j(a(2x+\delta_j)+B_0),\qquad
                       \delta_j=\{x+j\rho\}-x .
$$
Keep both oriented sums as affine functions on each still uncovered interval. Split at breaks of the next summand and at the wrap of the new endpoint. Take the two upper parameter bounds for $\delta_j>0$, the two lower ones otherwise, since $2x+\delta_j\ge0$. Intersect with the closed half-line where this upper bound on the cost is nonnegative. Every piece is checked through both its ends with the formula from its interior. An isolated surviving equality would fail the test. This gives the counts in the table with the signs taken in order $+1,-1,+2,-2,\ldots$.

The fixed coefficients of (5) are $a_*=s/6$, $B_*=(3+s)/6$. Set $u_0=a-a_*,v_0=B_*-B_0$. The map sends these to
$$
                  (w^2 u_0,w(v_0-2b_0 u_0)).
$$
After one step, and then forever, $0<v_0<.138$, $0\le u_0\le .01v_0$, and $(a,B_0)$ is in the second rectangle. These inequalities follow by substitution using $1.73205<s<1.73206$ (after the first step $u_0<.00027$). In particular the limiting coefficients are never reached in finitely many steps.

At the two exceptional neighborhoods of the second test use the following returns.
$$
 \begin{array}{c|r|c|c}
 x_{\rm c}&j&\operatorname{sign}\delta_j&
               \operatorname{sign}(-4j+2a_*\delta_j)\\\hline
 X_-&-8&+&+\\
 X_-&97&+&-\\
 X_+&7&+&-\\
 X_+&-97&-&+
 \end{array}
$$
There is no break in the corresponding sums throughout $|x-x_{\rm c}|\le\epsilon$. At $(a_*,B_*)$ the costs vanish exactly at $x_{\rm c}$ and have slope $D_j=-4j+2a_*\delta_j$. Thus the actual costs there and nearby are
$$
       D_j(x-x_{\rm c})+\delta_j((2x+\delta_j)u_0-v_0).
$$
At $X_-$ use the first row on the left and the second on the right. At $X_+$ divide at $X_+-\epsilon v_0$. Use the third row on the right, the fourth on the left. Both costs are strictly negative at the dividing point since
$$
       -\epsilon D_j+\delta_j
            \begin{cases} .02-1&\delta_j>0,\\ -1&\delta_j<0\end{cases}
                  <0
$$
for these last two rows, and the actual slopes have the same signs as $D_j$. The four zero identities, absence of breaks and sign bounds are also included in the exact check.

By the first cover and reflection we can start within $2\epsilon$ of $R$. On applying $S^{-1}$ this places the new point within $.03$ of $R$. A finite improvement for the induced problem would be a finite improvement before inducing, including on either approached side of a break. The second cover and the four rows therefore put the new point back within $2\epsilon$ of $R$. Iterate. The original distance from $R$ is at most $2\epsilon w^m$ for every fixed $m$, proving the lemma. $\square$

There is no uniformity in the length of all these return tests on finite grids. Every contradiction for a fixed limiting coordinate uses just a finite depth.

## 3. Separating the two coordinates

Use the discrete primitive $P_m$ of EvenReturns §2. Measure cost in units $P_m/c_1$ for the **first half** of the centers. At separation at least $t^0$ in the range of EvenReturns (2), a saving of $C+o(1)$ in these units by an entire-atom placement as in that note increases score by at least
$$
                      \frac{D A_* c_1}{32k}\,(C+o(1)),
                     \qquad A_*=1/e ,                              \tag{6}
$$
by EvenReturns (5). The whole configuration is compared here, including both members of each reflected pair. An entire-atom placement means that each center carries the whole weight $A$ of its site.

The return costs for position $i$ are (4), with
$$
                     a=he,\qquad B_0=-(2+4i)e .
$$
They are in the first parameter range since $h/(b+sh)>1/(2s)$ and $he<.34$ by EvenReturns. All fixed iterates may be used. In particular the breaks upon inducing again do not create ambiguous grid equalities. In the original coordinate these are in $\mathbb Z+\mathbb Zs$ since $b_0,w,\rho,d$ belong to that ring. Multiplication by $e$ takes it into $\mathbb Z+\mathbb Zz$ by $e=hz-p$ and $se=c-qz-e$. The wall exclusion of EvenReturns §3 thus selects the actual side, unchanged by bounded diagonal adjustments. One may extract a side at every finite test. Artificial endpoints of the covering tests allow both sides.

Under the hypothesis of Theorem 1 no such return can improve an individual position by a strictly positive limiting amount. Indeed the other positions may be retained, with the new list sorted and bounded diagonal changes made as in EvenReturns §§2,5. The gain survives by (6). Reflection in the first half changes $x$ to $1-x$, $i$ to $r-1-i$ and reverses the returns, as in that note. At grid level it uses $m\mapsto-1-m$ and a suitable half period since $hZ/N-p=e+O(1/N)$. The primitive is unchanged. Lemma 3 gives the two possibilities for every position.

We record the cost of choosing between them. Write $i'=r-1-i$. A move from $i$ to $i'$ keeping $x$ unchanged uses $(i'-i)Z$ and costs
$$
          B_{i'}-B_i-4e(i'-i)x+o(1)
$$
with the constants of EvenReturns §5. Reflecting both indices gives an equal cost for the move from $i'$ to $i$ at $1-x$. The reflected source has the requisite vanishing linear error in EvenReturns (8), by reversal and the oddness of the summand under reversal. Equating gives $B_{i'}-B_i=2e(i'-i)$. Reflect the result of the original move, returning to position $i$. Hence the cost to replace $x$ by $1-x$ there is
$$
                       2e(i'-i)(1-2x)+o(1).                       \tag{7}
$$
This is negative for either wrong choice in (1). Resorting would again preserve the gain. This proves Theorem 1. $\square$

For later use, when a block of consecutive positions has common limiting coordinate $x$, all its medians may be copied from a single one at no increase up to $o(1)$ in total cost. Choose the least
$$
                 P_{m_i}/c_1-B_i+4e i x
$$
in the block and use the preceding transport formula for the other positions. The actual grid coordinates before copying need not be equal to bounded step error. After copying they agree up to bounded step error and the gaps between consecutive centers can be prescribed to be $T-d_i$ for **any fixed** integers $d_i$ within the block, by bounded diagonal changes from the $Z$ translates. We will use $d_i\ge0$. All gaps between different blocks and across the two reflection axes have positive limiting high lengths in our applications. Reflect the copies for the second half.

## 4. The four-site gap

For $h=4$ the first half has limiting coordinates $(R,1-R)$ at the closed optimum. By (7) one can place both at limiting coordinate $R$ at cost
$$
                  C=2e(1-2R)=2ed < .045 < 1/20.                  \tag{8}
$$
Use the copying rule with $d_0=0$. All advances are at most $T$, with distinct limiting sites, positive limiting low margins, and the physical centers approach minimizers away from the walls. By [ContactStrings, Theorem 2](ContactStrings.md) the resulting entire-atom packing is in the right trace. Equivalently, the two-site construction of §5 below works here too. Thus the limsup of the scaled gap is at most $D A_*c_1 C/32$ by EvenReturns (5), using the upper estimate for the optimum and the equality for this packing.

Take strict competitors realizing the right trace up to $o(k^{-1})$. In view of (8) they satisfy EvenReturns (2). By [StrictLinks (2)](StrictLinks.md) at least one successor advance is $T+O(1)$. This cannot happen on either reflection axis since the high lengths there are positive. Thus the two coordinates agree up to $O(1/N)$, with common limit $x$. We may test any finite return simultaneously at the two positions. The cost per position averaged over both has (4) with $a=4e$, $B_0=-4e$. The signs at any breaks are the same by the wall exclusion and the bounded step error. If a return has strictly negative cost, copy the changed block with $d_0=0$ and use ContactStrings again. Its limiting coordinate is now the returned one. Even in the case of a limiting endpoint the finite coordinates stay on the admissible side at distances $\gg k$ in steps from that endpoint by the same wall exclusion. In this case the two axis margins in finite steps still tend to infinity and the complementary low margins stay positive in the limit. The packing still lies in the right trace. This contradicts the choice of competitors using (6). Reflection preserves the averaged coefficient. Lemma 3 now shows $x=R$ or $1-R$.

For either choice one can improve one of the two positions for the **closed** problem by $C+o(1)$ by (7), making the limiting coordinates strictly increasing. This gives the matching liminf by (6). Since $D=23$ and $A_*e=1$, (2) follows. $\square$

## 5. Opening a pair without a leading score loss

We give the construction needed for the positive interval in (3). It is a two-site variant of [ThreeChain](ThreeChain.md) away from a reflection axis.

Start from a closed optimizer and apply Theorem 1. For $h>4$ at least two consecutive first-half coordinates agree. Copy each constant block as in §3, and take one adjacent pair in such a block with centers $m,m+Q$, $Q=T$. All other margins $d_i$ in the first half can be taken greater than $4R_0+10$, where $R_0$ is any sufficiently large **fixed** integer to be chosen. Reflect for the other half. The limiting high lengths may vanish in other places, but the margins just chosen in steps keep the changes below disjoint. Only $O_{R_0}(1)$ diagonal changes per copy have been made.

At $m,m+Q$ put cumulative fractions $U_j,V_j$ at offsets strictly less than $j$ in $P$ steps, with
$$
 \begin{split}
 U_0=1/4,\quad U_{j-1}=U_j^2/16\quad(-R_0<j\le0),\\
 U_j=0\quad(j<-R_0),\qquad V_j=2U_{j-1}\quad(j\le0),\qquad
 U_j=V_j=1\quad(j>0).
 \end{split}                                                       \tag{9}
$$
Use their differences times $A$ as masses, the reflected distributions under $I\mapsto-I-P$ at the opposite pair and whole masses elsewhere. All nonconstant fractions are fixed independently of the grid. Denote the primitive by $f^0$, and the short and long labels by $H^0,Y^0$ as in [CornerScale §3](CornerScale.md). For $-R_0\le j\le0$ the short labels divided by $A$ at $m+iQ+jP$, $i=-1,0,1$, are
$$
     D_{j,i}:\qquad U_j,\quad V_j-U_j,\quad 1-V_j ,                \tag{10}
$$
and the long labels there divided by $A$ are $U_{j+1},V_{j+1}-U_j,1-V_j$. This follows by summing $x^0_{I+Q}-x^0_I$ from just before each transition as in ThreeChain §2. At the other pair use short and long reflection. All other short labels are binary and all long labels nonnegative by (9) and the margins. In particular the short rows in (10) and their reflections are disjoint for large grids. Their two outer locations are on the transitions of the preceding and following intervals, whose other ends were kept more than $4R_0+10$ steps away. Distinct intervals are separated by the limiting low margins.

We have
$$
 \sum_{i=-1}^1 D_{j,i}(1-D_{j,i})
          =-2(U_j^2+V_j^2-U_jV_j-V_j)<0
$$
since $0<U_j\le1/4$ and $0\le V_j\le U_j^2/8$. For each row choose $b_{j,i}$ by the positive and negative scaling in ThreeChain §3, so their sum is zero, with strict excess over each nonzero $D_{j,i}(1-D_{j,i})$, and with zeros preserved. On the conjugate row take
$$
      \nabla_P\psi_{\mathcal I m+jQ+iP}=\theta'_k A^2 b_{j,i}
                   \qquad(-1\le i\le1)
$$
with $\psi$ zero before and after this row, and extend by oddness. The rows, including the reflected ones, do not interfere. For a fixed $j$ the two nonzero positions can only be at $i=0,1$. On conjugating back, different $j$ rows are on different parallel triples of $Q$-steps, and between the original pair and its reflection the long margins and the separation of the cuts just verified keep even the endpoints apart. Equivalently, a common endpoint would identify short starts up to one further $Q$-step. Alternatively one may shift $m$ and its pair together by a bounded number of $P$ steps before (9), shifting their reflection oppositely, to avoid all these finitely many coincidences. Indeed each forbidden equation has the form $2m=iQ+jP$ with bounded $i,j$, and the neighboring margins can be prescribed after the shift. This also preserves all costs to $o(1)$.

At $i=0$ the value of $\psi$ is positive and the outgoing conjugate long label is positive since $V_{j+1}-U_j>0$. At $i=1$ the value is negative only when $V_j>0$, in which case the incoming conjugate long label is positive since $V_j-U_{j-1}>0$. This proves ThreeChain (6), also on reflection. The negative short entry at $i=0$ occurs on every row $-R_0\le j\le0$. Thus we can place the measure $\nu$ of ThreeChain §4 on the starts $\mathcal I m+jQ$ and their mass reflections. The one-sided string alone is an arbitrarily fine net for sufficiently large fixed $R_0$ by irrationality, uniformly in its translate. As there, choose $\lambda_0$ first, then $R_0$, then the positive multiplier $t$ of $w_0-\lambda_0 f^0$, where $w_0$ is the mean-zero primitive of $1/N-\nu$. The uniform bound on $f^0$ before choosing $R_0$ follows from the bounded total mass and the single layer.

All hypotheses used for the corrections of ThreeChain §§4–5 now hold. Explicitly, $\phi=\psi+t(w_0-\lambda_0 f^0)$ has positive long difference on starts with both long labels zero, the nonbinary diagonal entries have a strictly favorable first-order correction, and $L_I=\theta_k'(A-2H_I^0)\nabla_Q\phi_I$ has mean bounded in absolute value by $t/4$ by finite support and then the bound on $\lambda_0$. Add $\phi/N+p'$ to $f^0$, with $\nabla_P p'_I=(L_{\mathcal I I}-\bar L)/N^2$. The short and long differences of $p'$ are $O(N^{-2})$ by bounded $P$ variation of $L$. At binary labels away from masses the diagonal left side in CornerScale (7) is
$$
     [t(1+\lambda_0 h A)+L_{\mathcal I I}-\bar L]/N+O(N^{-2}),
$$
sufficient for the right side $(t/2+L_{\mathcal I I})/N+O(N^{-2})$. Positive reference masses have strict margin. The horizontal check uses the positive long difference at zero sums and the fixed nonzero fractions elsewhere. This gives strict feasibility for $\gamma=t/4$ in (3).

The total absolute change of masses in the correction is $O(1/N)$, hence the extra primitive cost is $O(k/N)=o(1)$. The split (9) itself uses only bounded diagonal shifts near physical minimizers and costs $o(1)$ too. By EvenReturns (5) the claimed score follows. The positive spacing constant may be chosen the same along all extracted subsequences since the choices depend only on the fixed seed, with finitely many choices of block and uniform bounds on $f^0$. For $h=4$ start with the two copies used in the upper bound in §4, for which both axis margins have positive limits. Equation (2) absorbs their initial copying cost. This proves (3) and its right-trace version at order four. $\square$

[An independent integer regression](../../scripts/peak_paths/two_site.py) reconstructs the finite short and long windows directly from (9), checks the covering of the nonbinary entries by (10) and its reflection, and checks the signs of the corrective primitive at both affected long edges. The 72 grid and tail combinations cover 7,128 cut tests and 2,592 row entries. The large-grid assertion uses the proof above, without a numerical cutoff.

Thus the order-$1/k$ loss of ThinPressure, where applicable, persists on deleting an entire initial interval. It remains to distinguish jumps from continuous descent in the rest of that window.
