# Matching the two separation bounds with nine sites

Use [NineGrid](NineGrid.md), in particular its two lists (2), with $q/k$ in a fixed compact subinterval of $(0,\infty)$.

**Proposition.** In each case there are actual packings with zero wall retreats,
$$
                   \Gamma\ge D_0-2Gq/N-O(1/N),                    \tag{1}
$$
and total absolute mass difference $O(1/N)$ from NineGrid (4), whenever the angle condition in §1 holds. Every sufficiently long interval of consecutive admissible indices $q$ contains such a choice, with a length bound independent of $k$.

## 1. The placement and its labels

Put the masses $x^0$ at the ten indices in NineGrid (4). Use the odd reference primitive $f^0$ with differences $x^0-9A/N$. For the horizontal comparison take
$$
 z'=Z/N,\quad e'=9z'-7,\quad l'=(4-5z')/e',\quad
 t'=(T-c+3/2)/(Ne').
$$
Use sites $X_i=iz'-e'S_i$ with $S_i$ as in NineTests (8) at $t'$. The moving sites are the midpoint phases $(I+1/2)/N$ of their actual masses; $X_0=0$ lies between its two halves. In case 0 we have $Ne't'=q+3/2$ and in case 1 we have $Ne'(1/2-t')=q+3$. All three positive high lengths have order at least $k$ in steps.

The long labels $Y^0$ are $0,A$ except for half labels at $0,-Z$. They agree with the high intervals of these sites at all other samples $I/N$. In particular zero labels occur only on open low intervals or at canceled endpoints (the latter moving sites are half steps). To see this, average the ordinary window counts for the two choices $-P,0$ of the fixed mass. The four-site strings have exact horizontal steps for each choice and the three remaining lengths are positive. Moving between the two choices changes only the two indicated labels by the signed rule in CornerScale §3. The short labels are $H^0_I=Y^0_I-x^0_{I+Q}$. The exceptions to $0,A$ are
$$
 \begin{array}{c|l}
   A/2&0,-Q\\
   -A& c+iZ,\quad -c-iZ-Q,\quad i=0,1,2 .
 \end{array}                                                       \tag{2}
$$
This follows by subtracting at the predecessors of the ten masses. For instance $-Z$ loses the half mass at $-P$ and $-Q$ loses that at zero. The conjugates of the two positive half labels carry reference mass.

Write $D_i=\mathcal I(c+iZ)=\mathcal I c+iZ$ (the indexed $D_i$ here denote grid indices). Let $y=(D_0+1/2)/N$ modulo one. The angle condition, with $h$ in the stated closed interval, is
$$
 \begin{array}{c|cc}
   & y\bmod1& h\\\hline
 0 &5z'+e'h &[.40,.50]\\
 1 &9z'+e'(h-1/2)&[.40,.50].
 \end{array}                                                       \tag{3}
$$
The step in $y$ as $q$ increases by one is $\mp T/N$ respectively, tending to an irrational number. A sufficiently long fixed string of these rotations is dense enough for (3), uniformly in the starting angle.

## 2. The first correction

Take fixed large positive constants $C_1,C_2$, to be specified by inequalities, and set
$$
        W=\mathcal Q-C_1/N,\qquad \eta=C_2/N,\qquad
                    \beta=(W+9\eta)/e'.
$$
Use a positive measure $\nu$ with atoms at the midpoint phases of $D_0,D_1,D_2$ and their negatives. Give them weights $W,W,W/2$ in case 0 and $W,W,W$ in case 1, repeated on the reflected atoms. They are exactly the conjugates of the six negative short starts, at mass midpoints. In the gap notation of NineTests the occupied gaps are
$$
 \begin{array}{c|c|c|c}
 & \text{first }b &\text{last }b'&\text{coordinates }\tau
                       \text{ in successive gaps}\\\hline
 0&5&9& h,\ h,\ (h,l'-1-h),\ l'-1-h,\ l'-1-h\\
 1&9&14& h-1/2,\ h-1/2,\ h-1/2,\ l'-3/2-h,\ l'-3/2-h,\ l'-3/2-h .
 \end{array}                                                       \tag{4}
$$
The two coordinates in parentheses carry half weights. This uses $14z'+e'(l'-1)=11$ and $23z'+e'(l'-2)=18$. Thus each occupied gap has total $W$, and its cumulative distribution dominates that in the next occupied gap in the displayed coordinates. All atoms in gap $i$ are strictly inside
$$
                    -S_{i-1}<\tau<l'-S_{i-4}                     \tag{5}
$$
with uniform margins. At the two limits $t'=0,1/2$ the tightest lower endpoints in this display are respectively $0,-1/2$, and the tightest upper endpoints are $l-1,l-3/2$. These bounds and (3) give the margins, including for the reflected atoms.

Construct a primitive $\phi$ of slope $\beta$ in the circle coordinate, downward jumps $\nu$ and resets at the nine sites. Determine the values $V_i$ just after the sites up to a common constant by
$$
            V_{i+1}-V_i+\beta e's_i=W\mathbf1_{i=b-1\bmod9}+\eta .
                                                                    \tag{6}
$$
This is consistent since $\sum s_i=1$. Its supremum after a mean adjustment and its total variation are bounded, uniformly for $W$ bounded and $0\le\eta\le1$. Use the ordinary samples $I/N$ with the average of the left and right values at zero.

On low in gap $i$ the horizontal difference $R^Z_I=\phi_{I+Z}-\phi_I$ is
$$
      \eta+W\mathbf1_{i=b-1\bmod9}+J_i(\tau)-J_{i+1}(\tau),          \tag{7}
$$
where $J_i$ is the cumulative mass of $\nu$ in that gap. Indeed the image has the same $\tau$ in gap $i+1$. Thus it is at least $\eta$ at every zero long start, by (4). For lifted indices the convention is $J_{i+9}(\tau)=J_i(\tau+1)$. For the integral on low, each atom in gap $i$ contributes its weight times $-e's_{i-5}$ to the sum of the last two terms integrated over the circle. This follows by subtracting the two intervals with upper endpoints $l'-S_{i-4},l'-S_{i-5}$ in the $\tau$ variable, using (5). The integral is consequently
$$
 \begin{split}
  We'\left(l'+S_{b-1}-S_{b-5}-\sum_{i=b}^{b'}s_{i-5}\right)+O(1/N)
    &=We'\begin{cases} l'-1+2t'&\text{case 0},\\
                        l'-2t'&\text{case 1}
           \end{cases}+O(1/N)\\
    &= W\big(e(l-1)+2q/N\big)+O(1/N).
 \end{split}                                                       \tag{8}
$$
For the first case the sum is $1-t'$ and for the second it is one. The low label is preserved under reflection of starts $I\mapsto-I-Z$. Thus replacing $\phi$ by its odd part preserves both the lower bound on the samples and the integral. All six downward masses are preserved, and the resets can change the discrete derivative only at positive reference masses, including the two halves at the origin. Use this odd part below.

## 3. Exact lengths

As in [SixGrid §7](SixGrid.md), use the second correction
$$
 R^T_I=\phi_{I+Q}-\phi_I,\quad L_I=\theta'_k(A-2H^0_I)R^T_I,
       \quad \bar L=N^{-1}\sum L_I,\qquad
       p_{I+P}-p_I=(L_{\mathcal I I}-\bar L)/N^2
$$
with $p$ of mean zero. The variation of $L$ is bounded. Its short reflection gives odd $p$, $\|p\|_\infty=O(1/N)$ and
$$
             \|p_{\cdot+Q}-p\|_\infty+\|p_{\cdot+Z}-p\|_\infty
                                                      =O(1/N^2).
$$
Indeed the $P$ variation of the $Q$ difference is $O(1/N^2)$ by $\mathcal I Q=P$, and the difference has mean zero. Also
$$
                \bar L=GW\big(e(l-1)+2q/N\big)+O(1/N).             \tag{9}
$$
To see this, replace $R^T$ by $R^Z$ with bounded total absolute error, and $H^0$ by the long binary labels except on boundedly many starts. The total of $R^Z$ is zero. Thus the mean on the right comes from twice the low integral in (8) times $\theta A_*$, with $O(1/N)$ error by sampling bounded-variation functions.

Use the vector displacement of CornerScale (6) with
$$
                            f=f^0+\phi/N+p .
$$
It has zero wall normals by oddness. Every long excess is $Y^0+R^Z/N+O(1/N^2)$, so at zero long labels it is at least a sufficiently large fixed constant times $1/N^2$ by choosing $C_2$ large. The positive labels have fixed margin. The horizontal component formula in CornerScale (7) gives the required squared length $u^2+2B\mathcal Q\Gamma/N^2$ for bounded $\Gamma$ in (1), including wall edges.

For diagonals the right side of NineGrid (5) without slack is
$$
       \theta'_k\mathcal G(H^0_{\mathcal I I})+
                     (\mathcal Q\Gamma+L_{\mathcal I I})/N+O(1/N^2).
$$
This uses $H=H^0+R^T/N+O(1/N^2)$. At a positive reference mass the left side $Nd_I x_I$ is positive of order $N$. At the six conjugates of negative short starts the first term on the right is $-\mathcal Q+O(1/N)$ and the left side is at least $-W-O(1/N)$. Thus $C_1$ sufficiently large works. At all other indices the first term vanishes by (2) and the left side equals
$$
                      (\beta+L_{\mathcal I I}-\bar L)/N+O(1/N^2).
$$
The implied constants in these local tests can be taken independent of the chosen large constants for sufficiently large $N$, using the uniform variation bounds. Hence $\mathcal Q\Gamma=\beta-\bar L-C_3/N$ with sufficiently large fixed $C_3$ suffices. Other pairs have fixed margin. By (9), $1/e=GeJ$ and $D=1+J-l$ this gives (1). Both corrections change the total masses in absolute sum by $O(1/N)$ by bounded variation of $\phi$ and the differences of $p$. $\square$
