# The five-layer separation bound for arbitrary competitors

This note gives the upper bound at parameter 50. [FiveBuild](FiveBuild.md) gives the matching construction and [FiveSites](FiveSites.md) deduces the genuine jump count. The fixed site on layer zero is essential here. The estimates below control even a split at that site whose first few conjugate coefficients tend to zero.

## 1. Statement and reductions

Use $s=\sqrt3$ and
$$
 M+sk=5(1+s)(2+s)^j,\quad n=(M+1)(k+1)/2,\quad
 N=2Mk/5,\quad j\to\infty .
$$
The common divisor is 5, both bounds are odd and $D=3k^2-M^2=50$. Use [CycleGrids §2](CycleGrids.md), including the physical torus, the reflection $\mathcal I$ and the index group with diagonal and horizontal steps
$$
       P=(0,1),\quad Q=(1,T),\quad Z_0=P+Q=(1,Z),\quad Z=T+1 .
$$
Here $T$ is an integer, $T/N=U+O(N^{-2})$, $U=e/5$, $e=(s-1)/2$. Call $(1,U)$ the limiting translation $T_\infty$. The phase of $I=(a',b)$ is $(a',b/N)$. We have $\mathcal I P=Q$, $\mathcal I Q=P$.

This is the additional level $g=5,d=2,h=1$ in [CycleCounts](CycleCounts.md), with one fixed site. Use [CornerScale (6)–(10)](CornerScale.md) with $p_{\rm there}=0$, finite atom mass $A$, enlarged side $\ell$, small parameter $B$, reference enlarged separation $u$ and
$$
 A_*=5/e,\quad \theta=10/(4s),\quad G=2\theta A_*,\quad
 \mathcal Q=2\theta A_*^2,\qquad
 \Gamma(\sigma)=\frac{N^2}{2B\mathcal Q}\big((\ell\sigma)^2-u^2\big).
$$
In particular $\Delta=\mathcal Q\Gamma/N$ in that note. From [FiveTests](FiveTests.md) use the lengths $J=1/(2\theta)$, $L=1-e$, $a=L-J$, the two numbers $p,r$ and $D(t)$, with $t$ denoting an offset. Write
$$
    D_0=G p^2(e-a),\quad c_{50}=50s/128,\quad
    S_{\max}=c_{50} A_*(4P_*-\Phi(0,0)),\qquad P_*=-\min\Phi.
$$
By [CornerExclusions Theorem 1](CornerExclusions.md) this is strictly above the low competitor $c_{50}5 P_*r_-$. Take a fixed $s_0<S_{\max}$ sufficiently close to $S_{\max}$.

**Proposition.** For every fixed $C_0$, consider all competitors with
$$
        S-S(X)\ge s_0,\qquad 5\Gamma(\sigma)\ge D_0-C_0/k,          \tag{1}
$$
where $X$ is the full reference grid, $\sigma$ is actual unit-square separation and the score is in the unit square. After a square symmetry the mass centers, up to bounded index shifts, are
$$
       0,\quad c,\quad c+Q,\quad -c-Q,\quad -c,\qquad
                c=(1,Z-q),\quad q\in\mathbb Z,\quad q\asymp k.      \tag{2}
$$
Choose $c-P$ as a median of the positive mass on layer 1. We have
$$
                 \boxed{\ 5\Gamma\le D_0-2Gp^2 q/N+O(1/N).\ }       \tag{3}
$$
Here and below the first moments in index steps about (2) are bounded. If also
$$
                 \gamma=5\Gamma-D_0+2Gp^2 q/N\ge-C_1/N             \tag{4}
$$
for any fixed $C_1$, there is a uniform description of the bounded offsets. The layer of $\mathcal I c$ is 4 or 1. Up to the errors in §5 the mass distribution is
$$
 \begin{array}{c|l}
 \text{layer}&\text{masses}\\\hline
 0 & A/2\ \text{at each of }-P,0\\
 1 & A(l,1-l-h,h)\ \text{at }c-2P,c-P,c\\
 2 & \text{the layer 1 list translated by }Z_0\\
 3,4 & \text{the reflected lists under } I\mapsto-I-P ,
 \end{array}                                                       \tag{5}
$$
with $(l,h)=(p,r)$ on conjugate layer 4 and $(r,p)$ on conjugate layer 1. Here $h$ in the list is a fraction, distinct from the order one above. In particular there is just **one** limiting list for each permitted $q$ on a given grid.

All estimates can be proved on subsequences, passing to further subsequences whenever necessary. This gives uniform statements by contradiction. The actual bounded-parameter compactness of CycleGrids and the strict gap in limiting mass at the level imply that the competitor has limiting mass $A_*$ on each circle. Indeed a smaller limit is at most $r_-$ and the upper score in CycleGrids §4 is then below $s_0$. A larger mass is excluded by the interval profile. Hence $\Delta=o(1)$. CornerScale gives one site per circle and a fixed site on layer zero. The latter is at a corner even at the level of median positions up to bounded steps. The positive masses are symmetric by $I\mapsto-I-P$, and the bounded first moment about a median implies that twice the median index plus one is bounded modulo $N$ on this layer. We can translate all indices by $(0,N/2)$ to put the fixed site at zero. In physical coordinates this adds half a period in both axes since $M/5,k/5$ are odd. After folding this is a square symmetry. By the score formula in CornerScale, and since the minimizers of $\Phi$ avoid walls, each of the other four medians stays a fixed positive physical distance off both sets of walls. This uses the upper bound with exactly the one fixed corner contribution, not the sum allowing all five sites to be off walls.

## 2. Reference, cuts and exterior estimates

We specify the modifications to the arbitrary-competitor argument of [SixGrid §§2–5](SixGrid.md). We use the following formulas with the primitive $f$ of CornerScale, $x$ the mass and $H,Y$ the short and long excess:
$$
 \begin{split}
 x_I&=f_{I+P}-f_I+A/N,\quad
 H_I=f_{I+Q}-f_I+AT/N,\quad Y_I=H_I+x_{I+Q},\\
 N d_I x_I&=\mathcal Q\Gamma/N+\theta'_k\mathcal G(H_{\mathcal I I})+\lambda_I,\qquad
       \mathcal G(z)=z(A-z),\qquad\lambda_I\ge0,\\
 Y_I+Y_{\mathcal I I}&\ge-O(N^{-1})(Y_I^2+Y_{\mathcal I I}^2)
                       \quad\text{at ordinary starts}.
 \end{split}                                                       \tag{6}
$$
Here $d_I=1+O(1/N)$ and $\theta'_k=\theta+O(1/N)$. As in SixGrid (6), $\Gamma$, $\sum|\mathcal G(H)|$ and the first absolute moment are bounded, the total negative mass is $O(1/N)$, $H\le A+O(1/N)$ and $H^-$ is bounded by $O(1/N)$ plus a constant times the absolute masses in a fixed number of steps from $I,I+Q$. The total mass on each layer is exactly $A$.

In layer order number the medians $0,\ldots,4$ with the center on layer zero adjusted to the origin. Use as references on layers 3 and 4 the negatives of those on layers 2 and 1. The one-step difference from mass reflection is harmless. Take lifts of successive center differences as in CornerScale §3, with sum zero. Each of the five integers $T$ minus such a difference is bounded below. In fact the signed reference $H^0$ of CornerScale has $\sum|H-H^0|=O(1)$ by the same primitive comparison as in SixGrid §2. For clarity, the anchoring off the site neighborhoods in CornerScale §4.1 and the first moments on each layer give bounded absolute sum for the primitive difference. Moving a reference by bounded steps adds just the signed corresponding string to the primitive, with a possible common constant fixed by global mean zero. A negative interval of unbounded length would therefore contradict the penalty bound. There is only one interval per layer.

An integer staying bounded is called a link, after extraction so the others tend to infinity. The two links touching zero are impossible by wall avoidance, as is the link from 2 to 3 since it would give $2C_2+Q=O(1)P$ for that center. Each of those three integers is in fact $\gg k$, by the same physical argument. Links from 1 to 2 and 3 to 4 occur together. Adjust the references by bounded steps to make these links exact if present. Use (2) in this case, with the indicated median. Set $x^*$ equal to $A$ at each of the five reference centers and zero elsewhere, with signed primitive $f^*$ and binary reference $h_I=H_I^0$. The adjusted references are symmetric under plain negation. This is only a reference for testing. Actual masses and constructed packings have the required shifted reflection.

With $\operatorname{dist}(I)$ the index distance to the center on its layer, put
$$
 b(I)=f_I-f^*_I,\quad E_I=H_I-h_I=b(I+Q)-b(I),\quad
 \rho(R)=N^{-1}+\sum_{\operatorname{dist}(I)\ge R}|x_I| .
$$
Then
$$
 \sum_I(|b(I)|+|E_I|)=O(1),\quad \rho(R)=O(1/R),\qquad
 \sup_{\operatorname{dist}\ge R+1}|b|
      +\operatorname{Var}_{\operatorname{dist}\ge R+1}b=O(\rho(R)). \tag{7}
$$
For the last bound sum from arc midpoints with $O(1/N)$ anchor error. The cuts are the centers and their translates by $-Q$, with coincidences merged. Allowing bounded shifts in the definition of a cut radius will cause no change in estimates.

For linked pairs take $t=(q-1)/N$. Then the site lengths in units of the circle are
$$
            t,\quad 0,\quad e_k-2t,\quad 0,\quad t,
                          \qquad e_k=5T/N=e+O(N^{-2}).              \tag{8}
$$
The physical coordinates of $c$ are $(2-q,-q)$ modulo $(2M,2k)$. In particular $t,e_k-2t\gg k^{-1}$. For general references without links use the actual five nonnegative lengths $s_i$ summing to $e_k$. Formula (2) of FiveTests still works for these lengths with $W_i(x)=\min(J,x_+)$. It gives a test even before (8) is known.

Use the weights of FiveTests multiplied by $G$, hence with $C$ of mean $1+O(N^{-2})$. In this note $w,C$ include that multiplier. In (8) we can use tests from the limiting formulas at this very $t$, with arbitrarily prescribed buffers of $O((p_0+1)/N)$ in the intervals where $w=0$ at and around high, for any radius $1\le p_0=o(N)$. In detail, put $\epsilon$ a sufficiently large constant times $(p_0+1)/N$. Before multiplication mix $W$ with the common ramp $\min(J',x_+)$ for a fixed $J<J'<L$ to height $J/(1-\epsilon)$, using $O(\epsilon)$ of the latter. Multiply by $1-\epsilon$ and replace the argument by $(x-\epsilon L/3)/(1-\epsilon)$. The height is $J$, slopes are bounded by one, and (1) of FiveTests holds since each new length is at least $1-\epsilon$ times the old one by (8). The extra end buffers have size at least a constant times $\epsilon$. The test $C$ changes in uniform norm by $O(\epsilon)$, including site displacement. This also works without links on using the actual site lengths throughout.

Sample $C$ on the grid and use cell averages of $w$ in the cell ending at $I$. The exact test identity is $N\sum C_I x_I=\sum w_I E_I$, by summation by parts as in SixGrid §3. Consequently
$$
 5\mathcal Q\Gamma+\theta\sum C_{\mathcal I I}\mathcal G(H_I)
           +\sum C_I\lambda_I/d_I
                   \le \sum w_I E_I+O(1/N).                       \tag{9}
$$
We will use SixGrid (9)–(12) on the exterior of cut intervals $\Omega$ of radius at least $R+5$, with $w=0$ there. In particular
$$
 \begin{split}
 \theta\sum_{I\notin\Omega}C_{\mathcal I I}\mathcal G(H_I)-\sum w_I E_I
   &\ge\theta A_*\sum_\Omega E_I+\sum a'_I E_I-O(\rho(R)),\\
 a'_I&=(G\mathbf1_{h_I=0}-w_I)\mathbf1_{I\notin\Omega},\\
 \sum a'_I E_I&\ge-O(\rho(R)+(\log N)/N).
 \end{split}                                                       \tag{10}
$$
On an annulus $V$ separated by $R+J_0+5$ steps from the cuts, $J_0$ the fixed constant in the $H^-$ estimate,
$$
   \theta\sum_{I\in V} C_{\mathcal I I}\mathcal G(H_I)
      \ge\theta A_*\sum_{I\in V}|E_I|-O(\rho(R)+|V|/N).             \tag{11}
$$
Here are the checks allowing that proof to be applied. There are five residue classes for the rotation sums with step $5T/N=e+O(N^{-2})$, again a quadratic irrational in the limit. Continuous piecewise linear tests have bounded slopes and a bounded number of pieces. The mean of $a'$ is bounded below by $G(5-e-5J)/5-o(1)>0$. The omitted ordinary starts lie on the same bounded set of rows and columns as in SixGrid (12), and the comparison there with $I+(M-j'+d' k)P$, $d'=0,1$, is on the same layer for both indices since $5\mid M,k$. Thus the proof, including its control of wall errors, applies. It also permits subtraction of a small fixed tent in a positive plateau of $a'$ in the last inequality of (10).

## 3. The two moving pairs and the fixed site

Around a singleton center $C_i$ take the cuts $C_i-Q,C_i$. Around a chain $c,c+Q$ take the three cuts $c-Q,c,c+Q$. At offset $j$ use the cumulative positive masses strictly before that offset in each cluster, normalized by the full positive mass on the layer. Use lifts within half a turn of the center, with an endpoint convention respecting reflection when the center is zero. In the singleton case, calling this level $z_j$, the two short excesses at offset $j$ are $A(z_j,1-z_j)$ up to the error below. For the chain let the levels be $u_j,v_j$. The three short excesses are
$$
                        A(u_j,v_j-u_j,1-v_j).                     \tag{12}
$$
The internal long excess uses $v_{j+1}$ in place of $v_j$. These formulas follow by the telescope in (7), exactly as in SixGrid (13). The error per entry for radii $R$ is $O(\rho(R'))$ when the outer arguments are at distance at least $R'+1$ from all centers. Such $R'\to\infty$ is available for $R$ growing sufficiently slowly. The sum of $E$ over these cut intervals telescopes to the outer arguments and is $O(R\rho(R'))$.

If there are no links take a slowly growing common radius $R$ with $R/R'\to0$. The singleton penalties are nonnegative to total error $o(1)$. Apply (9)–(10) with a buffered test on the cut intervals, using $R-6$ in the exterior estimate. This gives $5\Gamma\le o(1)$, contradicting (1). Thus (2), (8) apply with $q\gg k$, initially $q=O(N)$.

Fix $\alpha_0>0$ small enough that all distinct cuts in any layer are at least $100\alpha_0 k$ apart. For bounded offsets or offsets $o(k)$ the conjugate of the moving pair is at least $100\alpha_0 k$ steps away from any center, or any bounded $Q$ translate of a center that we use. In fact its physical position changes only the vertical sign of $c$, whereas the moving centers agree with $c$ or its simultaneous negative up to bounded steps. Both coordinates avoid the walls. The fixed center is at a corner. Decrease $\alpha_0$ if needed for this assertion. Put $\rho_*=\rho(\alpha_0 k)=O(1/k)$. The error per entry in (12) is now $O(\rho_*)$. At a break for $y_j=y+jT_\infty$ in FiveTests, with $y=\operatorname{phase}(\mathcal I c)$, the conjugate long excess at the internal cut is $O(\rho_*)$. Indeed the low label is unambiguous by this distance bound, and the replacement of $T/N$ by $U$ costs $O((|j|+1)/N^2)$ in phase. The start at the moving pair is ordinary. Thus (6) gives the break inequality of FiveTests with error $O(\rho_*)$. The chosen median gives $u_{-1}\le1/2\le u_0$.

The mirror chain is obtained by $I\mapsto-I-Q$ on short starts. The weights at the three conjugate arguments of (12) agree up to $O(1/N)$ since $\mathcal I Q=P$. Including the mirror costs the coefficient $C(y_j)+C(-y_j)$ with $O(1/N)$ error for fixed radii. The sum of $\mathcal G$ on (12) is $-2A^2 F(u_j,v_j)$ with $F$ in FiveTests. At the singleton on layer zero the penalty term in (9), divided by $\mathcal Q$, is
$$
              \sum_{|j|\le R} C(jT_\infty) z_j(1-z_j)
                              +O(R\rho_*+R^2/N)                    \tag{13}
$$
for fixed $R$, using $\mathcal I0=0$. More precisely the weight errors are $O(1/N+R/N^2)$ per entry before buffering. The buffering cost in all the core terms together is $O((p_0+1)/N)$ by the absolute penalty sum. Formula (13) is nonnegative to this accuracy. It also controls the total absolute mass outside a fixed number of steps on layer zero. Indeed the positive levels satisfy $z_0=1/2$ exactly and are nondecreasing. For some fixed $j_0$ the sum of $C(jT_\infty)$ over $1\le j\le j_0$ is bounded below uniformly for all tests by the rotation estimate and the mean and slope bounds. Thus (13) dominates a constant times the positive mass at offsets at least $j_0$ on the right. Reflection controls the other side and the negative masses cost $O(1/N)$.

## 4. Annuli and the first bound

Let $\rho_0=\rho(j_0+12)$. For a fixed radius $R$ write $\mathcal C_R$ for the union of all the cut intervals of radius $R$. Use $R=R_0$ or $R=p_0$ with $R_0$ sufficiently large compared with $2j_0+2J_0+100$ and $p_0>10R_0$ a large fixed number. In (9)–(10) take $\Omega=\mathcal C_{p_0}$ and in (11) take the annulus down to $\mathcal C_R$, with parameter $R/2$. Apply (3) of FiveTests to the core and use (13) as above. This yields
$$
 \begin{split}
 5\Gamma-Gp^2D(t)+c\Big(\mathfrak d+\rho_0+
                  \sum_{\mathcal C_{p_0}\setminus\mathcal C_R}|E_I|\Big)
 \le C\big(\rho(R/2)+p_0\rho_*+(\log N)/N\big).                  \tag{14}
 \end{split}
$$
In fact $\mathcal T$ in FiveTests bounds the positive tails on the moving layers and (13) does the same on the fixed one. The term $\sum_\Omega E_I$ telescopes as above. The constants are independent of the two large fixed radii for $k$ sufficiently large depending on them. The same comparison before optimizing the test bounds each tested cost from below by $5\Gamma$ up to these errors. In particular (1) and (14), first taking arbitrarily large fixed radii, give $t=o(1)$. Thus $5\Gamma-Gp^2D(t)=\gamma+O(1/N)$.

As in SixGrid (16), here with chains of at most two sites, we have
$$
 p_0\rho(p_0/2)\le C\Big(\sum_{\mathcal C_{p_0}\setminus\mathcal C_{R_0}}|E_I|
                                                  +p_0\rho_*\Big).  \tag{15}
$$
For offsets between $p_0/4$ and $p_0/3$ on either side, telescope $b$ along $Q$ to the first argument beyond each chain. The final primitive error is $O(\rho_*)$ and each initial absolute primitive dominates the mass in the corresponding tail up to $O(1/N)$. This also works at the fixed site and all multiplicities are bounded. Add (14) for $R=p_0$ to a large constant divided by $p_0$ times (14) for $R=R_0$, and absorb using (15) and $\rho(R_0/2)\le\rho_0$. For sufficiently large fixed $p_0$ this proves
$$
            \gamma+c(\rho_0+\mathfrak d)
                       \le C(\rho_*+(\log N)/N).                  \tag{16}
$$
By (1), $q=O(k)$ and $\rho_0=O(1/k)$.

To improve $\rho_*$ take the six intervals of radius $10q$ about $iQ$ for $-3\le i\le2$. They contain $\mathcal C_{R_0}$ and are disjoint since the limiting translations are distinct. In their union $\Omega$, the total $\sum_\Omega E$ telescopes to intervals at $-3Q,3Q$ a fixed phase distance from every center. It is $O(q/N)$. The support of the buffered $w$ can be kept out of $\Omega$ at cost $O(q/N)$ since each interval lies within $12q$ of a cut. Repeat (14) with inner radius $R_0$ and this exterior. The core uses (12)–(13) only at fixed radius. Formula (11) has the additional cost $O(q/N)$, and (1) gives
$$
                \sum_{\Omega\setminus\mathcal C_{R_0}} |E_I|
                                             =O(1/k).              \tag{17}
$$
Take offsets on either side of each site between $\alpha_0 k/2$ and $3\alpha_0 k/4$. Telescope to the outer end of these intervals along $Q$. The offsets of the centers relative to $iQ$ are $q-1,0,-(q-1)$ on the three chains in order, and the changes between them are much larger than $\alpha_0 k$. All the differences used are therefore in (17). The endpoint error is $O(1/N)$. This gives $k\rho_*=O(1/k+k/N)$ and hence
$$
                   \rho_*=O(1/N),\qquad
             \gamma+c(\rho_0+\mathfrak d)\le C(\log N)/N.          \tag{18}
$$
We will also use the same telescope at all offsets from $R_0+3$ to $\alpha_0 k$ on either side. It bounds the sum of absolute primitive errors there by $O(1/k)$ by (17), with bounded multiplicities and total endpoint error $O(k/N)$.

## 5. The optimal profiles and the last logarithm

It suffices now to work under (4). In particular this includes all $\gamma\ge0$. By (18) the angular point is within $O((\log N)/N)$ of the strip (4) of FiveTests. It is actually **inside** on layer 4 or 1, and the distances to both ends are $\gg k^{-1}$. At the lower end the argument two indices earlier on layer 4 in the path list would equal $X_2$ (use $-y$ on layer 1). At the upper end the next argument would be $(0,1/2)$, a physical corner. At both ends this contradicts the physical separation of the conjugates proved in §3 even with phase error $o(1/k)$. Thus the three central blocks are singletons and $R'-d\gg k^{-1}$ in that notation.

Use $R=R_0$ or $p_0$ and $\Omega=\mathcal C_{p_0}$. Since $\rho(R/2)\le\rho_0=O((\log N)/N)$, every tested cost without the singleton term is at least $Gp^2D(t)-O((\log N)/N)$. The refinement of FiveTests gives (5) on the moving layers at all bounded offsets within these radii, to error $O((\log N)/N)$. For **each** of the three explicit tests of FiveTests §2, the cost is now also at most $Gp^2D(t)+O((\log N)/N)$ by the same factors and (7) there. Consequently for each of these tests,
$$
            \sum C_I\lambda_I=O((\log N)/N),\qquad
       \sum_{|j|\le R} C(jT_\infty) z_j(1-z_j)=O((\log N)/N).       \tag{19}
$$
The coefficient at $j=1$ is $G\min(t,R'-d)\gg1/k$. This is where the small corner charge matters. Since $z_1\ge1/2$, we get $1-z_1=O((\log k)/k)$. By reflection all but $O((\log k)/k)$ in total absolute mass on layer zero is as in (5).

To get the bound (3) without a logarithm, apply the argument of SixGrid §5.1 to **each** of the three explicit tests. We give the details to check that the shrinking corner coefficient is irrelevant to this step. Each test has an interval of fixed length inside the one specified after FiveTests (7) on which $C$ and $a'$ are bounded below uniformly. Both that interval and its $Q$ translate are away from the sites. The buffers preserve these properties. On this interval take continuous piecewise linear nonnegative tents $P_1$ of integral one and bounded slopes. As in (10) we may subtract a small fixed multiple of a tent from $a'$ before the lower estimate. Retaining the resulting term in (9), and also testing the exterior horizontal comparison SixGrid (12) with the tent twice, gives
$$
                  -O(1/N)\le\sum P_1 E\le O((\log N)/N).
$$
The lower bound uses (7) away from cuts and no logarithm for sampling continuous tents.

Discard the bounded number of arguments whose conjugates are within $2j_0+30$ steps of a cut and choose a remaining subinterval of fixed positive length. The negative variation of $E$ on it is $O((\log N)/N^2)$. Indeed $E_{I+P}-E_I=x_{I+Q}-x_I$. Subtract the two equations (6), retaining the nonnegative slack at $I+Q$ and using (19) at $I$. The conjugate penalties compare consecutive $H$ along $P$ with total absolute change $O(\rho_0)$ by $H_{I+P}-H_I=x_{I+Q}-x_I$. The changes from $d_I$ cost $O(1/N)$ before dividing by $N$, using (7) off the cuts. This proves the variation bound. Placing the two tents on either side of an inner interval gives $\sup |E|+\operatorname{Var}E=O((\log N)/N^2)$ there. In the exterior horizontal comparison taper $a'$ from below at the ends of its boundedly many pieces, so the remainder has small mean. Pair the remainder with a tent of mean one on this inner interval, then pair the minorant less that mean times the tent with itself, as in SixGrid §5.1. The two mixing errors on the first pair are $O(\rho(R/2))$ and $O((\log N)^2/N^2)$, respectively. The continuous pair costs $O(\rho(R/2))$. Thus (10) holds for these three tests with the logarithmic term removed.

Repeat (14) using just these tests. We may drop $\mathfrak d$, which is zero, and the mass boxes of FiveTests §2 hold by (5) on the moving layers. Thus the linear loss in $\mathcal T$ there and (13) still give the full $\rho_0$ term. Repeat (15)–(16) to conclude $\gamma\le O(1/N)$, as desired. The profile errors in (19) and the estimates following (18) suffice for the score argument. $\square$
