# Sharp separation bound at the six-site drop for parameter 27

We prove the separation estimates used in [SixSites](SixSites.md). The proof includes arbitrary competitors, wall retreats, the scales at which two cuts approach one another, and a matching construction. It uses the analytic inequality of [LayerTests](LayerTests.md).

## 1. Grid and statement

Let $s=\sqrt3$ and
$$
 M+sk=3s(2+s)^j,\qquad n=(M+1)(k+1)/2,\qquad j\to\infty .
$$
Then $M,k$ have opposite parities, $g=\gcd(M,k)=3$, and $3k^2-M^2=27$. Use the finite group and physical positions of [CycleGrids §2](CycleGrids.md), with
$$
 N=2Mk/3,\qquad P=(0,1),\quad Q=(1,T),\quad Z=T+1,\quad
  \mathcal I P=Q,\quad \mathcal I Q=P .
$$
A horizontal step is $P+Q$. Use $z=1/s$, $U=z/3$, $T/N=U+O(N^{-2})$. Coordinates in the group are a layer modulo three and an index modulo $N$. Phases have the second coordinate divided by $N$. The conjugation $\mathcal I$ reflects physical positions in the horizontal axis.

Use $h=2,p=1$ in [CornerScale §§1–3](CornerScale.md). This is the ordinary drop from $(B_0,H)=(9,6)$ of [CycleCounts](CycleCounts.md), since $M+sk$ at exponent one is $9+6s$. In particular $1/2<\theta L<1$. Use the constants of LayerTests, calling its limiting height parameter $A_*$, and keep $A=A_*+O(1/N)$ for the finite value in CornerScale (6). Thus
$$
 \theta=9/(4s),\quad e=6U-1,\quad L=1-3U,\quad A_*=3/e,\quad
 G=2\theta A_*,\quad a=L-1/(2\theta),\quad D_0=G(e-a),\quad
 \mathcal Q=2\theta A_*^2 .
$$
The enlarged square has side $\ell=Mk/\sqrt{M^2+k^2}$, $B=v(2v-1)$, $v=k/\sqrt{M^2+k^2}$. With $u$ from CornerScale (6), set
$$
              \Gamma(t)=\frac{N^2}{2B\mathcal Q}((\ell t)^2-u^2).
$$
In particular $\Delta=\mathcal Q\Gamma/N$ in CornerScale. For the full grid $X$ take a fixed $s_0$ sufficiently close from below to $S_{\max}=6 c_{27} A_* P_*$, where $P_*=-\min\Phi$ and $c_{27}=27s/128$.

**Proposition 1.** For any fixed $C_0$, every packing with gain $S-S(X)\ge s_0$ and satisfying the spacing bound
$$
                       3\Gamma\ge D_0-C_0/k                         \tag{1}
$$
has, after a square symmetry, six mass centers within bounded index shifts of
$$
        c,\ c+Q,\ c+2Q,\quad\text{and their images by }I\mapsto-I-P,
      \qquad c=(2,Z/2-q),\quad q\in\mathbb Z .
                                                                    \tag{2}
$$
We choose $c+Q$ as an actual median of the positive masses on the middle arc, so that our cumulative convention is $v_0\le1/2\le v_1$. Then
$$
        q\asymp k,\qquad
        \boxed{\quad 3\Gamma\le D_0-2Gq/N+O(1/N).\quad}              \tag{3}
$$
The tail and splitting conclusions in §§5–6 are part of the proposition.

**Proposition 2.** For any $q$ with $q/k$ in a fixed compact subinterval of $(0,\infty)$, take $c$ as in (2). If $\mathcal I c$ has layer zero and phase coordinate in $[.08,.10]$, there is a packing with
$$
                 3\Gamma\ge D_0-2Gq/N-O(1/N).                      \tag{4}
$$
Its six reference masses $A$ are at $c-P,c+Q,c+2Q+P$ and their images under $I\mapsto-I-P$. The total absolute change from these masses is $O(1/N)$, with zero wall retreats. Every interval of a sufficiently large constant number of consecutive $q$'s meets the layer and phase requirements. Indeed fixing the layer imposes just one residue modulo three and the remaining step in phase tends to $-z$ by the formula for $\mathcal I$.

## 2. Arbitrary competitors and the median graph

We give the upper bound by the subsequence method. Every asserted uniform estimate follows by applying the argument to a sequence violating it with constants tending to infinity, or with fixed positive error for a vanishing estimate. The given lower constraint on $\Gamma$ is positive for large $k$. For a competitor we may always use its actual spacing. By CycleGrids Theorem 1 the actual separation parameter $\mu$ is bounded above. Every limiting mass is at most $r_*=2A_*$ by the interval profile in CycleCounts. If it is less, it is at most $r_-<r_*$ by the strict gap on the left of that endpoint in the mass variable. Its limiting gain is at most $3 c_{27}P_* r_-$. Exclude this by $s_0$. Thus the limiting mass is $r_*$, the limiting parameter is that of the drop and $\Delta=o(1)$. This uses the upper score bound for arbitrary competitors in CycleGrids §4, not only the existence of high-score examples.

Use the reflected primitive $f$, masses $x_I$, short and long excesses $H_I,Y_I$ in CornerScale §§3–4. In particular
$$
 \begin{split}
 x_I&= f_{I+P}-f_I+2A/N,\quad
 H_I=f_{I+Q}-f_I+A(2T/N-1/3),\quad Y_I=H_I+x_{I+Q},\\
 N d_I x_I&\ge\mathcal Q\Gamma/N+\theta'_k\,\mathcal G(H_{\mathcal I I}),
       \qquad \mathcal G(v')=v'(A-v'),\\
 Y_I+Y_{\mathcal I I}&\ge-O(1/N)(Y_I^2+Y_{\mathcal I I}^2)
                        \quad\text{at ordinary starts}.
 \end{split}                                                        \tag{5}
$$
Here $d_I=1+O(1/N)$, $\theta'_k=\theta+O(1/N)$ by the equations there. Ordinary starts include all horizontal edges in open reflected copies of the square. CornerScale (8)–(10) give
$$
 \begin{split}
  &\Gamma=O(1),\quad \sum_I|\mathcal G(H_I)|=O(1),\quad
       \sum_I x_I^-=O(1/N),\\
  &\sum_{I\in B_i}x_I=A+O(1/N),\qquad
       \sum_I d(I)|x_I|=O(1),\\
  &H_I\le A+O(1/N),\quad
       H_I^-\le O(1/N)+C\sum_{j=0}^{J_0}
                     (|x_{I+jP}|+|x_{I+Q+jP}|) .                  \tag{6}
 \end{split}
$$
Here $B_i$ are the nearest-site arcs, $d(I)$ denotes distance in indices to the medians on the layer, and $J_0$ is fixed. The limits of the six median positions give the gain $-c_{27}A_*\sum\Phi$. The minimizers of $\Phi$ are off the walls by [InfiniteJumps §2](../square/InfiniteJumps.md). Increasing $s_0$ if necessary, every median stays a fixed positive physical distance off all walls, even on the reflected torus. No site can be fixed by negation, since its median would be within bounded index distance of a corner by CornerScale (9).

In successor order the layers increase by one. Negation reverses that order, so we may number by $i\bmod6$ with the symmetry $i\mapsto5-i$, starting on layer 2. Use reflected medians under $I\mapsto-I-P$ on the other half. Reflection symmetrizes the arcs up to immaterial choices at equal distances. In particular the positive half-mass median on the chosen middle arc can always be used, with its exact image on the opposite arc. Write $b_i$ for the index of the median and use the lifts in the reference rule of CornerScale §3. The six integers
$$
                      T-(b_{i+1}-b_i)
$$
have sum $6T-N$. They are bounded below. In fact with the signed reference $H^0$ of that rule the sum $\sum|H-H^0|$ is bounded. To see this, the primitive difference is $O(1/N)$ off small fixed arcs around the sites by CornerScale §4.1. Changing the reference centers there to the medians preserves this claim. For the elementary reference the primitive on the exterior of a moving jump is unchanged there up to $O(1/N)$ rounding errors, since moving that jump changes just a signed interval in its own primitive, leaving the identity for the signed $H^0$ intact. To fix the additive constant use global mean zero and reflected medians. Equivalently use the odd reference with rounded reflected centers throughout §4.1. On each arc subtract the two primitives and sum their absolute difference using the first moment in (6). This gives a bounded sum, hence also a bounded sum for their $Q$ difference. A negative integer tending to minus infinity would give that many values $-A$ of $H^0$ in the isolated cut neighborhood and force $\sum|\mathcal G(H)|\to\infty$. This proves the lower bound.

On a subsequence each of the six integers is either bounded, called a link, or tends to positive infinity. Links 2 and 5 are impossible. A median and its reflected partner would be related by $Q$ up to bounded $P$ steps, contradicting physical wall avoidance. Links therefore come in pairs, at 0 and 4 or at 1 and 3. Changing medians by bounded steps for the reference only, arrange exact $Q$ differences on all links, preserving reflection. Use the resulting centers $C_i$ and the corresponding binary reference $x^*,h_I=H_I^0$ with value $A$ on the high intervals and zero elsewhere. Set
$$
 b(I)=f_I-f_I^*,\qquad E_I=H_I-h_I=b(I+Q)-b(I),\qquad
 \rho(r)=N^{-1}+\sum_{d(I)\ge r}|x_I| ,
$$
now measuring $d(I)$ from the adjusted centers. We have
$$
 \sum(|b(I)|+|E_I|)=O(1),\qquad
 \rho(r)\le C/r,\qquad
    \sup_{d\ge r+1}|b|+\operatorname{Var}_{d\ge r+1} b=O(\rho(r)).
                                                                    \tag{7}
$$
The variation may count jumps to zero at the ends. These estimates follow by summing the primitive from arc midpoints, which have error $O(1/N)$, and (6). The six phases of $C_i$ satisfy LayerTests §1 with $U_k=T/N$, $s_i=(T-(b_{i+1}-b_i))/N$ using the adjusted indices. Reflection in phases has the extra shift $-1/N$. It only costs $O(1/N)$ in Lipschitz tests. In particular $s_i=s_{4-i}$.

## 3. Test identity, exterior terms and annuli

Call $C_i,C_i-Q$ the cuts, identifying coincident ones. In LayerTests use $U_k$, and absorb $O(1/N)$ coefficient errors into bounds with the limiting constants. Denote a test by $w,C$. On the grid take $C_I$ in sums of weights to mean the sample $C(\operatorname{phase} I)$, distinguished from a center $C_i$ by the group subscript. Take $w_I$ to be the average of $w$ in the cell of length $1/N$ ending at $I$. Then
$$
 N\sum C_I x_I=\sum w_I E_I .
$$
Indeed $C$ vanishes at the reference masses and the derivative identity in LayerTests gives the formula by summation by parts in $P$. With
$$
       \lambda_I=N d_I x_I-\mathcal Q\Gamma/N-
                                  \theta'_k\mathcal G(H_{\mathcal I I})\ge0 ,
$$
(5) implies
$$
 3\mathcal Q\Gamma+\theta\sum C_{\mathcal I I}\mathcal G(H_I)
                   +\sum C_I\lambda_I/d_I
        \le \sum w_I E_I+O(1/N).                                 \tag{8}
$$
Here $\sum C_I=3N+O(1)$, and (6) bounds the errors.

We use the following exterior estimates, giving the details about multiple layers. Let $\Omega$ be a union of boundedly many intervals of total size $o(N)$ or at most a sufficiently small fixed fraction of $N$, containing radius $r+5$ about every cut. Require $w_I=0$ on $\Omega$. This can always be done for the cut neighborhoods of outer radius $R$ below by using the buffer in LayerTests §1 with $\epsilon=O((R+1)/N)$. It changes the kernel by $O((R+1)/N)$. In the exterior
$$
 \theta\sum_{I\notin\Omega} C_{\mathcal I I}\mathcal G(H_I)-\sum w_I E_I
 \ \ge\ \theta A_*\sum_{\Omega}E_I+\sum a_I' E_I-O(\rho(r)),
 \quad a_I'=(G\mathbf1_{h_I=0}-w_I)\mathbf1_{I\notin\Omega}.
                                                                    \tag{9}
$$
Up to harmless $O(N^{-2})$ changes from using $U_k$ in the height, the weights $a'$ are nonnegative with grid mean bounded below, since $G(3-e)>6 A_*$. We may use the finite height $2\theta\cdot 3/(6U_k-1)$ in $a'$ throughout. Also
$$
                    \sum a_I' E_I\ge-O(\rho(r)+(\log N)/N).        \tag{10}
$$
For a union $V$ of boundedly many intervals at distance at least $r+J_0+5$ from the cuts we have
$$
 \theta\sum_{I\in V}C_{\mathcal I I}\mathcal G(H_I)
       \ge\theta A_*\sum_{I\in V}|E_I|-O(\rho(r)+|V|/N).           \tag{11}
$$

For (9) and (11) linearize $\mathcal G$ at $h_I$. The error from squares is $O(\rho(r))$ by (7). The factor $C_{\mathcal I I}$ can be replaced by its mean one in the linear term at the same cost. Indeed the two sampling bounds of [MovingPeak §2](MovingPeak.md) hold along every $P$ segment for a function of $\mathcal I I$. Split into three residue classes, each sampling its layer with step $3T/N=z+O(N^{-2})$. Unequal counts between the three classes cost a constant times the supremum. The discrepancy in sums is $O(\log N)$ for uniformly bounded variation and $O(1)$ for a continuous piecewise linear function with bounded slopes and boundedly many breaks. Partial summation permits the outside weight of supremum and variation $O(\rho(r))$. Now use $\sum E_I=0$ for (9) and the last line of (6) for the signs in (11).

For (10), any uniformly bounded nonnegative weights $a'',a'''$ supported on $a'>0$ satisfy
$$
        \sum a''_I a'''_{\mathcal I I}(E_I+E_{\mathcal I I})
                                                   \ge-O(\rho(r)).
                                                                    \tag{12}
$$
On ordinary starts use (5). Replacing $Y_I$ by $E_I$ on this low exterior costs in absolute sum at most $\sum |x_{I+Q}|=O(\rho(r))$ with the sum restricted to that exterior. The quadratic errors are smaller by (7). The omitted starts and their conjugates lie on boundedly many rows or columns, spaced at least $k$ in the $P$ direction on each layer. At an omitted physical index $(i,j')$ with $|j'|\le k$ use instead the ordinary index $I'=I+(M-j'+d k)P$, choosing $d=0$ or 1. Its vertical index $M+d k$ stays away from walls and one horizontal choice does too. The conjugate is $I+(-M-j'+d k)P$, by reflection of the physical indices. Both are within $O(k)$ steps on the same layer. Discard the bounded number of omitted indices within this distance plus three of exterior or low boundaries, charging $O(\rho(r))$. The other comparisons stay on a single low exterior interval. Each negative part of $E_I$ is bounded by variation within that neighborhood, the two short-to-long corrections and the quadratic error by (5). The neighborhoods have bounded overlap along the omitted sets, proving (12).

To finish, as in MovingPeak §3.2 take a continuous piecewise linear tent $P_0$ of mean one within an interval where $a'$ has a positive lower bound, fixed distance from the cuts. Such intervals exist by the positive mean and bounded number of pieces. Restrict $a'$ to a small fixed neighborhood of the cuts to obtain $a''$, with grid mean $m$, making $a'-a''-mP_0$ nonnegative with grid mean bounded below. Use (12) on $a'',P_0$. For the first term mix the tent at cost $O(\rho(r))$, and for the second mix $a''$ against $P_0 E$ at cost $O((\log N)/N)$ by (7) away from the cuts. This gives the required lower bound on $\sum(a''+mP_0) E$. Apply (12) with both weights the remainder, which vanishes near the cuts. The two sums coincide by involution, and the mixing error is again $O((\log N)/N)$. This also proves (10) if a sufficiently small fixed multiple of any given tent inside a positive plateau of $a'$ is subtracted first.

## 4. How many links are necessary?

The links divide the sites into chains of lengths one, two or three, with the mirror chain of each distinct. Use the cuts from the site just before a chain in the $Q$ direction through its last site. That is, a chain starting at $c$ of length $l$ uses $c+mQ$, $-1\le m\le l-1$. Within each layer, distinct cuts are separated by distances tending to infinity. This follows from the order of starts and ends of the high intervals and the definition of the links. Take neighborhoods of radius $R$ about every cut, using the reflected sets of indices by $I\mapsto-I-Q$ for the mirror chains (this shifts the centers by one). First let $R$ tend to infinity sufficiently slowly compared with these distances and $k$. Use $\Omega$ equal to this union.

At offset $j$ in a chain, $|j|\le R$, let $u_j,v_j,w'_j$ as needed be the fractions of positive mass strictly before the corresponding index in each successive cluster, normalized by its positive total. They are nondecreasing. For three sites the four $H$ values on the cuts are
$$
                    A(u_j,\ v_j-u_j,\ w'_j-v_j,\ 1-w'_j)          \tag{13}
$$
up to errors of total size $o(1)$ on the list. For two or one site omit the unused levels, keeping the successive differences from zero to one. To see this, write $H=h+b(\cdot+Q)-b$. The outer primitive values are at distances at least some $r_*\to\infty$ from every site, with $R/r_*\to0$, so they are $O(\rho(r_*))$. The other values follow by the cumulative masses, using (6), the exterior anchor errors $O(1/N)$, and the reference jump at the center. The same telescope gives $\sum_\Omega E_I=o(1)$. For a long excess at an internal link the second of the two cumulative levels in the difference is taken one step later. The weights at the conjugate cuts all agree within $O(1/N)$ for each $j$ because $\mathcal I Q=P$. Including the mirror chain uses the coefficient
$$
           c_j=C(y_j)+C(-y_j),\qquad
           y_j=\operatorname{phase}(\mathcal I(c+jP)).
$$
The shift in the reflected formula costs $O(1/N)$ as well. Summing $\mathcal G$ in (13) gives $-2A^2 f$ with exactly the factor of LayerTests §3. The factor for two sites is that in LayerTests (3). A single site gives nonnegative penalties. Inserting these formulas into (8)–(10), with $r=R-6$, bounds $3\Gamma$ by the sum of the tested factors, with $o(1)$ error. This already excludes zero links by (1).

Here are details on the horizontal comparisons needed to use the path estimates. At a linked cut the physical index is away from the walls, and (5) gives the break inequalities whenever the conjugate long excess is $o(1)$. In checking this excess the conjugates of successive cuts differ by one $P$ step. One may therefore allow links in the **path list** between $j$ and $j+1$ when $y_j$ is in the closed high set of LayerTests or within a small distance of it. More precisely take a radius $r'\to\infty$ in index units, $r'=o(k)$, and allow this also within $r'$ of either end of any high interval, including a zero interval. At all other starts the reference is low and (7) gives error $O(\rho(r'/2))$. Take $R$ so slowly growing that $R/r'\to0$ and $Rr'/N\to0$.

If just one pair of links is present, the conjugate cannot approach any of the four paired sites within $o(k)$ indices. Their physical positions are, up to bounded steps, the position of $c$ and its negative, whereas the conjugate changes just one sign, and both coordinates avoid walls. Among the two remaining sites at most one can be within $o(k)$ steps of any of the conjugates considered, by the same sign argument. Two successive path links require the intermediate argument to be within $O(r'+1)$ of a site. Indeed adding $Q$ to a point of a high interval takes it to the right of the successor at distance at most $e+o(1)$, much less than the gap to the next high interval. Three successive links would require two different such intermediate sites. Thus a block has length at most three and the two high intervals of a double link are distinct. The coefficient estimates of LayerTests §2 cost only $O((r'+1)/N)$ per entry from endpoint errors, including the shift of the reflection. We obtain $3\Gamma\le 2Ge/3+o(1)<D_0$, a contradiction.

We must therefore have the two chains of three. Number them so $s_5\le s_2$, exchanging by a rotation of three in the site labels if necessary. The only possible path links now come from layer 1, because the physical sign argument excludes all six sites. Take $c+Q$ to be the actual median in the middle. Reflecting the three adjusted centers puts the others at $-c-2Q-P,-c-Q-P,-c-P$. From the gap preceding $X_0$ along the successor cycle, $2b_0=Z-2-Ns_5$ modulo $N$. We can take $b_0=Z/2-q$ with
$$
                          Ns_5=2q-2.                             \tag{14}
$$
Adding $N/2$ to all indices if necessary is permissible. It translates the reflected torus by $(M k/3,kM/3)$ in physical grid indices. One entry vanishes modulo its period while the other is a half period on the axis with even grid bound. After folding it is a symmetry of the square and of the reference lattice. Also $q\gg k$ because otherwise along a subsequence $c$ would approach a physical corner. In fact at $q=0$ the physical indices are $(4-3Z/2,-3Z/2)$, congruent to $(1,0)$ modulo $(M,k)$ by CycleGrids §2. Thus the two nonzero high lengths in indices and all distinct-cut separations are at least a constant times $k$.

Apply LayerTests (4) with the two red and blue tests of its §3. This gives
$$
                3\Gamma\le G\max(e/2,e-s_5-a)+o(1),
$$
and therefore $q=o(N)$. For each of the tests separately the cost is at least $D_0-o(1)$ by (8)–(10). We now make the error estimates quantitative.

## 5. Fixed radii and the sharp upper bound

Let $\alpha>0$ be a sufficiently small fixed number, so all the distinct cuts are separated by $100\alpha k$ indices or more in a common layer, and the physical wall and conjugation exclusions hold to at least this distance. Put $\rho_*=\rho(\alpha k)=O(1/k)$ and $\rho_0=\rho(10)$. Write $\mathcal C_R$ for the cut neighborhoods in §4. For **fixed** $R$ the errors in (13), the break conditions and the telescope in §4 are $O(\rho_*)$ per offset. In the break conditions use the actual layer-1 closed intervals for path links. No endpoint near-miss matters, since all these conjugates are at least $\alpha k$ indices from the sites and their relevant bounded $Q$ translates. There is no layer or wall exception. The cost of buffering the weights in a test to miss $\mathcal C_p$ for $p\ge R$ is $O(p/N)$ in (8), for either color.

Here $p$ denotes an outer numerical radius. Fix $R_0$ large compared with $J_0+20$. We use $R=p$ or $R=R_0$, where $p>10R_0$ is a sufficiently large constant chosen below. Let
$$
                  \gamma=3\Gamma-D_0+2Gq/N .
$$
For $\Omega=\mathcal C_p$ and either core of radius $R$, the preceding estimates give
$$
  \gamma+c_1\rho_0+c_2\sum_{\mathcal C_p\setminus\mathcal C_R}|E_I|
    \le C\big(\rho(R/2)+p\rho_*+(\log N)/N\big).                  \tag{15}
$$
Constants here are independent of the large fixed radii. We detail the use of stability. For $R_0$ large, both color costs on either core are within a small fixed one-sided error of $D=G(e-s_5-a)$ from below. Indeed apply (8)–(11) as in §4, now charging $O(\rho(R/2)+p\rho_*+(\log N)/N)$ before applying any path bound. The telescope $\sum_\Omega E=O(p\rho_*)$ and the intervening annulus uses (11) with $r=R/2$. By (7) the errors are sufficiently small for $R_0$ large, followed by $k$ large. The two positive factor sums of LayerTests §3.1 are then at least $.49,.99$. Apply that section to the **blue** test. The tails beyond the central four entries on either side are bounded by a constant times one minus the blue positive factor sum, plus $O(R\rho_*)$. These cumulative tails include the masses beyond the cutoff, since the levels use the full cluster totals. Hence (6) gives the term $c_1\rho_0$ when bounding the blue cost from above, with the allowed error. This proves (15), and one may retain a positive constant times $\sum C_I\lambda_I$ on the left for that blue test. The term (14) costs only $O(1/N)$.

For the annulus with inner radius $R_0$ we also have
$$
 p\rho(p/2)\le C\left(\sum_{\mathcal C_p\setminus\mathcal C_{R_0}}|E_I|
                                           +p\rho_*\right).
                                                                    \tag{16}
$$
Indeed on each side of each center take offsets of absolute value between $p/4$ and $p/3$. Telescope $b$ using up to three $Q$ steps to the first argument beyond the chain, where $|b|=O(\rho_*)$. All differences are on this annulus with bounded multiplicity. The absolute primitive at each of these offsets dominates the positive mass beyond $p/2$ on that side up to $O(1/N)$, by the exterior anchors and (6). Sum these inequalities, including the negative mass error in $p\rho_*$.

Use first (15) with $R=p$ and then add (15) with $R=R_0$ times a sufficiently large constant divided by $p$, using (16). The latter right side has $\rho(R_0/2)\le\rho_0$. Fix $p$ large enough to absorb this term. Dividing by the resulting coefficient of $\gamma$ gives
$$
             \gamma+c_3\rho_0\le C(\rho_*+(\log N)/N).             \tag{17}
$$
Consequently $q=O(k)$ and $\rho_0=O(1/k)$ by (1).

To improve $\rho_*$ use the six consecutive sites in the order $3,4,5,0,1,2$. Their offsets from a single $Q$ chain are at most $2q+O(1)$ by (14). Use $\Omega$ consisting of the seven intervals of radius $10q$ about $C_3+iQ$, $-1\le i\le5$. The limiting cuts are distinct, since no nonzero bounded multiple of the limiting translation is zero. These intervals contain $\mathcal C_{R_0}$. Summing $E$ along them telescopes to the two primitive intervals at $i=-1,6$, both a fixed phase distance from every site. Thus $\sum_\Omega E=O(q/N)$. Repeat the inner-radius argument of (15), with the buffer of order $q/N$. It gives
$$
     \sum_{\Omega\setminus\mathcal C_{R_0}}|E_I|
                   \le C(\rho_0+q/N+k^{-1})=O(1/k).              \tag{18}
$$
Here $\gamma\ge-C_0/k$, and (11) has the additional cost $O(q/N)$. As in (16), now take offsets between $\alpha k/2$ and $3\alpha k/4$ on either side. Telescope to the outside end of the seven intervals by at most six $Q$ steps. All comparisons are inside the annulus, since the offset jump at the seam between sites 5 and 0 is $2q-2\gg\alpha k$, with $\alpha$ chosen sufficiently small. We obtain $k\rho_*\le C(\sum_{\Omega\setminus\mathcal C_{R_0}}|E_I|+k/N)$. Hence
$$
       \rho_*=O(1/N),\qquad \gamma\le O((\log N)/N).                \tag{19}
$$
A further consequence of (18) is
$$
                \sum_{I\in\cup B_i,\ d(I)>2R_0+10}d(I)|x_I|
                                      =O(1/k)+O(N\rho_*).          \tag{20}
$$
More precisely the part with $d(I)<\alpha k$ is $O(1/k)$. For this part telescope as above from each offset between $R_0+3$ and $\alpha k$ on both sides, bounding the sum of absolute primitive errors by (18) plus $O(k/N)$ with bounded multiplicities. Each tail mass is counted at least half its distance for the indicated range. The part at $d(I)\ge\alpha k$ has total absolute mass $O(1/N)$, which will suffice for the score.

### 5.1 Removing the logarithm with a one-sided estimate

We include this improvement for the square-root count. It suffices to work when $\gamma\ge0$. Then $\rho_0=O((\log N)/N)$ by (17), (19). In both applications of (15) with fixed radii we have
$$
                 \sum C_I\lambda_I=O((\log N)/N)                  \tag{21}
$$
for the blue test. For its exterior weight $a'$ there is an interval of fixed positive length where both $a'$ and $C$ have strictly positive lower bounds. In fact use the gap after $X_0$ on layer 2, with offset in a closed inner interval of $(J,L)$ in the notation of LayerTests. There $w=0$, and the small pulse in (2) of LayerTests has limiting value $G(L-t)$ at offset $t$. Both this interval and its $Q$ translate stay a fixed distance from the sites. Buffers of fixed index radius preserve the bounds.

For any fixed piecewise linear nonnegative tent $P_1$ of integral one in this interval, with bounded slopes, we have
$$
            -O(1/N)\le \sum P_1 E\le O((\log N)/N).
$$
For the lower bound use (12) with the tent twice, with error $O(1/N)$ since it and its translate are away from the sites, then mix the tent without a logarithm. For the upper bound subtract a sufficiently small multiple of $P_1$ before (10). The corresponding term stays on the left of (15) and all other errors there are $O((\log N)/N)$, proving the claim.

On this interval the **negative** variation of $E$ is $O((\log N)/N^2)$. Indeed
$$
             E_{I+P}-E_I=x_{I+Q}-x_I .
$$
Subtract the two diagonal equations with slacks in (8). Keep the nonnegative contribution at $I+Q$ and charge the other slack by (21). The penalty differences compare $H_{\mathcal I I+P}$ and $H_{\mathcal I I}$. Exclude indices for which $\mathcal I I$ is within 12 steps of any cut. There are boundedly many such indices by permutation. Remove them and choose a subinterval of length bounded below, placing both tents used below inside this subinterval. On it the sum of the absolute differences of the two penalty arguments is $O(\rho_0)$ by $H_{I+P}-H_I=x_{I+Q}-x_I$. Replacing $d_I,d_{I+Q}$ by one on the left of the diagonal equations costs $O(1/N)$ in sum before division by $N$, since the sum of the two absolute masses is $O(1/N)$. These bounds prove the negative variation estimate.

Choose tents first to the left and then to the right of an inner interval of fixed positive length, all in the subinterval just selected. The lower bound with the left tent and upper bound with the right one, and the negative variation estimate, give $\sup |E|+\operatorname{Var} E=O((\log N)/N^2)$ on the inner interval. This step needs no lower bound on the translated test $C_{I+Q}$.

Now improve (10) for this blue test exactly as follows. Replace the step weight $a'$ by a continuous piecewise linear minorant obtained by tapering on small fixed widths near the ends of its constant pieces. Cells at jumps may be discarded as part of the remainder. The minorant has bounded slopes, a bounded number of pieces and a positive plateau on which to put a tent of mean one in the inner interval. Make the mean $m$ of the nonnegative remainder sufficiently small that subtracting $m$ times the tent from the minorant preserves nonnegativity and a positive lower bound for its mean. Pair the remainder with the tent in (12). Mixing the tent costs $O(\rho(r))$, and mixing the remainder against $E$ times the tent costs $O((\log N)^2/N^2)$ by the improved bounds. Pair the reduced minorant with itself using the no-logarithm estimate. This proves (10) with error $O(\rho(r))$ in the two fixed-radius estimates. In (15) the logarithm is now absent. Repeating (16)–(17) with (19) gives $\gamma\le O(1/N)$, proving (3).

## 6. The bounded offsets at equality

Write $y=\operatorname{phase}(\mathcal I c)$. There is a fixed finite subset of the three circles such that when $y$ tends to any other point the following description holds. Use (8)–(11) with the fixed radius $R_0$, without first selecting a color. The two tested costs are at least $D_0-o(1)$ by (14), (17), (19) and (1). Apply LayerTests §3.1. The winning blue block cannot be double except in the limit of a high endpoint, by the last equality restriction preceding (4) there. We can exclude all translates of the limiting endpoints by at most $R_0+3$ forward or backward steps. Thus outside the finite exceptional set, both central blocks are singletons. The median convention places them at 0 and 1. By (9) of LayerTests the six masses, to $o(1)$ on every bounded set of offsets, are the following and their reflections.
$$
   \begin{array}{c|l}
    \text{middle}& A\text{ at }c+Q\\
    \text{outside}& A\text{ at }c-P,\quad A\text{ at }c+2Q+P
   \end{array}
$$
One may move a fraction between zero and $1-1/\sqrt2$ of the first outside mass one step forward, **or** of the second one step backward. The table is understood up to such a choice along each subsequence. Equations (6), (18)–(20) handle offsets beyond the fixed list. This concludes Proposition 1.

## 7. Realizing the upper bound

The construction uses the **horizontal** step $Z$ to place the masses. In the following paragraphs use $U'=Z/N$, $e'=6U'-1$ and $L'=1-3U'$ (unrelated to a Bézout coefficient). For a mass at $I$ use its midpoint coordinate $(b_I+1/2)/N$ on its own circle. Give mass $A$ to
$$
                 c-P,\quad c+Q,\quad c+2Q+P
$$
and their three reflected indices. Denote the reference masses by $x^0$. With their midpoint sites $X_i$ the successor rule is exact with the step $(1,U')$ and
$$
    s_0=s_1=s_3=s_4=0,\qquad s_5=l=(2q+1)/N,\qquad s_2=d=e'-l .
$$
Here $s_i$ denote lengths, distinct from the fixed score threshold in §1. Let $f^0$ be the odd reference primitive of these masses, with $H^0$ given by the signed rule in CornerScale §3. Its $Y^0=H^0+x^0_{\cdot+Q}$ is the ordinary binary high function for the horizontal step. This follows also by extending each signed interval one unit to the left. The only nonbinary $H^0$ entries are $-A$ at $c,c+P+Q$ and their images by $I\mapsto-I-Q$.

Choose fixed large constants $C_1,C_2$ and put
$$
 W=\mathcal Q-C_1/N,\qquad \eta=C_2/N,\qquad \beta=(W+6\eta)/e' .
$$
With $y$ the midpoint phase coordinate of $\mathcal I c$ on layer zero, define a positive atomic measure $\nu$ by the following atoms and their negatives in the group:
$$
                  (0,y)\ \text{of mass }W/2,\qquad
          (1,y+U')\ \text{of mass }W .
$$
The half weight is useful. The full four negative impulses permitted separately by (5) are not needed.

Build a primitive $\phi$ of slope $\beta$ between jumps, with **downward** jumps $\nu$ and with free resets at the six reference sites. Its values $V_i$ immediately after the sites are specified up to a common constant by
$$
                 V_{i+1}-V_i+\beta s_i=W\mathbf1_{i=2}+\eta .
$$
The sum of these equations is consistent. Sample $\phi$ at ordinary index coordinates $b_I/N$, so that every jump lies halfway between samples. We can take the odd part by averaging $\phi(I)$ and $-\phi(-I)$ after the following calculation.

Write $R^Z_I=\phi_{I+P+Q}-\phi_I$. On low intervals $R^Z_I\ge\eta$. Indeed the four atoms of $\nu$ lie in the gaps after sites 3, 4 and 5 at offsets
$$
 r_\pm=(3U'-l)/2\pm y,\qquad d<r_-<r_+<L'.
$$
Gap 3 has $W$ at $r_-$, gap 4 has $W/2$ at each offset and gap 5 has $W$ at $r_+$. At offset $t$ after $X_i$ on low the image is at $t+s_i$ after $X_{i+1}$. Thus the excess above $\eta$ on the six low intervals in order is
$$
 0,\quad 0,\quad W\mathbf1_{t<r_--d},\quad
 \tfrac W2\mathbf1_{r_-<t<r_+},\quad
 \tfrac W2\mathbf1_{r_-<t<r_+},\quad
 W\mathbf1_{t>r_+}.
$$
The last low interval has length $L'$. The integral over low, summed over the three layers, is $W(L'-d)+O(1/N)$. The high and low labels are invariant by $I\mapsto-I-P-Q$, so both the inequality and the integrated estimate hold for the odd part. Use this part from now on. Both $\phi$ and its variation on each layer are bounded independently of the two chosen constants for sufficiently large $N$.

For the remaining correction set
$$
  R^T_I=\phi_{I+Q}-\phi_I,\qquad
  L_I=\theta'_k(A-2H^0_I)R^T_I,\qquad
  m_a=\frac1N\sum_{I\text{ on layer }a}L_{\mathcal I I},
                      \qquad \bar L=\frac1{3N}\sum L_I .
$$
The variation of $L$ on each layer is bounded. We have $m_a=\bar L+O(1/N)$, since the conjugate of layer $a$ consists on each layer $a'$ of the indices $b'-Ta'=a\bmod3$ by the involution. Taking every third sample of an array of bounded variation gives this error. Also
$$
                    3\bar L=G W(L'-d)+O(1/N).                     \tag{22}
$$
Indeed $R^T$ has zero total, and replacing it by $R^Z$ has bounded total absolute cost, as does changing the signed short labels to the long ones. Use the computed low integral and the step function sampling error.

Take the primitive $p$ of mean zero on each layer with
$$
     p_{I+P}-p_I=(L_{\mathcal I I}-m_a)/N^2 .
$$
This is odd, since the short reflection gives $L_{-I-Q}=L_I$ and the layer means agree at opposite layers. We have
$$
 \|p\|_\infty=O(1/N),\qquad
          \|p_{\cdot+Q}-p\|_\infty+\|p_{\cdot+P+Q}-p\|_\infty=O(1/N^2).
                                                                    \tag{23}
$$
For the second estimate differentiate the $Q$ difference in $P$. The sum of absolute differences is $O(1/N^2)$ by $\mathcal I Q=P$, the variation of $L$ and the estimate for $m_a$. The $Q$ difference has mean zero in every layer, proving the claim.

Use the actual displacement $B[J f_I+\bar J f_{\mathcal I I}]$ in the vector notation of CornerScale (6), with
$$
                         f=f^0+\phi/N+p .
$$
Oddness gives zero wall normals. The long excesses are $Y^0+R^Z/N+O(1/N^2)$, hence at least a sufficiently large constant times $1/N^2$ by choosing $C_2$ large. The horizontal formula in (5) and CornerScale (7) therefore gives the target squared length $u^2+2B\mathcal Q\Gamma/N^2$ for bounded $\Gamma$ in the range of (4), including wall edges.

For diagonals $H=H^0+R^T/N+O(1/N^2)$. The right side of the first length inequality in (5) is
$$
  \theta'_k\mathcal G(H^0_{\mathcal I I})+
                 (\mathcal Q\Gamma+L_{\mathcal I I})/N+O(1/N^2).
$$
At a reference mass the left side is of order $N$ and positive. At a mass of $\nu$ it is at least $-W-O(1/N)$, and the first term on the right is $-2\theta'_k A^2=-\mathcal Q+O(1/N)$. These are precisely the four conjugates of the nonbinary starts, so $C_1$ sufficiently large works. At every other index the first term on the right vanishes and the left side is
$$
               (\beta+L_{\mathcal I I}-m_a)/N+O(1/N^2).
$$
All implied constants in these local tests may be chosen uniformly for $W$ bounded and $\eta\le1$ as $N$ grows. Thus one may use $\mathcal Q\Gamma=\beta-\bar L-O(1/N)$ with sufficiently large fixed subtraction. All remaining pairs have a fixed margin. By (22)
$$
        3\mathcal Q\Gamma=(3/e'-G(L'-d))W+O(1/N)
                         =\mathcal Q(D_0-2Gq/N)+O(1/N),
$$
since $GJ=A_*$. The total absolute mass correction is $O(1/N)$ by construction. This proves Proposition 2. $\square$
