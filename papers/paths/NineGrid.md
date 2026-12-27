# A bound for all competitors at the nine-site level

The two seeds with parameter 47 give different orbits. Here the seed is $(1,4)$, not the one in [FourOrbits](FourOrbits.md). We give the global upper estimate for [NineSites](NineSites.md). A matching construction is in [NineBuild](NineBuild.md).

## 1. Statement

Set $s=\sqrt3$, $M+sk=(1+4s)(2+s)^j$, $n=(M+1)(k+1)/2$ and let $j\to\infty$. The bounds are coprime and of opposite parities. In [CycleGrids §§1–2](CycleGrids.md) use one circle with $N=2Mk$, steps $P=1,\ Q=T,\ Z=P+Q$, and conjugation $\mathcal I I=TI\bmod N$. In physical indices $I$ represents $(I,I)\bmod(2M,2k)$, $T\equiv1\bmod 2M$, $T\equiv-1\bmod 2k$. By (5) there $T/N=z+O(N^{-2})$, $z=(35+s)/47$. This is the ordinary level $h=9,p=7$ ($B_0=14,H=9$ in [CycleCounts](CycleCounts.md)). Indeed multiplying the seed by $2+s$ gives $14+9s$ and $3-s<9s-14<6-2s$. The level is strictly interior.

Use $e,l,\theta,A_*,G,a,D$ from [NineTests](NineTests.md) and the finite $A=A_*+O(1/N)$, $u$ from [CornerScale (6)](CornerScale.md). Put
$$
 \begin{gathered}
 \ell=Mk/\sqrt{M^2+k^2},\quad v=k/\sqrt{M^2+k^2},\quad B=v(2v-1),\\
 \mathcal Q=2\theta A_*^2,\qquad
 \Gamma(\sigma)=\frac{N^2}{2B\mathcal Q}\big((\ell\sigma)^2-u^2\big),\qquad
 D_0=GeD,\qquad e_k=9T/N-7,\\
 c_{47}=47s/128,\qquad
 S_{\max}=c_{47} A_*\big(8P_*-\Phi(0,0)\big),\qquad P_*=-\min\Phi .
 \end{gathered}
$$
Here $\sigma$ is unit-square separation. By [CornerExclusions Theorem 1](CornerExclusions.md) $S_{\max}$ strictly exceeds the low score $c_{47}P_* r_-$. In fact $F=3\cdot10^2-17^2=11$ in the ordinary-level test there. Take a fixed $s_0<S_{\max}$ sufficiently close from below.

**Proposition.** For any fixed $C_0$, take arbitrary packings with
$$
           S-S(X)\ge s_0,\qquad
           \Gamma(\sigma)\ge D_0-C_0/k ,                          \tag{1}
$$
where $X$ is the complete reference grid. After a square symmetry the mass centers up to bounded shifts are zero and
$$
  c,\quad c+Q,\quad c+2Q,\quad c+3Q,\qquad
            \text{and their negatives}.
$$
We take $c+Q$ to be a median of the second positive mass cluster. There are two possibilities, with $q\asymp k$ in both,
$$
 \begin{array}{c|c|c}
 \text{case}&c&q\\\hline
 0&T-q&\mathbb Z\\
 1&T-Ne_k/2+q&\mathbb Z+1/2 .
 \end{array}                                                       \tag{2}
$$
The first moments about these centers are bounded and
$$
              \boxed{\ \gamma=\Gamma-D_0+2Gq/N\le O(1/N).\ }       \tag{3}
$$
The conclusions concerning the tails in §4 apply throughout (1).

For the following finer description assume also $\gamma\ge-C_1/N$ for any fixed $C_1$. Use the reference masses
$$
 \begin{array}{c|c}
       -P,0&A/2\ \text{each}\\
       c-P+iZ,\quad 0\le i\le3&A\ \text{each}\\
       -c-iZ,\quad 0\le i\le3&A\ \text{each}.
 \end{array}                                                       \tag{4}
$$
There is a finite exceptional set of phases in each case. When $\operatorname{phase}(\mathcal I c)$ tends to any other phase, the masses on bounded offsets differ from (4) by $o(1)$, with one possible change **only in case 0**. One may have to move a fraction at most $1-1/\sqrt2$ of the first moving mass forward one step or of the fourth backward one step, with its reflection. All statements may be checked by passing to further subsequences, which gives uniform estimates by contradiction.

## 2. Grid identities and cuts

The following reductions specify the application of [SixGrid §§2–4](SixGrid.md) and [FiveGrid §§1–3](FiveGrid.md) to a single circle with one fixed site. Use actual separation in (1). Its parameter $\mu=N(\ell\sigma-1)/B$ is bounded by CycleGrids Theorem 1. At or above the limiting level every limiting mass is at most $r_*=9A_*$ by the profile in CycleCounts, and if smaller is at most $r_-$. This uses the strict mass gap to the left of $r_*$ in that profile. CycleGrids §4 then bounds the limiting score gain of that alternative by $c_{47}P_*r_-<s_0$. Hence the only possibility is the level itself at mass $r_*$ and $\Delta=\mathcal Q\Gamma/N=o(1)$ in CornerScale. This step applies to all competitors, including any having different lattice orientations before matching.

Write $f$ for the odd primitive after wall restoration, $x$ for its masses, $H,Y$ for short and long excesses. By CornerScale (6)–(10),
$$
 \begin{split}
 x_I&=f_{I+P}-f_I+9A/N,\qquad
 H_I=f_{I+Q}-f_I+Ae_k,\qquad Y_I=H_I+x_{I+Q},\\
 N d_I x_I&=\mathcal Q\Gamma/N+\theta'_k\,\mathcal G(H_{\mathcal I I})+\lambda_I,
   \qquad \mathcal G(v')=v'(A-v'),\qquad \lambda_I\ge0,\\
 Y_I+Y_{\mathcal I I}&\ge-O(N^{-1})(Y_I^2+Y_{\mathcal I I}^2)
                                  \quad\text{at ordinary starts},\\
 |\Gamma|+\sum|\mathcal G(H_I)|+\sum d(I)|x_I|&=O(1),\qquad
      \sum x_I^-=O(1/N),\qquad \sum_{I\in B_i} x_I=A+O(1/N),\\
 H_I&\le A+O(1/N),\qquad
 H_I^-\le O(1/N)+C\sum_{j=0}^{J_0}(|x_{I+jP}|+|x_{I+Q+jP}|).
 \end{split}                                                       \tag{5}
$$
Here $d_I=1+O(1/N)$, $\theta'_k=\theta+O(1/N)$, $J_0$ is fixed, $B_i$ are nearest-site arcs and $d(I)$ the distance in steps to a nearest center. All open reflected horizontal edges are ordinary. Centers may be shifted by bounded amounts for these estimates.

Number the nine sites in successor order by $i\bmod9$, with the unique fixed site at $i=0$, so negation sends $i$ to $-i$. The actual mass reflection is $I\mapsto-I-P$. A median on the fixed arc is within bounded steps of zero or $N/2$, by reflection and (5). Translation by $N/2$ if necessary is a symmetry after folding since exactly one of $M,k$ is odd. Adjust this reference center to zero. Since the limiting score is $-c_{47} A_*$ times the sum of the nine limiting $\Phi$ values by CornerScale, and all minimizers avoid walls by [InfiniteJumps §2](../square/InfiniteJumps.md), each moving median stays a fixed positive distance from all walls in physical coordinates when $s_0$ is sufficiently high. This uses the one contribution $\Phi(0,0)$ at the fixed site.

Take the first four moving centers at positive mass medians and the other four at their negatives. Use cyclic lifts of successive differences with sum $7N$. The integers $T$ minus these differences are bounded below. Indeed the signed reference $H^0$ of CornerScale §3 has $\sum|H-H^0|=O(1)$ by the exterior anchors in CornerScale §4.1 and the first moments, exactly as in SixGrid §2. In detail, on each arc sum the primitive difference from an exterior point with error $O(1/N)$, using the cumulative masses from both sides and the reference jump. The sum of absolute primitive differences is bounded by the first moments plus $O(1)$. A negative length tending to minus infinity would give unboundedly many short labels $-A$ in its isolated gap, contradicting (5). On a subsequence call bounded lengths links and let all other lengths tend to infinity. Neither link at zero is possible by wall avoidance. The link from site 4 to 5 would put twice its physical center within bounded steps of zero modulo the periods, also impossible. All three of these lengths are $\gg k$ for the same reasons.

Links divide the first four into chains, mirrored on the other four. Adjust centers by bounded shifts to make the linked differences exactly $Q$, keeping negation. In a full chain keep the prescribed median at $c+Q$. With reference masses $A$ at the adjusted centers $C_i$, use the signed reference primitive $f^*$ of mean zero and put
$$
 \begin{gathered}
 b(I)=f_I-f_I^*,\qquad h_I=H_I^0,\qquad
 E_I=H_I-h_I=b(I+Q)-b(I),\\
 \rho(r)=N^{-1}+\sum_{d(I)\ge r}|x_I|,\qquad
 \sum_I(|b(I)|+|E_I|)=O(1),\quad \rho(r)=O(1/r),\\
      \sup_{d\ge r+1}|b|+\operatorname{Var}_{d\ge r+1} b=O(\rho(r)).
 \end{gathered}                                                     \tag{6}
$$
These estimates follow from the same anchors, first moments and (5), counting endpoint jumps if needed. The reference is used just for testing and has binary $h_I$. Its phases have the form in NineTests §1 with $z_k=T/N$ and $S_i$ given by the cumulative lengths divided by $Ne_k$. They satisfy $S_0=0$ and $S_{-i}=-S_i$. Call $C_i,C_i-Q$ the cuts, merging coincidences.

### 2.1 Exterior estimates

Use a test (1)–(2) of NineTests with $z_k$ and uniformly bounded complexity. Write $C_I$ with group argument for the sample at $I/N$ (distinct from a center with a site subscript), $w_I$ for the cell average ending there. Summation by parts gives $N\sum C_I x_I=\sum w_I E_I$ since the test vanishes at all reference masses. Thus
$$
 \mathcal Q\Gamma+\theta\sum C_{\mathcal I I}\mathcal G(H_I)
           +\sum C_I\lambda_I/d_I
                   \le \sum w_I E_I+O(1/N).                       \tag{7}
$$
This uses $\sum C_I=N+O(1)$ and (5). For $\Omega$ a union of boundedly many intervals of total size $o(N)$ containing a radius $r+5$ about each cut, with $w_I=0$ there, we have
$$
 \begin{split}
 \theta\sum_{I\notin\Omega} C_{\mathcal I I}\mathcal G(H_I)-\sum w_I E_I
     &\ge\theta A_*\sum_{\Omega}E_I+\sum a'_I E_I-O(\rho(r)),\\
 a'_I&=(G\mathbf1_{h_I=0}-w_I)\mathbf1_{I\notin\Omega},\\
 \sum a'_I E_I&\ge-O(\rho(r)+(\log N)/N).
 \end{split}                                                       \tag{8}
$$
The $O(N^{-2})$ change in $G$ in finite test definitions is understood in $a'$ to ensure nonnegativity. On any annulus $V$ of boundedly many intervals at distance at least $r+J_0+5$ from the cuts,
$$
    \theta\sum_{I\in V} C_{\mathcal I I}\mathcal G(H_I)
        \ge\theta A_*\sum_V |E_I|-O(\rho(r)+|V|/N).                \tag{9}
$$
These are SixGrid (9)–(12) with one layer. For clarity, the sampling step for the conjugates is $z_k$, with quadratic irrational limit and error $O(N^{-2})$. Thus [MovingPeak §2](MovingPeak.md) gives discrepancies $O(1)$ for the piecewise linear continuous tests and $O(\log N)$ for the bounded-variation tests. Linearizing at $h_I$ costs $O(\rho(r))$ by (6), including mixing the continuous factor, and $\sum E_I=0$. This gives the first part of (8) and (9) using (5). The horizontal comparison paired against two nonnegative bounded weights supported in $a'>0$ gives SixGrid (12). Its wall argument applies verbatim on the single layer. At omitted rows or columns replace a comparison at physical $(i,j')$ by the ordinary one at $I+(M-j'+d'k)P$ with $d'=0$ or $1$ away from walls. Both it and its conjugate are within $O(k)$ steps and the comparison neighborhoods have bounded overlap along the omitted sets. Endpoint and variation costs are $O(\rho(r))$ by (5)–(6). The mean of $a'$ tends to $G(1-e-9Je)>0$. Thus the tent and remainder proof of SixGrid (10) gives (8), also after subtracting a small fixed multiple of a tent in a positive plateau away from the cuts. We use the refinement of that argument in §5.

## 3. Passage to the path estimate

For a chain starting at $c'$ of length $m$ use the cuts $c'+iQ$, $-1\le i\le m-1$. At offset $j$ take the fractions of the positive cluster masses strictly before that offset, denoting them in chain order by $u_{1j},\ldots,u_{mj}$. Use reflection-compatible endpoint conventions on each arc. At the cuts the successive short excesses are
$$
             A(u_{1j},u_{2j}-u_{1j},\ldots,u_{mj}-u_{m-1,j},1-u_{mj})
                                                                    \tag{10}
$$
up to $O(\rho(r'))$ per entry when the two outer arguments are at distance at least $r'+1$ from all centers. Indeed (6) telescopes across the chain and compares interior primitives to the cumulative fractions using (5). The internal long excess uses $u_{i+1,j+1}$ in place of $u_{i+1,j}$. The reflected short starts are obtained by $I\mapsto-I-Q$ with at most bounded shifts of offsets when indexing by the negative centers. Use reflected intervals for the mirror chains. The conjugate weights within a cut list at offset $j$ agree within $O(1/N)$ since $\mathcal I Q=P$. Including the mirror uses the factor
$$
                 C(y_j)+C(-y_j),\qquad y_j=T(c'+j)/N\bmod 1.
$$
In fact at reflected arguments the extra phase shift is $-1/N$. The sum of $\mathcal G$ on (10) is $-2A^2 f_j$ where $f_j$ is exactly the quadratic of NineTests (6), up to the indicated errors. At the fixed singleton use just the two cuts $-Q,0$ and the levels $z_j$ with $z_0=1/2$. Its term on the left of (7), divided by $\mathcal Q$, is
$$
                       \sum_j C(jz_k) z_j(1-z_j)                  \tag{11}
$$
to the same accuracy. All singleton terms are nonnegative to this accuracy.

First pass to a subsequence with all phases, site lengths and levels at fixed offsets converging. In the limiting lists a break may be taken wherever $y_j$ is outside closed high, by the ordinary horizontal comparison of (5), since the conjugate long excess is then $o(1)$. Allow also a break at an endpoint if the conjugate stays at a distance tending to infinity in steps from all cuts and is on the low side. Concretely pass to a further subsequence, at every fixed $j$, according as the distance to each cut stays bounded or tends to infinity, and fix the side of each cut. Allow a link only at high starts or at bounded distance from a cut. This convention permits blocks of size at most four for any contributing chain. Indeed two successive high links, including starts within bounded distance of high, require the intermediate point within bounded steps of a site, by the low length bound in NineTests §2. The physical conjugate of a chain of length $m\ge2$ changes just the vertical sign, up to bounded steps. It cannot approach that chain or its mirror at bounded step distance, or the fixed site. Of the other $4-m$ mirror pairs at most one member per pair can occur as such an intermediate site, by wall avoidance. The intermediate sites in a run of four links are distinct by irrationality. Three such intermediate sites are therefore impossible. This argument allows different moving chains to have physically close conjugates.

For any fixed limiting test, (7)–(11) give the lower bound $\lim\Gamma$ on the sum of (6) of NineTests over the limiting paths, still with the negative of (11) on the right. Here we may take a limit of $\Gamma$ by (5). To justify infinite lists take fixed radii $R$ about the cuts, then send $R\to\infty$ after the grid limit. Distinct cuts diverge in steps, so the outer arguments in (10) tend away from all centers. The sum of $E$ inside these intervals telescopes to them and is $o(1)$ for fixed $R$. The transport and buffer in NineTests §1 cost $o(1)$, with the complexity of the **fixed** test, and the remaining exterior error is $O(1/R)$. The limiting series of absolute factors converge by the bounded first moments and (10). Each column has limits zero and one at the two ends. Thus the minimizing estimates of NineTests apply by truncation, using the test for each truncation in the full limiting inequality and the absolute tails with uniformly bounded coefficients. Equivalently the threshold proof of NineLoads applies on the infinite list, since both threshold indices are almost surely finite. This order of limits requires no discrepancy constant uniform in an unbounded number of test pieces.

By (1) and NineTests (7) we must have a full chain of four and equality in that estimate. In particular $\lim\Gamma=D_0$. The full chain gives (8) of NineTests with
$$
         t=(T-c)/(Ne_k)\in[0,1/2],\qquad d=\min(t,1/2-t)
$$
using an appropriate lift. Thus $d=o(1)$, and (2) holds with $q=Ne_k d\gg k$ for now. The lower bound follows from the three lengths bounded below in §2, including $Ne_k(1-2t)$ at the opposite seam. The two cases have different parities of $2q$ since $9T-7N$ is odd.

## 4. Quantitative localization

In the full chain all distinct cuts are at least $100\alpha_0 k$ apart in index distance for some fixed sufficiently small $\alpha_0>0$. For any bounded offset, the moving conjugate is also separated by at least $100\alpha_0 k$ from all sites and their boundedly many translates by $Q$ used here, because its physical position changes exactly one sign. Decrease $\alpha_0$ for these statements. Put
$$
                 \rho_*=\rho(\alpha_0 k)=O(1/k).
$$
For fixed radii the error in (10) and the break conditions is $O(\rho_*)$. Now use the actual finite high intervals, so each block has size at most two. Two consecutive high steps would require a site as an intermediate point. The median gives $v_0\le1/2\le v_1$ on the second column. The first qualitative limit above gives the equality structure in NineTests §§3–4. In particular the three selected blocks have bounded indices. This holds on every large fixed truncation: in the limiting lists the same middle jumps occur there and the outside levels are zero on the left and one on the right. One may choose maximizing entries in each block after extraction, retaining the same choices on every larger truncation.

Let $\mathcal C_R$ denote the union of cut intervals of radius $R$, with reflected intervals on the mirror chain. Fix $j_0>20$ sufficiently large that (11) over $1\le j\le j_0$ dominates a constant times the positive mass in the fixed cluster from offset $j_0$ on. Indeed $z_j\ge1/2$ there, and some $C(jz_k)$ in that list is uniformly positive by the unit mean, bounded slopes and density of the rotation. Reflection handles the other side. Set $\rho_0=\rho(j_0+10)$, also controlling the negative masses by (5).

Take large fixed radii $R_0>2j_0+2J_0+100$ and $p_0>10R_0$. Use (7)–(8) with $\Omega=\mathcal C_{p_0}$ and (9) down to $\mathcal C_R$ with $R=R_0$ or $p_0$, using $r=R/2$ for (9). For each core take the test in NineTests (12), with the first refinement in §4.1. Write $p_*(R)$ for the exceptional trajectory probability in that estimate. Its error is $O(R\rho_*)$, with bounded test complexity independent of both radii. Buffering costs $O(p_0/N)$ in the core by (5). The sum of $E$ over $\Omega$ is $O(p_0\rho_*)$ by telescoping. The tails in NineTests (12) and (11) here control $\rho_0$ by the full cumulative levels. Since $Ge_k(D_k-2d)=D_0-2Gq/N+O(N^{-2})$ with the finite constants of NineTests, we obtain
$$
 \gamma+c_1\Big(\rho_0+p_*(R)+
        \sum_{\mathcal C_{p_0}\setminus\mathcal C_R}|E_I|
                    +\sum C_I\lambda_I\Big)
       \le C\big(\rho(R/2)+p_0\rho_*+(\log N)/N\big).               \tag{12}
$$
Here $c_1>0$, and constants are independent of the large fixed radii on the limiting subsequence. The slack term uses the actual buffered test in each application. If using the second refinement in NineTests §4.1 under its hypotheses the same bound holds and one can also keep a fixed fraction of (11) on the left.

As in SixGrid (16), we have
$$
   p_0\rho(p_0/2)\le C\left(
      \sum_{\mathcal C_{p_0}\setminus\mathcal C_{R_0}}|E_I|+p_0\rho_*\right).  \tag{13}
$$
For every center, on each side take absolute offsets between $p_0/4$ and $p_0/3$. Telescope $b$ along $Q$ to the first argument beyond its chain. This costs at most four differences per offset on the annulus, with bounded multiplicities. The outer argument costs $O(\rho_*)$. The initial absolute primitive dominates the mass beyond $p_0/2$ on that side up to $O(1/N)$ by the anchor and (5). Summing proves (13). Add (12) at $R=p_0$ to a sufficiently large constant divided by $p_0$ times (12) at $R_0$. Use (13) and $\rho(R_0/2)\le\rho_0$ to absorb the errors for sufficiently large fixed $p_0$. Thus
$$
               \gamma+c_2\rho_0\le C(\rho_*+(\log N)/N).           \tag{14}
$$
In particular $q=O(k)$ and $\rho_0=O(1/k)$.

To improve $\rho_*$ enlarge $\Omega$ as follows, using radii $10q$ and rounding centers to the nearest index with a common rounding on each consecutive string.
* In case 0 take the intervals centered at $iQ$, $-5\le i\le4$.
* In case 1 take $-Q,0$ and $iQ-Ne_k/2$, $0\le i\le8$.

All limiting phases within each display are distinct, including the endpoints just after the strings, by irrationality. The new intervals contain $\mathcal C_{R_0}$ and their sum of $E$ telescopes to intervals a fixed phase distance from all sites. In case 1 the moving sites have offsets $q$ for $1\le i\le4$ and $-q$ for $5\le i\le8$ relative to the second string, modulo $N$. In case 0 the offsets on the sites in order are $q,0,-q$ on the three chains. Thus the sum is $O(q/N)$ and the whole union lies within $12q$ of the cuts. Use the larger buffer and repeat the argument of (12) with $R=R_0$. By (1), (9) and the cost $O(q/N)$ of the buffer,
$$
              \sum_{\Omega\setminus\mathcal C_{R_0}}|E_I|=O(1/k).  \tag{15}
$$
Repeat the telescope from every site at absolute offsets between $\alpha_0 k/2$ and $3\alpha_0 k/4$ all the way to the outer end of its string. All comparisons are in this annulus, since the changes in the offsets across the chains are much greater than $\alpha_0 k$, and multiplicities are bounded. This gives $k\rho_*=O(1/k+k/N)$, hence
$$
              \rho_*=O(1/N),\qquad\gamma\le O((\log N)/N).          \tag{16}
$$
The same telescope at all absolute offsets from $2R_0+10$ to $\alpha_0 k$ gives sum of absolute primitive errors $O(1/k)$ there by (15) and the exterior endpoint cost $O(k/N)$. Beyond $\alpha_0 k$ the supremum and variation of $b$ are $O(1/N)$ by (6), (16).

## 5. The sharp bound and the fixed corner

It suffices for (3) to consider $\gamma\ge0$. Then $\rho_0=O((\log N)/N)$ by (14), (16), and (12) gives $\sum C_I\lambda_I=O((\log N)/N)$ on each of the two fixed-radius tests. We check the application of the one-sided argument of SixGrid §5.1. Each test has a low interval of fixed positive length, away from all sites and inverse translates, where $C$ and $G-w$ have positive lower bounds by NineTests §4.1. On this interval take nonnegative piecewise linear tents $P_1$ of integral one with bounded slopes. We have
$$
                 -O(1/N)\le\sum P_1 E\le O((\log N)/N).
$$
The lower bound follows by using the tent twice in SixGrid (12) away from all cuts and mixing with bounded discrepancy. The upper follows by keeping a small multiple of the tent in (8) and using (12) here.

Remove the bounded number of arguments whose conjugates are within $2j_0+30$ steps of any cut and keep a subinterval of length bounded below. The negative variation of $E$ there is $O((\log N)/N^2)$. Indeed $E_{I+P}-E_I=x_{I+Q}-x_I$. Subtract the diagonal equations in (5) and retain the favorable slack at $I+Q$. At $I$ charge the slack by (12). The conjugate penalty arguments are consecutive along $P$, with summed absolute difference $O(\rho_0)$ by $H_{I+P}-H_I=x_{I+Q}-x_I$. The $d_I$ errors cost $O(1/N)$ before dividing by $N$ by (6) away from the cuts. This gives the asserted bound. Using a tent on each side of an inner interval now gives $\sup|E|+\operatorname{Var} E=O((\log N)/N^2)$ on it.

Consequently (8) holds without the logarithm for each of these tests. As in SixGrid §5.1 take a piecewise linear minorant of $a'$ by tapering on short fixed widths at the ends of its constant pieces. Pair the remainder of small mean with a tent of mean one on the inner interval in the exterior horizontal comparison. Mixing the tent costs $O(\rho(r))$ and mixing the remainder against the tent times $E$ costs $O((\log N)^2/N^2)$ by the improved variation. Pair the minorant less the remainder mean times the tent with itself, choosing the widths small enough for nonnegativity and positive mean. Its continuous sampling costs $O(\rho(r))$. Thus (12) loses the logarithm and repeating (13)–(14) with (16) proves (3).

Finally take $\gamma\ge-C_1/N$ and a limiting phase outside the finite exceptional set of NineTests §4.1. The moving masses have the stated form by that section, reading the levels strictly before each offset. It remains to control the fixed mass, even if some of its conjugate coefficients tend to zero. By (14) and (16) we have $\rho_0=O((\log N)/N)$. Apply (12) with the second refinement (14) of NineTests, keeping half of (11). The unbuffered coefficient at $j=1$ is at least $Ge\min(\beta,t)\gg k^{-1}$, since $Ne_k t\gg k$ in both cases. Buffering at fixed radii costs $O(1/N)$. Thus $z_1(1-z_1)=O((\log k)/k)$, and $z_1\ge1/2$ implies $1-z_1=o(1)$. Reflection gives the equal split in (4) to $o(1)$ in total absolute mass on that arc. The proof does not require a positive limiting coefficient at $j=1$. $\square$
