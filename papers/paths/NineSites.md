# A fourth square-root count and the second orbit with parameter 47

**Theorem.** Put $s=\sqrt3$ and
$$
        M+sk=(1+4s)(2+s)^j,\qquad n=(M+1)(k+1)/2 .
$$
For a constant $c>0$ and every sufficiently large integer $j$, at least $c\sqrt n$ different interior spacings satisfy
$$
                             F_n(t)-F_n(t+)>c/\sqrt n .            \tag{1}
$$
They occur in a window of width $\Theta(k^{-8})$. In that window the largest jump is $\Theta(1/k)$ and the total of the jumps is bounded below by a positive constant.

This is a new population orbit, separate from the parameter 47 sequence starting at $-1+4s$. See [SevenOrbits](SevenOrbits.md) for the distribution consequence. Here we prove the score and jump assertions, using [NineGrid](NineGrid.md) for **all** competitors and [NineBuild](NineBuild.md) for constructions. The separation bound uses [NineTests](NineTests.md) and the integer proof in [NineLoads](NineLoads.md).

## 1. Two families of scores

Use the notation and the two cases $i=0,1$ of NineGrid. Put
$$
 H(b)=-c_{47} A_*[8\Phi(b/s,b)+\Phi(0,0)],\qquad
                    M_0(b)=\max_{0\le x\le b} H(x).
$$
Let $G_{i,k}(q)$ be the linearized gain for the masses of NineGrid (4) with its choice (2) for $c$. Use the signed primitive of these masses even if they are not feasible at the spacing of interest. Precisely take
$$
        G_{i,k}(q)=\frac{nB}{4\ell}\sum_I\Psi_I f_I^0
$$
with the force of [SixSites §1](SixSites.md), including doubled tangential terms at a single wall. The fixed mass is at $-P,0$, with equal halves. Uniformly for $0\le q\le Ck$ on the two respective lattices,
$$
 \begin{split}
   G_{i,k}(q)&=H(q/k)+o(1),\qquad
                |G_{i,k}(q+1)-G_{i,k}(q)|=O(1/k),\\
 k\big(G_{i,k}(q+1)-G_{i,k}(q)\big)&=H'(q/k)+o(1)
                         \quad\text{on compact intervals off walls}.
 \end{split}                                                       \tag{2}
$$
Here off walls means neither $b/s$ nor $b$ is integral. To check these statements, the linear formula of [CornerScale (8)](CornerScale.md) uses only bounded primitives, bounded variation, the reflected extension and zero wall normals in this application. The first four moving positions in case 0 agree modulo unit periods with $(-q/M,-q/k)$ up to $O(1/k)$. In case 1 they agree with $(q/M,q/k)$ to the same accuracy, since $T\equiv\pm1$ modulo the doubled grid bounds and $Ne_k/2=(9T-7N)/2$. The four mirror positions reverse both signs. The function $\Phi$ is periodic with period one in each coordinate and invariant under simultaneous sign reversal, proving the first limit.

In case 0 increasing $q$ shifts the first four masses one step earlier, and the reflected masses later. In case 1 the changes reverse. The primitive changes on just the eight steps, with opposite constant increments $A,-A$ at reflected arguments. Off walls the force converges uniformly to $\psi=2\partial_x\mathcal U+(2/s)\partial_y\mathcal U$ for the reflected mean distance potential. By [InfiniteJumps (7)](../square/InfiniteJumps.md) the limit of the scaled difference in either case is $-8c_{47}A_*\psi(b/s,b)/(s/2)=H'(b)$. Uniform boundedness gives the other estimate in (2). This proof does not require $G_{0,k}$ and $G_{1,k}$ to agree through order $1/k$.

### Actual scores

For all competitors of NineGrid (1) and for the constructions of NineBuild we have
$$
                    S-S(X)=G_{i,k}(q)+O(1/k).                    \tag{3}
$$
Indeed the sum of absolute primitive differences is bounded by NineGrid (6) and bounded center shifts, or by NineBuild for the lower bound. The total wall retreat in enlarged coordinates is $O(B)$ from the general matching estimates. The resulting linear errors are $O(1/k)$, with Taylor errors $O(k^{-2})$ by the inverse-distance sum of InfiniteJumps §2.

For optimizers satisfying also $\gamma\ge-C_1/N$, when $q/k$ stays on a compact interval off walls and the limiting phase avoids the finite exceptions of NineGrid, the sharper form is
$$
 \limsup\left[k\,|S-S(X)-G_{i,k}(q)|-\omega_i|H'(q/k)|\right]\le0,
       \qquad \omega_0=(1-1/\sqrt2)/4,\qquad \omega_1=0 .           \tag{4}
$$
Here are details about the walls and the potentially split mass. As in [FiveSites §2](FiveSites.md), the corner at the fixed site is at its original position for an optimizer. Its only potentially tight pairs are the diagonal into the square and the first horizontal pair. Returning the point to the origin increases the diagonal length if any retreat was positive. For the horizontal pair the other point on the bottom wall has restored horizontal coordinate $u+(B/v)Y_0$. We have $H_0=A/2+O(\rho_*)$ by the singleton formula of NineGrid, and $x_Q=O(\rho_*)$ by the separation of the cuts. Thus the horizontal coordinate exceeds the required enlarged spacing $u+O(B/N^2)$. All other pairs have fixed margin. The total score strictly improves for nonzero retreat since the two inward coordinate components of the average direction to the other points are bounded below throughout the move, by convergence to the uniform square. This proves the claim.

All wall-incident reflected diagonals apart from these corner diagonals have starting indices at distance $\gg k$ from the mass centers. The moving positions avoid walls, and near zero only $-P,0$ can give such a start. Their exclusion leaves total absolute mass $O(1/k)$ at the remaining wall starts. Summing the diagonal excesses in NineGrid (5) bounds the remaining total retreat by $O(B/k)$ since restoration increases squared length by at least a fixed multiple of each retreat, and the summed absolute penalties and spacing term cost $O(1/N)$ after division by $N$. This makes the wall score error $O(k^{-2})$.

The primitive difference beyond $\alpha_0 k$ in NineGrid §4 has supremum and variation $O(1/N)$, so it costs $o(1)$ in the unscaled force sum by the uniform segment cancellation in SixSites §1. That cancellation applies on a single circle by the same character estimate with step $(1/M,1/k)$. Between fixed offsets and $\alpha_0 k$ use the $O(1/k)$ absolute sum following NineGrid (16). The change of the reference by bounded transfers has, off their bounded strings, at most a common constant $O(1/N)$. At bounded offsets the fixed masses have error $o(1)$ by NineGrid §5. On the moving arcs the only possible change at leading order is a fraction at most $1-1/\sqrt2$ of a single one-step transfer and its reflection, in case 0 only. A complete such transfer costs $|H'(q/k)|/4+o(1)$ after multiplying the gain by $k$, by the computation of (2). This proves (4).

## 2. A common window

Choose $s_0$ as in NineGrid with $H(0)<s_0<S_{\max}$. There is a compact interval $[b_-,b_+]$ of positive length with $b_->0$ on which $H=M_0>s_0$, $H'>0$, and the running maximum is attained uniquely at the right endpoint of each $[0,b]$. Require these properties on a slightly larger interval off walls. Indeed $\sup H=S_{\max}$ by density of the irrational line. On a compact segment reaching above $s_0$, take an intermediate value avoiding the finitely many wall values there and the measure-zero image of the critical points off walls. Its first crossing has positive derivative. Just to the right gives the asserted interval.

Use the decreasing unit-square spacing $\sigma_k(b)$ defined by
$$
                    \Gamma(\sigma_k(b))=D_0-2Gbk/N .
$$
Its image has length $\Theta(k^{-8})$ by the definition of $\Gamma$, and is contained in $(0,T_n)$ by the strict limiting level margin. Write $q_i(b)$ for the largest admissible integer or half integer at most $bk$, respectively. Then uniformly in this window
$$
     F_n(\sigma_k(b))-S(X)=\max_{i=0,1}G_{i,k}(q_i(b))+O(1/k)
                                    \ \longrightarrow\ H(b).       \tag{5}
$$
For the lower bound, in **each** family decrease $q_i(b)$ by a sufficiently large bounded number of steps to ensure the angle condition and absorb the $O(1/N)$ spacing error of NineBuild (1). Use (2) and (3). In particular every actual optimizer has gain above $s_0$. Apply NineGrid to its actual separation, at least the one prescribed. By (3) of that note $q\le bk+O(1)$. Compactness, (2)–(3) here and uniqueness of the running maximum imply $q/k=b+o(1)$. On the larger interval the scaled first differences are bounded below by a fixed positive constant. Comparing with the **same family's** lower bound forces $q\ge bk-O(1)$. Thus (5) holds, and $\gamma\ge-C_1/N$ for the optimizer at its actual separation. In particular any single jump in the window, including endpoint losses measured from within, costs $O(1/k)$ since both arrays in (5) have this bound on first differences.

## 3. Missing scores

Let $V=H(b_+)-H(b_-)>0$. The range of the left side of (5) has measure satisfying
$$
                  \limsup |\operatorname{range}|\le 2\omega_0 V.   \tag{6}
$$
In fact every optimizing index lies between $b_- k-O(1)$ and $b_+ k+O(1)$. In each family the phase $\operatorname{phase}(\mathcal I c)$ advances by $\mp T/N$ with $q$, so only $O(\epsilon k)+o(k)$ of these indices are within $\epsilon$ of the finite exceptional set, by the irrational limit and geometric sums. For them take the intervals of radius $C/k$ in (3). On the complementary compact set (4) applies uniformly by the subsequence criterion. Each index there uses a single interval centered at $G_{i,k}(q)$ of radius
$$
                         \omega_i H'(q/k)/k+o(1/k).
$$
Sum over the two lists, use the Riemann sum for $H'$ and then send $\epsilon$ to zero. This proves (6). The half-integer list contributes no main term.

By compactness $F_n$ is left continuous in spacing. The measure of the range of a monotone function equals its total variation less its jump sizes, ignoring endpoints of the missing intervals. Thus the interior true jumps carry limiting lower mass at least
$$
                     (1-2\omega_0)V>0 .
$$
This estimate permits a continuous decrease on the same very short interval. To count jumps of substantial size, fix a small exceptional radius and enlarge the other intervals by a small fixed multiple of $1/k$. Their total length stays below $V$ by a fixed margin. The complement of the $O(k)$ covering intervals in the score span has $O(k)$ components. Discarding those of length at most $\epsilon'/k$ for sufficiently small fixed $\epsilon'>0$ leaves a positive total length. Each remaining open component lies in a jump gap up to endpoints. Every single gap has length $O(1/k)$ by (5), so a constant times $k$ distinct gaps of size at least $\epsilon'/k$ are required, apart from at most two endpoint losses. This proves (1) since $n\sim(s/2)k^2$. $\square$
