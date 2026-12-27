# Strict improvement forces a bounded link on coupled circles

The finite reference spacing of [CornerScale §3](CornerScale.md) comes from a binary window problem. Two points need care. The argument works at the **top** of that problem as well as at drops of its limiting value function. Also, on an arbitrary fixed number of circles, a strict improvement by an arbitrarily small amount forces two successive masses to be within a bounded number of diagonal steps after translation. The three-site and four-site applications are in [NineOrbits](NineOrbits.md).

## 1. Hypotheses and conclusion

Use the full population and the indexing group of [CycleGrids §§1–2](CycleGrids.md), with $g$ fixed, $D=g^2d>0$, $P=(0,1)$, $Q=(1,T)$, $Z_d=P+Q$, and $\mathcal I$ interchanging $P,Q$. Write $\widehat I=(a,b/N)$ for the phase of $I=(a,b)$ and $T_\infty=(1,z/g)$ for the limit of $\widehat Q$. Take any step $(h,p)$ of [WindowOrder (1)](WindowOrder.md), with
$$
 \delta=hz-p,\quad L=c-qz,\quad 2\theta L>1,\quad
 A_*=\frac{g}{\delta},\quad H=gh,\quad r_*=hA_*,\quad
 m_h=\theta(A_*-1)-r_* .
$$
The letter $H$ without an index counts sites. Let $u,A,\xi$ be the solution of [CornerScale (6)](CornerScale.md) with these $h,p$. Existence and the asymptotic formula $N(u-1)/B\to m_h$ there use only $\delta>0$. Use the restored arrays of (7) there, in particular
$$
 x_I=\nabla_P f_I+hA/N,\qquad H_I=\nabla_Q f_I+A e_T,\qquad
 Y_I=H_I+x_{I+Q},\qquad G(y)=y(A-y),
$$
where $\nabla_R f_I=f_{I+R}-f_I$. These formulas include wall retreats through the necessary inequalities of that note.

**Theorem.** Let the actual minimum separation in the enlarged square satisfy
$$
            \operatorname{sep}^2=u^2+2B\Delta/N,\qquad \Delta\ge0 .
$$
Suppose the limiting mass in the global reduction is $r_*$ per layer. Then the limiting parameter is $m_h$, with $H$ equal sites of weight $A_*$ in a single successor cycle. Denote the medians from CornerScale by $C_i=(a_i,c_i)$ in successor order and lift $c_{i+1}-c_i$ near $N(z/g-s_i)$, where $s_i$ is the high length at site $i$. After extraction,
$$
 \begin{split}
 &N\Delta+\sum_I |G(H_I)|+N\sum_I x_I^-=O(1),\\
 &\sum_{I\in B_i}x_I=A+O(1/N),\qquad
    \sum_i\sum_{I\in B_i}|b_I-c_i|_N |x_I|=O(1),\\
 &d_i=T-(c_{i+1}-c_i)\ge-O(1).
 \end{split}                                                       \tag{1}
$$
Here $B_i$ are nearest-site arcs, and $|\,\cdot\,|_N$ denotes circular distance. If $\Delta>0$ at every member, then also
$$
                    \min_i |d_i|=O(1).                             \tag{2}
$$
The latter statement is a constraint on **actual positions**. A limiting equality $s_i=0$ alone would allow $d_i$ to diverge.

**Proof of (1).** The full-turn bound [CycleWindows (5)](CycleWindows.md) and the endpoint value in WindowOrder give $\mu\le m_h$ at $r_*$. Thus equality holds and $\Delta\to0$. Equality forces a binary full-turn window on each layer and at most one positive summand per full turn. The arguments of CornerScale §2 give its (4)–(5), including the cycle, the low lengths at least $L$, and reflection reversing the cycle. For $h=1$ one uses the single-atom case of the same argument. None of these implications requires an interior limit drop. CornerScale §4 uses these facts, (7) there, and $2\theta L>1$. Its (9) gives the first two lines of (1).

For the last line collapse the masses to $A$ at the medians and use the signed intervals of CornerScale §3. In a fixed neighborhood of the cut at site $i$ the interval of negative length, if any, gives $-A$ on $|d_i|$ starts. The other intervals stay clear of this cut by the low length bound. The summed absolute change of the short labels is bounded. Indeed, on each layer the primitive of the difference of masses has oscillation $O(1/N)$ away from fixed neighborhoods of the sites, and its sum of absolute deviations from a suitable constant is $O(1)$ by the moment and mass bounds. The constants for the $g$ layers can be controlled using the anchors of CornerScale §4.1. More explicitly the error relative to the rounded reference in that proof is $O(1/N)$ at each anchor. Moving the rounded centers to the medians changes the primitive only inside the site neighborhoods, up to a common constant. For a move by one step subtract $A$ at the traversed primitive index for a forward move and add $A$ for a backward move. The resulting $Q$ difference is exactly the change of the two signed intervals. Thus the sum of absolute short-label errors is $O(1)$. Since $G(-A)=-2A^2$ and $G$ is uniformly Lipschitz on the bounded range, the last assertion follows.

## 2. Normalization without a mesh term

For (2), suppose to the contrary after extraction that all $d_i\to+\infty$. We need to keep the scale of a possibly very small $\Delta$. Use a reflection-symmetric reference $f^0$ in CornerScale §4.1. For example average the signed-interval construction for centers nearest the limiting sites with its mass reflection, of centers $-I-P$. This gives an odd mean-zero primitive. Away from fixed neighborhoods of the sites and cuts the mass and short labels are exactly those used in that proof. Set $\varphi=f-f^0$, use site arcs $\mathcal U_i$ as there, $\mathcal U=\bigcup_i\mathcal U_i$, and take the same anchors, one per gap. Use the positive number
$$
 e=\Delta+\frac1{gN}\sum_I G(H_I)^-
     +\sum_{\widehat I\notin\mathcal U}|x_I|
     +\sum_i\left|\sum_{\widehat I\in\mathcal U_i}x_I-A\right|
     +\max_{\rm anchors}|\varphi_I|.
$$
It tends to zero, by (1) and convergence off the sites. The exact diagonal inequality gives
$$
       \sum_I x_I^-=O(e),\qquad
       \sum_{\widehat{\mathcal I I}\notin\mathcal U}|G(H_I)|=O(Ne).
                                                                    \tag{3}
$$
For the second estimate use the exterior mass at $\mathcal I I$ to bound the positive part. The compact exterior estimates of CornerScale §4.1 hold with $e$ throughout. In the proof of each tail bound there, choose the sample with $\widehat{\mathcal I I}$ outside $\mathcal U$, using joint equidistribution in CycleGrids and (3). Such samples occupy a fixed positive fraction of the prescribed interval. The iteration around the successor cycle then bounds all tails at any fixed positive radius by $O_{\rm radius}(e)$. The proof of CornerScale (10) gives
$$
 H_I\le A+Ce,\qquad
 H_I^-\le Ce+C\sum_{j=0}^{J_0}(|x_{I+jP}|+|x_{I+Q+jP}|).          \tag{4}
$$
In particular no $1/N$ error is charged for a horizontal test. At a conjugate low sample the long label is $O(e)$ and the negative quadratic error from the starting label itself can be absorbed.

We claim that, with $\mathcal D$ the cuts of CornerScale,
$$
 \lim_{\eta\downarrow0}\limsup
    \frac1{Ne}\sum_{\operatorname{dist}(\widehat I,\mathcal D)<\eta}
                          G(H_I)^-=0                              \tag{5}
$$
is impossible. Here is the argument to avoid imposing a lower bound on $Ne$. On compact subsets of the gaps, $\varphi/e$ is bounded in supremum and variation. Extract a local integral limit $v$ there, odd because the references are odd. Off the cuts the normalized errors in $H,Y$ tend locally in integral norm to $U=v(\cdot+T_\infty)-v$, and $G(H)/e$ to $A_*(2\mathbf1_{\rm low}-1)U$. This uses the same translations of step functions as CornerScale §4.2. Now $U$ is integrable by (3), since testing on compact subintervals off the cuts with conjugate phase outside $\mathcal U$ retains a factor $1-|\mathcal U|$ in the integral of the absolute value. Here $|\cdot|$ denotes Haar probability. Joint equidistribution applies to these products by first approximating the integral limit by continuous functions, using the permutation of grid indices to control the error.

By the same product argument on compact low intervals, $U\ge0$ almost everywhere on low, using the second inequality of CornerScale (7). The wall fraction tends to zero and the quadratic errors divided by $e$ vanish on such products. Also $\langle U\rangle=0$ by clipping $v$ and then using domination by $|U|$. Test the diagonal inequality with nonnegative continuous functions supported inside the gaps after division by $e$. On conjugate phases off fixed cut neighborhoods the product argument applies, and inside these neighborhoods we may discard all positive penalties. Assuming (5) and letting the neighborhoods shrink gives, on each gap,
$$
        \partial_t v\ge\beta\,dt,\qquad
        \beta=\lim\Delta/e+2\theta A_*\langle\mathbf1_{\rm low}U\rangle .
$$
Take a further subsequence for the indicated limit. The factor $1+O(1/N)$ multiplying the masses has vanishing error by the compact exterior bound.

The clipped integration by parts of CornerScale §4.3 now gives $\beta\le (A_*/L)\langle\mathbf1_{\rm low}U\rangle$. Since $2\theta L>1$, the right side and $\lim\Delta/e$ vanish. The monotonicity and cycle argument there gives $v=0$ almost everywhere, using oddness. By (5) and local integral convergence, $\sum G(H_I)^-=o(Ne)$, so $\sum x_I^-=o(e)$. On compact subsets of gaps the derivative convergence and this negative bound give absolute mass $o(e)$ and uniform primitive error $o(e)$. In particular this holds at the anchors and at both ends of each site arc, making every summand defining $e$ negligible compared with $e$. This proves the claim.

## 3. Retaining the small factor in the tails

On each site arc normalize the positive mass to $A$ and let $F(I)$ be the cumulative just before $I$ there, and zero elsewhere. The total absolute mass change is $O(e)$, and $\varphi_I=F(I)+O(e)$ modulo $A$, except possibly between the two rounded indices of a split reference. For the following estimate use one of the two unsymmetrized rounded references in place of their average. This is legitimate modulo a **common** additive constant, by the single-step change described in §1. Its short labels are integral in units of $A$. Thus everywhere
$$
       \operatorname{dist}(F(I+Q)-F(I)-H_I,A\mathbb Z)=O(e).
$$
Choose the site arcs small enough that each $Q$ orbit exits within $H$ steps. For $\widehat{\mathcal I I}$ outside the doubled site arcs, the conjugates of these starts stay off $\mathcal U$ since $\mathcal I Q=P$. Sum to the first exit using $\operatorname{dist}(H_I,A\mathbb Z)\le2|G(H_I)|/A$, then sum over such $I$. By (3) the sum of $\operatorname{dist}(F(I),A\mathbb Z)$ on these samples is $O(Ne)$. The samples have bounded gaps along $P$, by the irrational rotation in $Q$ steps. Comparing the left tail with the next sample on the same side of the median, and the right tail with the preceding one, gives for a fixed $J$
$$
        \sum_i\sum_{\widehat I\in\mathcal U_i}
             (|b_I-c_i|_N-J)_+ |x_I|\le CNe.                       \tag{6}
$$
Here we may and do choose medians inside the small site arcs. These can be used also in (1) by its proof. Changing between median choices costs a bounded number of steps by the moment bound and positive limiting cluster mass. Each sample in the tail comparison is used only a bounded number of times.

Finally consider a cut with $s_i=0$. Use lifted coordinates in that layer and put $d=d_i\to\infty$. The increasing transition is centered at $c_{i+1}-T=c_i-d$ and the decreasing one at $c_i$. Locally $H_I$ is the cumulative at the translated endpoint minus that at the starting endpoint, up to $O(e)$. This follows by starting on the low interval before both and summing $x_{I+Q}-x_I$. Within $\sqrt d$ steps of the first center the second cumulative is $O(Ne/d)$ by (6). Within $\sqrt d$ steps of the second center the first is $A-O(Ne/d)$. Hence the total negative part on these two strings is $O(\sqrt d\,e+Ne/\sqrt d)=o(Ne)$. Elsewhere in a radius-$\eta$ neighborhood the second term of (4) sums to $O(Ne/\sqrt d)$ by (6), and the first costs $O((N\eta+1)e)$. At isolated cuts $H_I^-=O(e)$ by the single transition and the compact exterior estimates. The upper excess over $A$ is already bounded by (4). These estimates imply (5), a contradiction. This proves (2). $\square$
