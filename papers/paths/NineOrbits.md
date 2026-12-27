# Two genuine jumps near the packing endpoints of two different populations

## 结论

新增两条点数数列。令 $s=\sqrt3,\lambda=2+s$，取
$$
 M+sk=(1+3s)\lambda^j\quad\text{或}\quad
 M+sk=(2+4s)\lambda^j,\qquad
 n=\left\lceil (M+1)(k+1)/2\right\rceil.
$$
对每条数列的每个充分大项，最大可行间距 $T_n$ 左边距离为 $\Theta(k^{-7})$ 的一个显式间距处有真跳。第一条的跳幅最终超过 $4.34$，第二条超过 $10.58$。两条数列的这两个真跳在缩放极限中都与可行区间的右端点合并。仅凭极限中的内部跳点检测不到它们。

加上[此前七条数列](SevenOrbits.md)，每个充分大的开区间 $(X,1.63722X)$ 内都能找到有真跳的点数。这些点数的总数下界提高到 $9\log X/\log(7+4\sqrt3)-O(1)$。仍未知有跳整数是否有自然密度、密度是否为零，以及无跳整数是否有无穷多个。

## 1. The levels

Take the two orbits above, with the notation of [StrictLinks](StrictLinks.md), and use the following rows. The first two columns give the primitive seed.
$$
 \begin{array}{cc|cc|c|ccc|c}
 x&y&g&D&z&h&p&H&A_*\\\hline
 1&3&1&26&(17+s)/26&3&2&3&1+3s\\
 1&2&2&44&(5+s)/11&2&1&4&2+4s
 \end{array}
$$
The level $t^0=u/\ell$ is specified by [CornerScale (6)](CornerScale.md). Write $X$ for the complete square grid, $P_*=-\min\Phi$, $\Phi_0=\Phi(0,0)$, $c_D=Ds/128$.

**Theorem.** On either orbit, for all sufficiently large $j$,
$$
      T_n-t^0=\Theta(k^{-7}),\qquad F_n(t^0)>F_n(t^0+).
$$
More precisely
$$
 \begin{split}
   F_n(t^0)-S(X)&\longrightarrow c_D A_*(2P_*-(H-2)\Phi_0),\\
   F_n(t^0+)-S(X)&\longrightarrow -c_D A_* H\Phi_0,\\
   F_n(t^0)-F_n(t^0+)&\longrightarrow 2c_D A_*(P_*+\Phi_0).
 \end{split}                                                       \tag{1}
$$
In the second line the same limit holds for the gain of **any** sequence of configurations of strictly greater separation, up to and including packing maximizers.

**Proof.** The values of $z$ follow by taking $v_0=1,\ell_0=0$ in [AllLevels §1](AllLevels.md). In both cases $q=c=1$, $L=1-z$, $\delta=1-hL$. We have $L/\delta=s$, $\theta L>1$ and $\theta(L-\delta)<1$, where $\theta=D/(4sg)$. In particular $(h,p)$ is the last step with this upper fraction in [WindowOrder (1)](WindowOrder.md). Its endpoint gives the unique maximum mass choice for the separation problem, as follows.

For a square competitor with separation at least $t^0$, take the global limit of [CycleGrids](CycleGrids.md), after symmetry and extraction. Its parameter is at least $m_h=\theta(A_*-1)-hA_*$. On each layer the full-turn window of [CycleWindows §2](CycleWindows.md) has mean one and is bounded above by both
$$
                  1+L r/g,\qquad 1+h+(L-\delta)r/g .
$$
Here $r$ is the mass per layer. The first bound uses the total mass, and the second follows by adjoining $h$ more consecutive windows. Their sum with the first is bounded using $(1+h)z=p+1-(L-\delta)$, with the others nonnegative. Explicitly the sum is at most $1+h+(L-\delta)r/g$ since at most $p+1$ whole masses can be counted. The nonnegative cross terms in CycleWindows (5) now give
$$
 \mu\le \theta(g-1)+(\theta L-1)r,\qquad
 \mu\le \theta(g(1+h)-1)+(\theta(L-\delta)-1)r .
$$
These lines meet at $r=hA_*$ with value $m_h$, and have strictly opposite slopes. This forces $r=hA_*$ and $\mu=m_h$. In particular every such competitor is covered by [StrictLinks (1)](StrictLinks.md), without a hypothesis on the score or a restriction to a component.

The strict endpoint comparison here is separate from any interior drop of the limit. In particular the first orbit has no such drop by [CycleCounts](CycleCounts.md), since $\theta(L-\delta)<1/2$ and all later upper errors are smaller. In the second orbit $\theta(L-\delta)>1/2$ and the next step has a limiting drop, at $h=5$, $H=10$. Its explicit spacing is a low level by [CornerExclusions](CornerExclusions.md) with $(H,B_0)=(10,16)$ and $F=2$. That exclusion concerns a different spacing.

The upper bound on $T_n-t^0$ follows from $\Delta=O(1/N)$ applied to a packing maximizer. The lower bound follows from [ThreeChain](ThreeChain.md), since $H\ge3$ and $B/(\ell N^2)\asymp k^{-7}$. Thus $t^0$ is an interior spacing, even though its limiting parameter is the maximum.

The successor permutation is one cycle. In the three-site case reflection has one fixed site, and in the four-site case it has two fixed sites, opposite in that cycle, by [CornerScale §2](CornerScale.md). The fixed medians are within boundedly many steps of physical corners. Indeed the mass reflection is $I\mapsto-I-P$, and (1) of StrictLinks gives a fixed positive mass within bounded distance of each median. Its image gives the corresponding median up to bounded error by the same moment estimate. A fixed center therefore has double within boundedly many $P$ steps of zero. On the reflected physical torus its coordinates divided by $M,k$ tend to integers.

All remaining sites have score per unit mass at most $c_D P_*+o(1)$. This proves the first upper bound in (1) by CornerScale (8), truncating at a fixed cluster radius and then sending it to infinity by StrictLinks (1). The bound is attained in the limit by the positive-margin reference construction of CornerScale §§2–3. Namely use equal high lengths $\delta/H$, split the fixed sites into two halves each, and take the other reflected pair with physical positions approaching minimizers of $\Phi$. Moves by multiples of $g$ horizontal steps allow prescribed limiting phase on a layer with physical error tending to zero. The construction uses only the site geometry and the equal-length equations, so applies at this endpoint.

For any strictly greater separation, [StrictLinks (2)](StrictLinks.md) joins two successive medians by $Q+O(1)P$. This costs only a bounded number of physical grid steps. In the four-site case one of them is fixed, so both are at limiting corners, as is the remaining reflected partner. In the three-site case the same reasoning applies to a link involving the fixed site. Otherwise the other two sites are linked to each other and are reflection partners. Their centers then satisfy $2C_i=\pm Q+O(1)P$, again forcing physical corner limits. All corner values of $\Phi$ agree by its period one in each variable. The score formula thus gives the second limit for every strict sequence. In particular it gives the right trace, since strict competitors exist and one may take scores arbitrarily close to their supremum. This proves (1). By [CornerExclusions §3](CornerExclusions.md), $P_*>.34$, $\Phi_0>.656$, giving the numerical lower bounds in the Chinese summary. $\square$

## 2. Counts and gaps

The following nine amplitudes in increasing order include [SevenOrbits](SevenOrbits.md):
$$
 -2+3s,\quad 5(s-1),\quad 1+2s,\quad 3s,\quad -1+4s,\quad
 1+3s,\quad 1+4s,\quad 2+4s,\quad 3+4s .
$$
For amplitude $U$ one has
$$
 n=\frac{U^2\lambda^{2j}}{8s}
           +\frac{(1+1/s)U\lambda^j}{4}+O(1).
$$
The next amplitude after this list is $\lambda(-2+3s)=5+4s$. Thus they interlace for large $j$. The largest successive ratio of leading terms is
$$
                 \left(\frac{1+4s}{1+3s}\right)^2
                    =1.63721367\ldots .
$$
The positive linear term makes the ratios eventually strictly smaller than this maximum. Therefore every sufficiently large **open** interval from $X$ to this multiple of $X$ contains a population with a genuine jump. Summing the nine lists gives
$$
                  A_1(X)\ge 9\log X/\log(7+4s)-O(1).
$$
Together with [TwoAtoms](TwoAtoms.md) at least four of the lists have an individual jump exceeding $.12$, giving a corresponding lower bound with coefficient four. Both new lists consist of even integers. In the second list $M/2,k/2$ have opposite parity, and the ceiling in the population formula matters.

[three_chain.py](../../scripts/peak_paths/three_chain.py) checks the arithmetic and reconstructs all reference labels on twelve sample grids and tail lengths using rational or integer arithmetic. These regression checks are separate from the limiting and uniform arguments above.
