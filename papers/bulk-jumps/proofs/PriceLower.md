# 越过双表分界后的无条件全局价格

以往 [SlitTables 定理 1](SlitTables.md) 在分界右边的每个固定能量给出正的 $\sqrt m$ 级归一化亏损，常数依赖能量间隔。这里给出这个常数随超额趋零的一条幂次下界。证明使用 [EndPaths](EndPaths.md) 和 [RayBudget](RayBudget.md)，不预设最优者的折弯位置、排高表或接触图。

## 1. 结果

令 $g=m-\alpha k\asymp1/m$，$b_m=1-\alpha n/m^2\to b$，$0<b<b_*$ 充分小。$R=R_0(b)$，$D=D_0(b)$，$T=1/(2\sqrt3)$。取 $0\le E_m\to E$，$E$ 留在固定有界区间，$\ell=m-E_mg^2/2$。对任意可行点集记
$$
                  C=\liminf_m \frac{\alpha(\mathcal B_n(\ell)-S)}{nm\sqrt g}.
$$
可直接取 $S=F_n(1/\ell)$ 或 $F_n^+(1/\ell)$。用固定的 $\mathcal B_n(m)$ 代替 $\mathcal B_n(\ell)$ 不改变结果，见 [UniformWindows](UniformWindows.md)。

**定理 1**　有 $c_b,\delta_b>0$，使
$$
    \boxed{\displaystyle
      C\ge c_b\sup_{0\le\delta\le\delta_b}
              (\delta+v_\delta^2)^{3/2}v_\delta^{3/2},\qquad
              v_\delta=(E-\Theta(R+\delta))_+ .}                 \tag{1}
$$
常数允许依赖能量上界。特别地，令 $v=(E-\Theta(R))_+$。有
$$
                 C\ge c_b v^{9/2}.
                                                                    \tag{2}
$$
若在 $R$ 有单侧估计 $\Theta(R+x)\le\Theta(R)+B x^\gamma$ 对充分小正 $x$ 成立，$1/2\le\gamma\le1$，则还有
$$
                 C\ge c_{b,B,\gamma}\, v^{3/2+3/(2\gamma)} .       \tag{3}
$$
常数也可依赖所用邻域。因 $\Theta$ 单调，几乎每个支撑参数 $R$ 都有指数 $3$。这里的几乎处处是对 $R$ 的 Lebesgue 测度。没有假定导数非零。

这是先固定 $v>0$ 后令 $m\to\infty$ 的结论。分界使用实际的 $\Theta(R)$，没有换成零孔的 $E_*$。结论也适用于闭约束下所有非晶格及有缺陷的竞争者。它没有给出 $v=v_m\downarrow0$ 时相对于 $v_m^{9/2}$ 的余项。

## 2. 先不要求表值至多为一

只需在实现有限下极限的子列证明 (1)。由 [SlipCost §1](SlipCost.md)，$d=O(\sqrt m)$，$C\ge0$。先选 [EndPaths §1](EndPaths.md) 的 $\rho,\delta_0$，再取 $\delta_b,\tau_b>0$ 使 $\delta_b+20\tau_b<\delta_0$。固定
$$
             0\le\delta\le\delta_b,\qquad
              0<\tau<\tau_b,\qquad A=R+\delta .
$$
沿用 [BridgeGrid §1](BridgeGrid.md) 的坐标和 $g(U,V)$ 位移，向内高度记为 $V_\pm$。在上下两端分别抽取宽 $m$ 的表 $p^\pm$，排数 $N_\pm$，使
$$
 \begin{split}
    &N_\pm/m\ge T-A-12\tau,\qquad 0\le p_{l,i}^\pm\le B,\\
    &p_{l+1,i}^\pm\ge p_{l,i'}^\pm\quad (|i-i'|\le1),\qquad
       \sum_{i=0}^{m-1}(p_{l,i+1}^\pm-p_{l,i}^\pm)^2\ge E-o(1).
 \end{split}                                                       \tag{4}
$$
$B$ 固定，可依赖 $\tau,\delta$ 及序列。另可在 $A+4\tau\le |w|\le A+5\tau$ 选出两条实际长排，参数分别为 $A_-,A_+$，标号齐全，$\sup|U|=o(1)$，$\sup|V_\pm|\le B$，同时对全部 $|i-i'|\le m\tau$ 有
$$
                    V_\pm(i')\ge p^\pm_{N_\pm,i}-o(1).             \tag{5}
$$

核查抽表的输入如下。

* 在 $|w|\ge A+2\tau$ 及靠近水平镜墙的相应反射带，使用 [SlitHierarchy 引理 2](SlitHierarchy.md) 的 $j=1$ 和 (7)。因为 $D_1=R$、$d=o(mg^{1/4})$、$g+(d/m)^2=O(g)$，除总半径有幂次节省的盘外，有 $\sup|u|=O(g)$、$\sum|\Delta u|^2=O(mg^2)$。这些正是 BridgeGrid (5)，含斜向和长排所需的投影。故有某个固定上限 $B$，但尚无 $1+o(1)$ 的上限。
* 在 $A+3\tau\le |w|\le T-\tau/2$，近墙比较只使用上条估计。在 [HoleRounds §5.2](../../paths/HoleRounds.md) 取通往本身镜像的四段，对三线好的长排点作比较。整线投影负误差除以 $g$ 的总和为 $O(mg)=O(1)$，镜墙水平余量为 $O(g)$，故舍 $o(m)$ 线后均为 $o(1)$。可选的一横步位置概率 $O_\tau(m^{-2})$，由平方和，它的平均位移差除以 $g$ 后为 $O_\tau(m^{-1/2})$。于是除 $o(m^2)$ 点外 $V_\pm\ge-o(1)$。没有用穿过中带的反方向上界。
* 如 [BridgeGrid 引理 2](BridgeGrid.md)，在稍小带上用 [RowClocks §2](../../paths/RowClocks.md) 的同半部正则排、截短差与稀疏化。正则性及开锥比较只用上面第一条的界。正则排上所有点满足第二条的下界，否则从违例点向近墙方向的开锥会产生正比例面积的违例。可将高度截在 $[0,B]$，代替原来的 $[0,1]$。具体地，横差超过 $z$ 的个数为 $O(m/z)$，故按固定小 $\mu>0$ 截短差时总平方损失 $O_B(m\mu\log(2/\mu))$，用到下端截入零的改变量为 $o(1)$。不遇盘的长排从左镜面至右镜面的投影和，按 $\sqrt{1-g^2(\Delta V)^2}$ 展开，给出平方和下界 $E-o(1)$。保留排上精确取较早可达高度的最大值，向内锥序成立。由 RowClocks (5) 和其后稀疏步骤，改变量为 $o(1)$，令截短量和稀疏比例充分慢地趋零即可。
* 取表带 $A+8\tau\le |w|\le T-\tau$，长度 $T-A-9\tau$，损失 $o(m)$ 排仍有 (4)。从末表排至交接长排有至少 $3\tau$ 的时间，故列差至多 $\tau$ 的统一比较 (5) 正在严格内锥里。取交接带内避盘的正则长排，其横移上确界为 $o(1)$。

## 3. 对所有末排列对的一致比较

记端列相对于同一侧的坐标为 $X=\iota(i/m-1/2),Y=\iota(j/m-1/2)$，$\iota=\pm1$。设
$$
           X,Y\ge-\tau,\qquad |X-Y|\le2A+\tau .                  \tag{6}
$$
则一致有
$$
       p^-_{N_-,i}+p^+_{N_+,j}
                \le 1+\frac{C_b C^2}{(\delta+\tau)^3\tau}+o(1).  \tag{7}
$$
这里和下文用 $C_b$ 表示可变的常数，不依赖 $\delta,\tau,B$。证明只需对取到最大超额的一列指标取子列，使所有数据、实际端排参数和端列位置都收敛，预算取 RayBudget 的极限。由 (5)，在距各端列 $\tau$ 内可分别取长度至少 $\tau/2$ 的闭区间享有相应高度下界，遇墙向内截断。任一新区间点对 $X',Y'$ 仍满足
$$
   X'+A_--R,\ Y'+A_+-R\ \ge\delta+2\tau,\qquad
                 |X'-Y'|\le 2A+3\tau < A_-+A_+ .
$$
因 $A_\pm<.025$，若有一个坐标小于 $.25$，则整个区间对均满足 EndPaths (2) 的左转条件。两个坐标始终至少 $.25$ 时可用该文 (3)。在前一种情形，每个均值用 RayBudget (3) 在 $r=\delta+\tau$ 处的上界再除以 $\tau/2$。后一种情形直接有 $C_b C^2$ 界。两式给出 (7)。常数不依赖 $B$，因为路径论证中先按固定 $B$ 截断，随后由完整预算估计。

## 4. 回到原双表

令 $e=C_b C^2/((\delta+\tau)^3\tau)$。两张表同除以 $1+e+o(1)$，其中 $o(1)$ 取非负且能吸收 (7) 的误差。两表均在 $[0,1]$ 内，因为每列都可以与对表同列比较，表值向内不减。(6) 给出 [SlitTables (2)](SlitTables.md) 在 $R+\delta$ 处、容差 $\eta=\tau$ 的末排条件，充分大时 $\eta\ge8/m$。

还需补足表长。按 [TableThreshold 引理 1](TableThreshold.md)，各加 $P=\lceil 16\tau m\rceil$ 排的峰谷前缀，取 $B_0=\lfloor m/P\rfloor$、$u=\sqrt{(E+1)/B_0}=O(\sqrt\tau)$，必要时先减小 $\tau_b$。前缀在 $[0,u]$ 内，能量至少 $E+1$。旧表施 $p\mapsto u+(1-2u)p$，锥序及末排和上界均保持。此时两表长都严格超过 $(T-A)m$。依 $\Theta$ 定义，送 $m\to\infty$ 得
$$
        \Theta(R+\delta)\ge \frac{(1-2u_*)^2 E}{(1+e)^2},
           \qquad u_*=\limsup_m u .
$$
因此
$$
           v_\delta\le C_b\left(\sqrt\tau+
                              \frac{C^2}{(\delta+\tau)^3\tau}\right). \tag{8}
$$
$v_\delta>0$ 时取 $\tau=c v_\delta^2$，常数 $c>0$ 充分小且只取决于固定界，则首项至多 $v_\delta/2$。移项开平方得 (1)。这里无需 $\tau\le\delta$，交接长排多留的时间同样给出离斜支撑线的余量。(2) 取 $\delta=0$；(3) 取 $\delta=c'v^{1/\gamma}$ 使 $v_\delta\ge v/2$。$\square$

**开窗的量词。** 在固定 $u<\Theta(R)<E$ 时，下端右迹亏损为 $O(n)$。由 (1)，用 $F_n^+(t_m(u))-F_n(t_m(E))$ 也得到相同的正下界，归一化为 $\alpha/(nm\sqrt g)$。这包括开窗中的连续损失与真跳之和，不含端点跳幅。若先让能量间隔随 $m$ 缩小，则 (4)–(7) 里依赖固定紧带的 $o(1)$ 需要另行控制。特别是不能把 (1) 的常数直接用于 [WindowSum](WindowSum.md) 的收缩开窗。
