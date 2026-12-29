# 有限开启的深度与接触方向总误差

单位分离，正方形边长 $\ell$。仍以 $k$ 表示[论文 II](../../polytopes/SeparationPolytopes.tex) 的有限删除深度。记 $\mathcal A$ 为圆周上的有限个单位法向，含四墙外法向，关于取负封闭。用 $\rho$ 记圆周弧长距离，对每条输入单位接触 $e$ 取任一单位法向 $\nu_e$。置
$$
                D_{\mathcal A}=\sum_e\rho(\nu_e,\mathcal A).
$$

**定理 1**　任意构型，不论是否最优，都有
$$
   k\ \le\ C\min\{(1+\ell)^{3/2},\quad
                   |\mathcal A|(1+\ell)+D_{\mathcal A}\}.            \tag{1}
$$
$C$ 是绝对常数。接触和贴墙可只输入实际行的一个子集。第二项不需要逐点小角估计，不按接触被保留的轮数重复计费。

**推论 2**　在 [ReverseHeights §1](ReverseHeights.md) 的固定正孔深窗，$1.28\le E\le1.31$，$g\asymp 1/m$，亏损参数 $d\le D_0$，对闭值或右迹的任何全局最优者，如删除深度有限，则
$$
                            k\le C_{D_0}m.                         \tag{2}
$$
常数还依赖正孔紧带和 $mg$ 的上下界。特别地，在 [FirstClean](FirstClean.md) 选定的有界亏损起始段，非恒定的真实右迹若首项是 $a\,\tau^\beta$ 的损失，必有 $\beta\ge 2^{-C_{D_0}m}$。允许在起点本身另有真跳。$m\asymp\sqrt n$，原来的一般维数界只给 $k\le n-1$。

## 1. 任意方向的逐次削切

按 [NestedFaces 定理 1](NestedFaces.md)，只需数 (3) 的有效指标。以下写 $r=\sqrt3/2$。每一步在母面 $P_{i+1}$ 内沿子面 $P_i$ 的支撑线削去宽度至少 $r$ 的帽。记切线在母面内的弦长为 $w$，允许在弦中加入共线点。面积差和周长差分别至少为
$$
             rw/2,\qquad 2\sqrt{w^2/4+r^2}-w .                     \tag{3}
$$
前者用弦和最高点的三角形，后者先只切一次，去掉的弧长至少为过最高点折线的长度，且周长随凸体包含而单调。若 $w\ge\sqrt{\ell}$，面积差至少 $c\sqrt{\ell}$。否则周长差至少 $c/(1+\sqrt\ell)$。两种分别相加，面积和周长预算为 $\ell^2$ 和 $4\ell$，即得 (1) 第一项。$\ell<1$ 时可直接用周长差。

## 2. 有限组法向

这里给出线性的估计。对任意两层 $Q\subseteq P$ 记
$$
      f(\theta)=h_P(u_\theta)-h_Q(u_\theta),\qquad
      u_\theta=(\cos\theta,\sin\theta).
$$
取 $\mathcal A$ 的相邻方向 $a,b$，$0<b-a\le\pi/2$。有精确式
$$
 \begin{aligned}
 f(\theta)&=\frac{\sin(b-\theta)f(a)+\sin(\theta-a)f(b)}{\sin(b-a)}
                  -\int_{(a,b)}K_{a,b}(\theta,s)\,d(\mu_P-\mu_Q)(s),\\
 K_{a,b}(\theta,s)&=
 \frac{\sin(\min(\theta,s)-a)\sin(b-\max(\theta,s))}{\sin(b-a)} ,
                      \qquad a\le\theta\le b .                      \tag{4}
 \end{aligned}
$$
$\mu_P$ 在每条边的外法向放一个质量为边长的原子，共线细分不影响。为核对符号，支撑点不变时 $h''+h=0$，转过外法向时 $h'$ 的跃升是边长，而 $K$ 的一阶导数跳量是 $-1$。右端有同样的微分方程、导数跳量和端值，故相等。

端值系数不超过一，$0\le K\le\min(s-a,b-s)=\rho(u_s,\mathcal A)$。因为 $f\ge0$，只需支付 **子面新增** 的边。实际画出的非墙子边按单位接触细分，减去母子共有的同外法向单位边。由 (4)
$$
 \max_\theta f(\theta)
 \le\sum_{u\in\mathcal A}\big(h_P(u)-h_Q(u)\big)
          +\sum_{e\text{ 为子面新增非墙边}}\rho(\nu_e,\mathcal A).    \tag{5}
$$
没有费用来自墙边。对嵌套面从大向小依次用 (5)，每条单位接触至多新增一次。的确，一旦它在某面边界上，所有包含整段的后续子面都被同一直线支撑，外法向相同。失去该段后不可能重新包含。不同单位边也不可能只在一段正长度上重叠。故
$$
 \sum_{i=1}^{s-1} d_H(P_i,P_{i+1})
    \le \sum_{u\in\mathcal A}(h_{P_s}(u)-h_{P_1}(u))+D_{\mathcal A}
    \le \sqrt2\,\ell|\mathcal A|+D_{\mathcal A} ,                  \tag{6}
$$
其中 $d_H$ 是 Hausdorff 距离。结合 NestedFaces (3) 及例外站点数就得到 (1)。

## 3. 全局最优者

用 [ReverseHeights (1)](ReverseHeights.md) 的无限三角格 $\Lambda$ 及最近格点 $p_i$。取 $\mathcal A$ 为墙法向及该格六个单位步的法向。任意实际接触 $ij$ 都有
$$
       \rho(\nu_{ij},\mathcal A)\le
                        C\big(|X_i-p_i|+|X_j-p_j|\big) .           \tag{7}
$$
若右侧括号小于 $1/4$，则 $|p_i-p_j|=1$，因为其余格长为零或至少 $\sqrt3$。比较单位向量的弦长和转角即可。否则用常数界。每个站点至多接六条边，所以 $D_{\mathcal A}\le C\sum_i|X_i-p_i|\le C_{D_0}m$。这里对全部实际接触计数，包括孔口缺陷、格点重复指派和不在自应力支持中的边。由 (1) 得 (2)。真实右迹的结论用论文 II 的首项定理，取达到右侧最优的极限构型，它具有有限删除深度。

该深度估计限制任一单点的高阶连续开启。它没有给出系数、有效半径或这类起点的总数。即使每处都只有平方根，也还需要另证开窗内连续损失的累计上界才能据此强迫真跳。
