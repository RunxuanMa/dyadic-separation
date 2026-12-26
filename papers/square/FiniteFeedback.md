# 严格增距所需的惩罚差额

这里继续[二值窗口证明](FiniteBinary.md)的有限求和路线，$N=2Mk$，$Y=X-1$。本节结论是 [GapForced](lean/GapForced.lean) 中的必要条件。它处理任意小的严格增距，后续还需估计端点集中。

## 1. 归一化

沿用 $x,H,L,G,\theta,F,q,c_n,w$。令 $U=\lfloor N/1000\rfloor$。称 $i$ 在平台内部，若 $q$ 在 $[i-U,i+U]$ 上恒定。把 $w$ 减去它在 $c_0-10U$ 的值，即重新选择 $b$，保持 $q$ 不变。记
$$
  D=\max\big\{\overline{G^-},\ \max_{i\text{ 在内部}} |w(i)|\big\}.
$$
对任意固定的函数上界和得分费用上界，$D$ 可以一致地取得任意小，且 $|w|\le5$。这是因为同一平台上 $i\le l$ 时 $w(i)-w(l)\le\sum x^-$。故内部任一点都可向左右各取长度 $U$ 的段，用平均绝对值加上负部总量控制它，见 [Plateau](lean/Plateau.lean) 和 [Scale](lean/Scale.lean)。由间隔界可额外要求
$$
 169U\le c_{n+1}-c_n\le Y+U/100.
$$

对任意固定的 $0<\eta\le1$，由[精确斜边方程](lean/FineSlope.lean)，最终每个指标都有
$$
 N x_i>G_{Yi}-\eta |G_{Yi}|,\qquad \sum_i x_i^-\le 2\overline{G^-}\le 2D .
$$
取恰好落在内部的一段共轭相位，使其加 $Y$ 或 $X$ 后都落在后一平台内部。无理平移的有限覆盖与墙上指标的稀疏性保证每个足够长的固定长度段可取一个这样的普通水平边起点。参见 [RowSample](lean/RowSample.lean)。若 $D=0$，在内部短段中取该起点会有 $x_i=H_{Yi}=0$，与严格不等式矛盾。故最终 $D>0$，见 [StrictScale](lean/StrictScale.lean)。

## 2. 截断后低窗口的负部

对 $M\ge D$ 令 $v$ 为 $w$ 在 $[-M,M]$ 上的截断。把 $q(i+Y)-q(i)\le1$ 称为低窗。令
$$
 V_i=v(i+Y)-v(i),\quad T_i=\mathbf1_{\text{低窗}}V_i,\quad
 Z_i=\theta A(2T_i-V_i),\qquad R_i=(G_i-Z_i)^- .
$$
这里的 $R_i$ 只在本节表示惩罚差额。$v$ 的整周期总变差不超过 $20M$，因为同一平台上的负增量由 $x^-$ 控制，跨层仅四次。由此 $T$ 和 $Z$ 的总变差分别不超过 $72M,13000M$。

用 $X$ 代替 $Y$ 得到的低窗差记为 $T'_i$。若 $T'_i<0$，则由截断函数单调性得 $L_i<0$。精确水平边不等式使得普通行的 $L_i,L_{Yi}$ 不能同时非正。因此 $(T'_i)^-(T'_{Yi})^-$ 只在例外行上可能非零。由混合估计和变差界，
$$
 \overline{(T')^-}=o(M),\qquad \overline{T^-}=o(M).
$$
从第一式到第二式的总误差不超过 $36M$。见 [Clip](lean/Clip.lean) 至 [LowMean](lean/LowMean.lean)。

## 3. 四窗收缩

**结论。** 对任意固定的 $K\ge1$ 取 $M=KD$。充分大时每个满足上述几何方程和归一化条件的严格竞争者都有
$$
                  \overline R > 10^{-15}D .
$$

反设 $\overline R\le e=10^{-15}D$。选足够小的固定 $\eta$ 使 $14000\eta K\le 10^{-15}$，由第 2 节可取 $\overline{T^-}\le e$。注意 $\overline Z=2\theta A(\overline{T^+}-\overline{T^-})$。以 $Z_{Yi}-\eta|Z_{Yi}|-2R_{Yi}$ 下界 $Nx_i$，在任意长 $l\le N$ 的区间 $I$ 求和，再对 $Z$ 用[区间混合](lean/Segments.lean)，得到
$$
 \sum_{i\in I}x_i\ge98(l/N)\overline{T^+}-E,\qquad E=200e.
$$
详见 [Transfer](lean/Transfer.lean)。这里混合误差由 $13000\eta M$ 控制，故不需 $ND$ 有正下界。

记 $a=4Y-N$，有 $99U\le a\le108U$。若 $q$ 在 $[i-2U,i+a+2U]$ 恒定，则从 $i,i+Y,i+2Y,i+3Y$ 出发的四窗均恰好跨一级。端点 $i,i+a$ 在内部，故
$$
 \sum_{j=0}^3 T^+_{i+jY}\ge v(i+a)-v(i)
  =\sum_{l=0}^{a-1} x_{i+l}\ge 9\overline{T^+}-E .
$$
每周期内至少一半的 $i$ 满足条件，因为全部加宽区间的跨级数之和是 $4(a+4U)\le N/2$。由此 $4\overline{T^+}\ge (9\overline{T^+}-E)/2$，即 $\overline{T^+}\le 2E$。见 [FourArc](lean/FourArc.lean) 至 [Feedback](lean/Feedback.lean)。

在同一平台上，$w$ 及 $v$ 向右下跌的净幅度至多 $E$。对相距至多 $80U$ 的两个内部点，可用长 $a$ 的区间覆盖它们，起点还有 $\lfloor U/10\rfloor$ 个选择，区间外两侧仍可留出同样的宽度。四窗仍恰好各跨一级，选一个四窗正部之和至多 $10^5E$ 的起点，由截断值的净跌幅界得到这两个内部点的余量差上界 $100002E$。至多四段即可连接同一平台的任意两个内部点。再在相邻两平台间抽取一个两端都在内部的低窗，按四个平台循环比较。因已固定一个零值，得到全部内部点上 $|w|\le5\cdot10^6 E$。见 [LowArc](lean/LowArc.lean)、[CoreDiff](lean/CoreDiff.lean) 与 [CoreLink](lean/CoreLink.lean)。

高窗的起点左侧和终点右侧各有一个同平台内部点，故 $V_i\le10000002E$。结合低窗负部控制，[HighLoss](lean/HighLoss.lean) 给出
$$
     \overline{G^-}\le\overline R +60\overline{T^-}+7\cdot10^8 E.
$$
于是定义 $D$ 的两项均至多 $D/2$，与 $D>0$ 矛盾。
