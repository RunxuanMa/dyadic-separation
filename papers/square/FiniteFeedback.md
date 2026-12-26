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

## 4. 把差额定位到两个端点

以下是 [ExactGaps](lean/ExactGaps.lean) 的思路。五个平移 $i+rY$，$0\le r\le 4$，模 $N$ 两两相距至少 $99U$。只有四个中心，所以其中至少一个在半径 $2U$ 内没有跨层。对 $Yi$ 也在这样的位置的指标 $i$，注意 $Y(i+rY)\equiv Yi+r$。这些共轭位置及下一步都在内部。由斜边不等式，每一步的 $|G|$ 至多是
$$
 G^-_{i+rY}+2N|v_D(Yi+r+1)-v_D(Yi+r)|,
$$
其中 $v_D$ 是高度 $D$ 的截断。累计质量到层级的距离沿每步至多改变 $|G|$。由于 $|w|\le5$，它至多是到最近层级距离的两倍。将四次误差加起来，利用 $v_D$ 的总变差至多 $20D$ 即可控制这些采样点的余量总和。在任意连续五步中都能找到采样点，由单个平台的净跌幅界可向两边延伸。见 [FiveSample](lean/FiveSample.lean) 至 [TailPoint](lean/TailPoint.lean)。

记 $I_r$ 为半径 $r$ 内无跨层的指标集，均按周期取代表。上述结果给出
$$
 \sum_{i\in I_4}|w(i)|\le3000ND,\quad
 \sum_i |w(i)|\le3000ND+160,\quad
 i\in I_{l+4}\ \Longrightarrow\ l|w(i)|\le3002ND
$$
其中 $1\le l\le N$。最后一式用左右各长 $l$ 的区间平均和净跌幅界。

令 $S_i=(H_i+6D)^-$。由平台内部界和净跌幅界，$-20\le H_i\le A+6D$。取 $K=10^{26},M=KD$。若两端余量绝对值之和至多 $M$ 且跨一级或两级，线性化误差至多 $24M^2$。两端绝对值之和在 $M$ 到 $3$ 之间时，用截断保持次序、压缩差值及 $G_i\ge-1200(D+S_i)$。对和超过 $3$ 的窗口另收取与 $M$ 乘两端余量绝对值之和成比例的误差。空窗而两端余量之和至多 $3$ 时，$S_i\ge3$。具体的逐项比较见 [ClipError](lean/ClipError.lean) 和 [GapError](lean/GapError.lean)。把 $D$ 乘上端点绝对值之和超过 $M$ 的次数时，$I_4$ 内可用余量总和除以 $K$，其余只需计数。得到
$$
 \sum R_i \le 24M^2N+
 4000(3000DN/K+32D+M(3000DN+160))+2000\sum S_i.
$$
当 $D\le10^{-100},N\ge10^{60}$，结合第 3 节必要条件得 $\sum S_i>10^{-20}ND$。

## 5. 有界步数的间隔

取固定的 $J\ge1$，使每个 $[i,i+J]$ 都有第 1 节的普通行。其共轭长窗绝对值至多 $2D$，故该长窗本身至少 $-6D$。设 $|w|\le M$ 在 $I_d$ 上，$M\ge D$ 且 $S_i\le T$。将短窗与选出的长窗逐端比较。两端在 $I_{d+J+1}$ 时，仅需计算截断余量在两个长 $J+1$ 的短段上的变差。其余指标用 $T$ 估计。见 [SpikeUpper](lean/SpikeUpper.lean)，得到
$$
 \sum S_i\le40(J+1)M+16T(d+J+1).
$$
先取 $M=5,T=20,d=0$ 得 $ND=O(1)$。因此 $\sum|w|=O(1)$，$\sum H_i^-=O(1)$，再由空窗计数得到每个间隔至多 $Y+O(1)$。

为证下界，取 $k'=10^{28}(J+1),l=10^{28}(k'+J+5)$。若所有间隔至多 $Y-2(l+4)$，则每个短窗都包含某个跨层位置及其左右各 $l+4$ 步。由第 4 节点态界及负部总量，$S_i\le6004ND/l$。取 $M=3002ND/k',d=k'+4,T=6004ND/l$ 代入上式，得到 $\sum S_i\le10^{-20}ND$，矛盾。这一步没有把 $ND$ 替换为常数。见 [DeepCut](lean/DeepCut.lean) 与 [NearGap](lean/NearGap.lean)。
