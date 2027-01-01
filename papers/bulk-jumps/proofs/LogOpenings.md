# 多窗同时需要快速开隙的得分层由常数扩大到对数长度

一个窗口下降 $yn$ 计作 $y$。本篇把 [SparseOpenings (6)](SparseOpenings.md) 用在 $y$ 随点数增长的层上。全局最优值的连续下降、开窗内部跳过层、非接触间隙的正向变化是三个不同的量。

## 1. 同一个点数选窗

任选固定正整数 $r$，先选孔带及网格常数，再令 $n$ 充分大。以下两种选择**分别**使用。

* 在 [NineGrids 定理 1](NineGrids.md) 的第一深窗孔带，取 $9r$ 个同范数网格。每个网格用 [PowerLayers 定理 1](PowerLayers.md) 的开窗 $(s_j,t_j)$。能量位于 $(1.29130,1.29600)$。
* 在 [SeventhForce 定理 1](SeventhForce.md) 的第七宽度右邻域，用该文的同范数选取和第 3 节第 1、4 项的 $(s_j,t_j)$。能量位于 $(1.320,1.321)$。

取 $0<\nu<\xi<\kappa<1/9$，$0<b_*<\min(1/4,(1-9\kappa)/2)$。每个选择分别有 $m_j\asymp\sqrt n$，$g_j=m_j-\alpha k_j$，$0<c_0\le m_jg_j\le C_0$。$h_j=t_j-s_j\asymp m_j^{-\xi}$。记 $\ell_j(E)=m_j-E g_j^2/2$，$\tau_j=1/\ell_j$，用
$$
 D_j(E)=\frac{F_n(\tau_j(s_j)+)-F_n(\tau_j(E))}{n},\qquad Z_j=D_j' .
$$
各窗物理闭区间两两不交且在可行区间内部。两种选取都有
$$
         D_j(s_j+)=0,\qquad D_j(t_j)>m_j^{b_*}/2-C.
$$
第一种直接用 PowerLayers 证明中的门槛 $m^{b_*}/2$，第二种用 SeventhForce 中的 $e$ 是未过门槛的最后闭值且 $t_j>e$。这一步不使用任何反力阈值。

令
$$
    Y=\tfrac14\min_j m_j^{b_*},\qquad L=\log(1+Y)
                                   =\tfrac{b_*}{2}\log n+O(1).
$$
左端右迹与 $\mathcal B_n(m_j)$ 差 $O(n)$。参照值随当前边长的变化除以 $n$ 为 $O(1/m_j)$，用 [UniformWindows (3)](UniformWindows.md)，第二种孔带的核对见 SeventhForce §3。故 $0<D_j<Y$ 时，实际 $d$ 满足
$$
                       1\le d\le C(1+D_j)=o(m_j^2).               \tag{1}
$$
只要 $d$ 在这个范围就用 SparseOpenings，不要求外部匹配在 $D_j$ 增长后仍成立。

## 2. 只用超过给定相对速度的开隙

每窗略去下标。在 $0<D<Y$ 的正则层，定义
$$
 \mathcal T(E)=
  \frac1{m(1+D)}
        \sum_{e\in\mathcal R} w_e\big(s_e'-m^\nu s_e\big)_+ .
$$
$\mathcal R$、$w_e,s_e$ 为 SparseOpenings 的实际点对与墙隙，半径上界固定。可将上式再对当前全部正则最优支取最小，记为 $\mathcal T_*$。固定网格有有限半代数分割，各支的速度均可读出；经验孔、到其距离和正部均为半代数运算。端点与分割点不在积分中。即使取最小也有
$$
          \frac{Z}{1+D}\le C m^\nu+C\mathcal T_*                 \tag{2}
$$
由 (1) 及 SparseOpenings (6) 取 $H_0=m^\nu$。且在每条支上可以只算某一组行 $\mathcal L$，满足 $\sum_\mathcal L w_es_e\le C m(1+D)$，因为对 (6) 第一式只须在该组内分拆。

可以用更小且不需指定图的量。定义
$$
 \widehat{\mathcal T}(E)
  =\frac1{m(1+D)}
     \max_{\substack{0\le x_e\le1\\
            \sum_{\mathcal R} w_e s_e x_e\le C_1 m(1+D)}}
        \sum_{e\in\mathcal R}x_e w_e(s_e'-m^\nu s_e)_+ .
$$
$C_1$ 固定充分大，令上述 $\mathcal L$ 的指标为可行解。此量至多是 $\mathcal T$，按 $(s_e'/s_e-m^\nu)_+$ 从大到小分配权即可计算。间隙为零的行贡献零。仍可对支取最小，下文用 $\widehat{\mathcal T}_*$。这里的最大化只发生在单个最优者的当前速度上，不能跨能量选用同一固定指标。

**定理 1。** 记 $\mathcal G_j$ 为开窗内 $0<D_j<Y$ 的正则集，$\mathcal H_j$ 为各内部真跳跳过的层与 $(0,Y)$ 交集的总对数长度，即用 $dy/(1+y)$ 度量。每组九窗满足
$$
 \boxed{\quad
  9L-\sum_{j=1}^9\mathcal H_j
       \le C\sum_{j=1}^9\int_{\mathcal G_j}
                 \widehat{\mathcal T}_{*,j}(E)\,dE
                                  +O(n^{-(\xi-\nu)/2}).
 \quad}                                                           \tag{3}
$$
还有以下同时性。若其中 $k$ 个无跳，则除去总长 $O(n^{-(\xi-\nu)/2})$ 的 $\ell_0\in(0,L)$ 外，对这 $k$ 个窗口共同的 $y=\exp(\ell_0)-1$，各自有唯一正则位置 $E$ 取到该相对得分损失。每个这样的窗口、每一条正则最优支都满足
$$
 \begin{aligned}
  &Z/(1+y)\ge c_2 m^\nu,\qquad
  \sum_{e\in\mathcal L} w_e(s_e'-m^\nu s_e)_+ \ \ge\ c_3 m Z,\\
  &\sum_{e\in\mathcal L} w_e s_e\le C_1 m(1+y)
 \end{aligned}                                                     \tag{4}
$$
其中 $c_2$ 可以取任意充分大的固定数，$c_3>0$。行集允许因构型而异。

**证明。** 开窗内部的正则下降给
$$
           \int_{\mathcal G_j}\frac{Z_j}{1+D_j}\,dE
                                            =L-\mathcal H_j .
$$
这是单调半代数分割上逐段换元，开窗起点取右迹、终点取闭值，不含两个端点的任何跳幅。应用 (2) 的预算版并求和，$m^\nu h=O(m^{\nu-\xi})$。在 $Z/(1+D)< c_2 m^\nu$ 的子集上，正则层的总对数长度同样为 $O(c_2 m^{\nu-\xi})$。舍去这些层和有限多个分割值，再用 (2) 对每条支的 $\mathcal L$ 版，取 $c_2$ 大于常数项系数的两倍即证 (4)。没有对不同窗口的力或点对作任何匹配。$\square$

对 (4) 还可以把 $m^\nu$ 换成 $\delta Z/(1+y)$，$\delta>0$ 为充分小的固定常数。直接从 SparseOpenings (6) 第一式扣去 $\delta C_1 m Z$。因而即使按得分层计，超过相对亏损增长率固定比例的行仍须承担正量开隙。这个结论也适用于有跳窗口的正则层。

## 3. 反向检验

若九窗均无跳，(3) 右边的积分和至少为 $9L/C-o(1)$，已随 $n$ 发散。若 $J(n)\le B_0$，在 $9r>B_0$ 个窗上至少 $9r-B_0$ 个窗同时满足 (4)，共同例外长度仍为 $O_r(n^{-(\xi-\nu)/2})$。这些都是要求同一批点数在不同间距具备快速张开的能力，没有得到独立的跨窗积分上界。

一个须排除的可能性是，单向、无复位、逐渐扩大的一组间隙也足以通过上述量级检验。只检验标量不等式时，可取 $D(E)=(1+Y)^{E/h}-1$，$0<E<h$，给总权 $m(1+Y)$ 的行同一间隙 $s=(1+D)/(1+Y)$，则 $\sum w s=m(1+D)$，$\sum w s'=m Z$，且 $s'/s=L/h$。这批行可以分成 $\lceil Y\rceil+1$ 个权不超过 $m$ 的项。若 $h\asymp m^{-\xi}$，预算积分恰为 $L-hm^\nu$（取 $C_1\ge1$）。这个检查只针对 (2)–(4) 的数值量级，未给相应点集、接触平衡或全局最优性。仅限制同一支上的开合次数仍不能解释为什么不出现这种增长。
