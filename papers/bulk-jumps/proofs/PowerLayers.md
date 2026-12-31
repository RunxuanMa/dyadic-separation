# 同一点数的多个幂次深窗

使用 [ConeRepair](ConeRepair.md) 的两种修补。下文给出两个量词不同的结论。逐点版本得到能量宽度指数 $1/9$ 以内的任意幂次。自然密度一版本达到 $1/6$ 以内的任意幂次，并且每个适用网格上的同一初段都能要求实际高上墙反力、孔外完整格匹配和整链局部功控制。

## 1. 逐点与自然密度一

固定 [CommonLayers 引理 1](CommonLayers.md) 的孔带 $I$。对一指定的 $0<c_0<C_0<\infty$，记
$$
       \mathcal M_n=\{m\in\mathbb N:b_{mn}\in I,\
         c_0\le m(m-\alpha k)\le C_0\ \text{对某正整数 } k\}.
$$
取充分大 $n$，每个 $m$ 至多配一个 $k$。取 [WindowSum (4)](WindowSum.md) 的开窗，$\beta$ 在该文取 $1/4$。下面所有开子窗严格在其内。$\mathcal M_n$ 的个数有只依赖固定带的上界。任给 $r$，先选好 $c_0,C_0$ 就能使每个充分大的 $n$ 有 $|\mathcal M_n|\ge r$。

在每个所取开能量子窗 $(s,t)$ 上按 [CommonLayers](CommonLayers.md) 取 $D(E)=[F_n(t_m(s)+)-F_n(t_m(E))]/n$，$Z=D'$ 限于正则的 $0<D<1$，别处取零。$p$ 为真实压力，$B_y$ 按密墙水平定向。只对 $0<D<1$ 的正则点记 $d\mu=Z\,dE$。以下的 $H$ 为该首单位在开窗内由真跳贡献的交长。

**定理 1（每个充分大的点数）**　固定 $0<\nu<\xi<1/9$。存在 $b_*>0$，对每个充分大的 $n$ 和每个 $m\in\mathcal M_n$，均可选
$$
       t-s\asymp m^{-\xi},\qquad d_{\rm tr}(s)\le C,\qquad
       D(t)\ge m^{b_*}/2-C .
$$
网格间的物理闭窗不交。有
$$
 \boxed{\displaystyle
    \sum_{m\in\mathcal M_n}\mu\{p\le m^{1+\nu}\}
                         \le C n^{-(\xi-\nu)/2}.}                  \tag{1}
$$
若 $J(n)\le B$，在首单位除去至多 (1) 右端测度的相对损失层后，同一批至少 $|\mathcal M_n|-B$ 个窗同时有正则全局最优值，且 $p>m^{1+\nu}$。这是积分结论，不能把 $p$ 换成 $m B_y$。

**定理 2（自然密度一）**　固定
$$
                 5/32<\nu<\xi<\kappa<\gamma<1/6 .
$$
存在一个自然密度一的点数集，其上对每个充分大的 $n$ 和**全部** $m\in\mathcal M_n$，可取
$$
      2m^{-\xi}\le t-s\le3m^{-\xi},\qquad
      F_n(t_m(s)+)=F_n(t_m(s)),\qquad d_{\rm tr}(s)\le C,
                         \qquad D(t)>1 .
$$
令 $L_m$ 表示正则点中 $p\le m^{1+\nu}$，或者至少一个最优者、合格轴序和一份真实平衡满足 $B_y\le m^\nu$ 的部分。则
$$
 \boxed{\displaystyle
        \sum_{m\in\mathcal M_n}\mu(L_m)
                          \le C n^{-(\xi-\nu)/4}.}                \tag{2}
$$
还可要求任意固定 $h>0$ 有常数 $0<z_h\le1,C_h$，对所有这些开窗的 $0\le D\le z_h$ 部分，**全部**最优者在距当前孔至少 $h$ 的区域有完整格标号，物理误差至多 $C_h/m$，右迹以 $D^+$ 为准。常数依赖固定参数，窗口不依赖 $h$。

特别地可选固定 $z>0$，若 $J(n)\le B$，则 $(0,z)$ 中除了至多 (2) 右端测度之外，每个 $y$ 在同一批至少 $|\mathcal M_n|-B$ 个网格的首段，同时由正则点达到。此时所有这些最优者及真实得分平衡都满足
$$
         B_y>m^\nu,\qquad m^{1+\nu}<p\le C m B_y .                 \tag{3}
$$
这些平衡还满足 [TipBalance (1)](TipBalance.md) 的两条整链弯曲功上界，包含最靠近两个孔尖的实际链段。

若只要求 $B_y$ 和 $p$ 的两个**下**界而不要求完整格标号，(2) 的适用点数在 $[X,2X]$ 内可只舍 $O(X^{1-\delta})$ 个点数，其中 $\delta>0$。对全部固定的 $r$、幂次选择及网格带可取同一个自然密度一集，阈值仍分别依赖这些选择。没有得到正下密度的真跳。

## 2. 选择门槛

记 $D_j^0(E)=(\mathcal B_j(m)-F_j(t_m(E)))/j$，在 $j$ 的 WindowSum 窗 $[u_j,v_j]$ 中取
$$
         e_j=\sup\{E:D_j^0(E)\le m^{b_*}/2\}.
$$
这里 $0<b_*<1/4$，下文还要取小。按 [PowerWindow §1](PowerWindow.md)，由 FiniteBridge 独立于修补的两端估计，$e_j$ 距窗端至少 $\log^{-3}(2m)/2$，$d_{{\rm cl},j}(e_j)\le m^{b_*}$。在 $e_j$ 右边直到窗端则 $D_j^0>m^{b_*}/2$，不要求 $e_j$ 处无跳。

逐点时取 $0<b_*<\min\{1/4,(1-9\xi)/2\}$。在 [ConeRepair (2)](ConeRepair.md) 取 $\epsilon=m^{-\xi}$，亏损假设由严格幂次余量保证。得 $D_j^{0,+}(e_j-A m^{-\xi})\le C$，$A=5\cdot10^5$。取 $s=e_j-2A m^{-\xi}$、$t=e_j+A m^{-\xi}$。每窗 $\mu\{p\le m^{1+\nu}\}\le C m^{\nu-\xi}$，因为 $Z=ng^2p/(2\ell)$。在一个二倍区间内合格的 $m$ 个数有界，见 [WindowSum (5) 前](WindowSum.md)，且 $m\asymp\sqrt n$。得到 (1)。按 CommonLayers (2)–(5) 即得共同损失层结论，仍不计两个端点的原子。

平均时取 $0<b_*<\min\{.001,(1-6\gamma)/10\}$，$\epsilon=m^{-\gamma}$。令 $R_m=\lceil C_*m^{2-\gamma}\rceil$，$C_*$ 充分大。在略扩大的孔带上取门槛。由 [HoleWidth §2](../../paths/HoleWidth.md) 的双边增长，点数从 $j+R_m$ 降至 $j$，支撑值增加至少 $12\epsilon$，改用 $\ell$ 仅改变 $O(m^{-3})$。在 ConeRepair (1) 取 $r=\epsilon$，$b_*<1/2-3\gamma$，故
$$
       D_j^{0,+}(e_{j+R_m}-A\epsilon)\le C,\qquad
                      e_{j+R_m}-e_j\le A\epsilon .                \tag{4}
$$
后一式即由单调性，越过窗端时仍矛盾。在 $B_m=\{j:b_{mj}\in I\}$ 上求和，只留两个端段，得到
$$
    \frac1{|B_m|}\sum_{j\in B_m}|e_{j\pm R_m}-e_j|
                                      \le C m^{-\gamma}.          \tag{5}
$$
因为有符号和为 $O(R_m)$，有一个方向的逐项上界即可控制绝对值和。这也把 [ShiftWindow 定理 1](ShiftWindow.md) 扩至任意固定 $mg$ 紧带，其逐点 $m^{-1/10}$ 界用定理 1 的证明、$\xi=1/10$。

在 (5) 中只去掉 $O(m^{2+\xi-\gamma})$ 个点数，可令 $|e_{j+R_m}-e_j|\le m^{-\xi}/2$。此时 $s=e_j-w m^{-\xi}$、$t=e_j+m^{-\xi}$，任意 $1\le w\le2$ 都保证起点有界、右端损失趋于无穷。由 [WallThreshold (2)](WallThreshold.md) 用指数 $(\xi-\nu)/2$，$5/32<\nu$，得 $L_m$ 上 $Z\le C m^{(\xi+\nu)/2}$，故每个网格贡献 $\le C m^{-(\xi-\nu)/2}$。这是 (2) 的逐网格估计。它已给出只要两个压力下界时的幂次例外数。

## 3. 带得分的修补也适用于全部固定正错配

下面补上定理 2 对全部最优者的标号要求。需要 [WedgeTransfer (1)](WedgeTransfer.md) 的任意固定 $mg$ 紧带版。该文采用的 [MovingTest](MovingTest.md) 和 [SmoothStrip](SmoothStrip.md) 已允许 $mg\asymp1$。仅更改完整排的处理。使用同一 $\delta=m^{-\gamma},\ \rho=\delta^2,\ a_0=D+\omega$，先固定充分小的 $\omega>0$。

1. **旧排。** 取 [WedgeRows 引理 1](WedgeRows.md) 的首末排及各完整段。该引理证明到 (2) 的部分只用固定余量匹配、四段路径和 $m^{.484+3\gamma}=o(m)$。不使用后面的楔形截断、(3) 或 $mg$ 的特定上限。可按 [ShiftWindow §2](ShiftWindow.md) 每段先留 $30\lceil m^{.26}\rceil$ 排以上，每边内缩不超过 $10\lceil m^{.26}\rceil$，使最后长度足供 ConeRepair 使用。原接头比较误差和、首末横移和均为 $O_\omega(m^{.024-.22})=o(\delta)$。
2. **横移和。** 在删去这些段以外的排以前，对离孔固定距离的全带只剔除原例外盘，用 [BoundarySquares (1)](BoundarySquares.md)。其边界格点数 $O_\omega(m)$，盘半径和 $O_\omega(m^\eta)$，盘外 $|g(U,V)|\le C_\omega g$，故所留全带原邻步有 $\sum|\Delta(U,V)|^2\le C_\omega m$。这一估计传给所取段。由 [EvenRoutes (4)–(6)](EvenRoutes.md) 的纯段内论证，长排横移上确界之和由 $Cg\sum|\Delta(U,V)|^2$ 控制。短排的另三项是列 $0,1,m$ 上相邻长排的带符号高度差之和。每列各段内相消，跨段下降由第 1 项的接头误差支付，首末值有界。因此 $\sum_l s_l\le C_\omega$。这里不把每段的绝对端值之和当作常数。
3. **混合。** 以 $\epsilon=\delta$ 套用 ConeRepair 引理 2、3。取 $\lambda=10^5\delta,\ b=1-\lambda,\ \widehat\sigma=(1-m^{-\kappa})\sigma$，最终 $\widehat\sigma\le(1-3\lambda)\sigma$。新首末排与旧首末排在同一列，故新首排仍有 $V\ge-o(\delta)$，新末排仍满足 WedgeRows (2) 到 $o_\omega(\delta)$。排位改变 $o(m\rho)$，按旧目标 $a_0$ 定位，前缀排数 $(22+o(1))m\rho$。补两半前缀及接头后，合计竖向平移与预留费用 $S_-+S_+\le .01\lambda g$，包括每半起始 $105 g\delta$。末排竖移除整排平移外为 $bgV+o_\omega(\delta g)$。
4. **中带。** 原 [WedgeTransfer (3)](WedgeTransfer.md) 保持不变，(4) 取 $H_1=0$。无需第一个楔形。由第 3 项及 SmoothStrip (3) 的 $o(\delta)$ 修正，下接头的 $.03\lambda g$ 及上接头的剩余 $\lambda g+b\sigma-\widehat\sigma-.04\lambda g-o(\lambda g)$ 足够。接头处基准横移为零。第二个楔形及横向扣宽按原文，邻步、非邻及墙条件不变。
5. **得分。** 两完整带改动的归一化位移为 $o_\omega(1)$，新删排总数 $o(m\rho)$，所有排移动 $O(m\rho)$。按 WedgeRows 引理 2 最后一段，在固定余量带的 $L^1$ 紧性下仍保持原位移积分。具体地可先用连续函数逼近，保留排到新排是平移单射，故原逼近误差在这些排上不增，连续函数的改变量由一致连续性控制。奇偶性在整排平移后与目标相符。若姿态改变了半格的采样原点，使用平移后的基本胞，同一证明成立。中带仍有 WedgeTransfer (5) 的 $C\omega^2+o_\omega(1)$ 界。按该文 §3 先令 $m\to\infty$ 再取 $\omega\downarrow0$，得到该文 (1)–(2)，包括有限个固定外部缺数组的项。

## 4. 共同起点和例外点数的转换

令 $\mathfrak l_j$ 如 [FirstClean](FirstClean.md)，$W=m^{-\xi},\ \Delta=2m^{-\kappa}$。由 (4)–(5) 和第 3 节，FirstClean §§2–3 的输入全部成立。为清楚起见，选 $w\in[1,2]$，把
$$
               \mathfrak l_j(e_j-wW),\qquad
            \mathfrak l_{j-R_m}^+(e_j-wW-\Delta)
$$
截断于一个高出起点统一上界三的常数。第二个量与下标为 $j-R_m$ 的第一个量在 $w$ 上的 $L^1$ 差，平均于 $j$ 为 $O(m^{\xi-\kappa})$，由单调性平移及 (5) 得出。取全网格共用的 $w$ 使平均差仍有此界，避开有限个起点跳跃。由第 3 节的保分比较，第二个截断量不超过第一个加一致 $o(1)$。两者有符号和再用一次端段相消，故绝对差平均为 $o(1)$。去掉 $o(m^2)$ 个点数可使二者一致相差 $o(1)$，并同时满足 §2 的起点界，故可去掉截断。

对任一 $E\ge s$ 且相对损失至多 $z_h$ 的竞争者，在第 3 节的比较右侧保留外部缺数项，按单调性把目标损失降至起点比较的值。若在距孔至少 $h$ 处有缺组，则该项至少为势超额的一个固定正下界。取 $z_h$ 比该下界的一半还小，按 FirstClean (8) 及 [NoBubbles](NoBubbles.md) 得要求的 $C_h/m$ 完整匹配。这也适用于实际右迹。用 [TipBalance 定理 1](TipBalance.md) 的固定 $h_*$，取 $z=z_{h_*}$，高压处 $M\le C,\ Y\ge B_y>m^\nu$，该定理只要求 $mg\asymp1$。于是 $B_x\le C m Y$，得 (3) 及所列功界。没有使用 [ForcedFlow](ForcedFlow.md) 中需要小错配的数值不等式。

最后对 $X\le n\le2X$，所有适用 $m$ 均为 $\asymp\sqrt X$，每个二倍区间只有有界个，故 §2 的例外数合计 $O(X^{1-(\gamma-\xi)/2})$，第 4 节的另一些合计 $o(X)$。全体二倍区间求和即得自然密度一。将每个网格的积分相加得 (2)，由 CommonLayers (5) 的并集证明得共同得分层结论。对可数个参数选择，取一个对各选择最终均适用的密度一集即可。具体做法是在第 $i$ 段只剔除前 $i$ 项的例外，把段首先选到从此以后前 $i$ 项例外并集在每个全前缀的比例都小于 $1/i$。网格带扩大到 $[1/k,k]$。任给实数幂次，可先用稍大的有理 $\xi',\nu'$ 使 $\xi'-\nu'>\xi-\nu$，并选合适的更大有理 $\kappa',\gamma'$。只将所得窗的右端推至 $s+2m^{-\xi}$，仍严格在外窗内。原右端已越过首单位，故所有首单位积分与匹配结论不变。这给出所述共同版本。$\square$

**仍需分离的部分。** (2) 并未排除所有网格在几乎所有共同相对层上都有 $B_y>m^\nu$。甚至窗的最优者有完整孔外匹配时也如此。自然密度一的结论还不能用于任意无穷子列。
