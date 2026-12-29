# 一张网格上实际得分门槛右侧的幂次下界

[PriceLower](PriceLower.md) 先固定相对于双表容量的能量超额，再令网格增大。这里允许超额随着网格**同时**趋零。代价是改用有限点数的得分门槛，而且 $mg$ 有小常数上限。门槛只是用来选择参数，不要求它是真跳点或折点。

## 1. 一个固定亏损门槛

用 [ThresholdMotion §1](ThresholdMotion.md) 的紧带 $B$ 及 $N_m$，$0<c_0\le mg\le.51$。需要时先把紧带略微扩大。写
$$
                 R_n=R_0(1-\alpha n/m^2),\qquad
                       D_n(E)=(\mathcal B_n(m)-F_n(t_m(E)))/n .
$$
给定充分大的**固定**常数 $L$，定义
$$
          e_n^0=\sup\{1.28\le E\le1.31:D_n(E)\le L\} .
$$
以下简写 $e_n=e_n^0$。这里 $L$ 与网格无关，区别于 ThresholdMotion 的增长门槛。存在 $C_0$ 使 $D_n\ge-C_0$，且 $d_{\rm cl}\le 2+(D_n)_+$，$d_{\rm cl}\ge D_n$，见 [PowerWindow §2](PowerWindow.md)。取 $L$ 超过 $C_0$ 和 [DeepRepair (2)](DeepRepair.md) 的常数，需要时再增大固定倍数。

**关于左端的常数。** 能量小于分界时的 $D_n^+=O(1)$ 可用同一固定常数，不随能量余量趋零而增加。事实上 [SlitTables §4](SlitTables.md) 用高度在 $[0,1]$ 的表、固定大小的压缩锥，全部位移 $\le Cg$，只有网格门槛依赖表和余量。也可先在任意固定左侧能量取有限常数，再对略低能量用 DeepRepair (3)。因而在整个紧带上
$$
 e_n=\Theta(R_n)+o(1),\qquad D_n(e_n)\le L,\qquad D_n^+(e_n)\ge L .
                                                                    \tag{1}
$$
右边固定超额的亏损为 $\gtrsim\sqrt m$。以上一致性取收敛子列即可，两个迹用左连续性和单调性。

固定 $C_H$ 充分大，令
$$
                       h_0=C_H m^{-1/9},\qquad h_1=C_H m^{-1/6}.
$$
以下同一式中出现的其他常数不随 $m$ 变化。在每个 $n\in N_m$ 上一致有
$$
 \boxed{\begin{split}
 D_n^+(e_n-h_0)&\le C,\\
 D_n(e_n+x)&\ge c\sqrt m\,x^{9/2}
                       \qquad (h_0\le x\le x_0).
 \end{split}}                                                       \tag{2}
$$
$x_0>0$ 足够小。第二式右边可要求在 $x=h_0$ 已超过 $2L$。

**证明。** 在 $e_n$ 用 DeepRepair (3)，取 $\epsilon=h_0/(5\cdot10^5)$ 给第一式。若 $d_{\rm cl}(e_n+x)\le c_*\sqrt m(x/10^6)^{9/2}$，在此能量用 $\epsilon=x/10^6$ 得 $D_n^+(e_n+x/2)\le C<L$，违背定义。$x_0$ 选在该文适用范围内并留出能量余量。增大 $C_H$ 吸收加性常数即得 (2)。$\square$

## 2. 在邻近整数之间比较

对 $|R_j-R_n|\le c_1/2$，有
$$
 \begin{split}
 D_n^+(e_j-h_0)&\le C\big(1+\sqrt m\,(R_j-R_n)_+^2\big),             \tag{3}\\
 e_n&\ge e_j-h_1 \qquad (R_n-R_j\ge h_1),                           \tag{4}\\
 |e_n-e_j|&\le C\left(h_0+\sqrt{|R_n-R_j|}\right).                 \tag{5}
 \end{split}
$$
$c_1$ 是 DeepRepair 的近孔常数。证明 (3) 在 $e_j$ 用 $r=\tau=\epsilon^2$，$\epsilon=h_0/(5\cdot10^5)$。源支撑值以 $\ell$ 计算与 $R_j$ 只差 $O(m^{-3})$，可吸收进常数。证明 (4) 用 $r=\epsilon=h_1/(5\cdot10^5)$，此时 $12r+O(m^{-3})\le h_1$，且 $c_*\sqrt m\,\epsilon^3$ 可盖过 $L+2$。证明 (5) 在 (3) 的参数中增大 $\epsilon$ 至
$$
                  \max\{h_0/(5\cdot10^5),\,2\sqrt{|R_j-R_n|}\}.
$$
则 $R_n\ge R_j+O(m^{-3})-\tau/2$，用 DeepRepair (2) 的有界情形。$\epsilon$ 超过允许上限时 (5) 为平凡界。对调源和目标即证。

相邻整数在 $R_n$ 中的间隔上、下界均为固定倍数的 $m^{-2}$。对于充分小正孔带可直接用 [HoleWidth §2](../../paths/HoleWidth.md)。对于显式带，用 [ThresholdMotion §2](ThresholdMotion.md) 的比较，在每条射线上写径向半径 $r_i$、阈值 $t_i$，$\Delta b=b_2-b_1>0$，则
$$
 .85(r_2^2-r_1^2)-.00164\Delta b
         \le t_2-t_1\le .9(r_2^2-r_1^2)+.00164\Delta b .
$$
沿方向平均，再代回原式，两侧得到 $r_2^2-r_1^2\asymp\Delta b$，因为平均平方差恰为 $\Delta b/\pi$。紧带半径远离零，于是 $r_2-r_1\asymp\Delta b$，在较小孔和较大孔的支撑方向分别比较得支撑增量同阶。

## 3. 整带大部分点数上的三次幂下界

**定理 1**　任取 $0<\eta<1$。存在 $c_\eta,C_\eta,x_\eta>0$，使每个充分大的网格上至少 $(1-\eta)|N_m|$ 个点数同时对所有
$C_\eta m^{-1/6}\le x\le x_\eta$ 有
$$
              \boxed{\qquad D_n(e_n+x)\ge
                                 c_\eta\sqrt m\, x^3 .\qquad}      \tag{6}
$$
可令 $x$ 最小时右端已超过 $2L$。这是同一批点数的全区间估计。

**证明。** 分成固定有限个小带，每带稍扩后支撑直径小于 $c_1/2$。在各自扩大带上取非减函数
$$
                       P(s)=\max\{e_i:R_i\le s\}.
$$
空集取 $1.28$，全变差至多 $.03$。由 (4)，在原小带内
$$
                     P(R_n-h_1)\le e_n+h_1 .                       \tag{7}
$$
固定 $M$ 充分大。除至多 $C m^2/M$ 个点数外，对全部 $y\ge h_1$ 有
$$
                    P(R_n+y)-P(R_n-h_1)\le M y .                  \tag{8}
$$
事实上若某个 $y$ 失败，取闭区间 $[R_n-y,R_n+y]$，上面 $dP$ 的质量至少 $M y$。有限个失败点各选一次，取不交子族三倍覆盖，长度之和 $O(1/M)$。最小半径 $\gg m^{-2}$，由 §2 的间隔下界得此计数。取 $M=M_\eta$ 使各带例外合计至多 $\eta|N_m|$。

对其余点取 $u=x/(100M)$，在扩大带选目标整数 $j$ 使 $u\le R_j-R_n\le2u$，并保证 $u\ge h_1$。由 (7)–(8)，
$$
                   e_j\le e_n+h_1+2M u < e_n+x/2 .
$$
取 DeepRepair (1) 的 $\epsilon=x/10^6,\ r=u/10^5$，增大 $M$、减小 $x_\eta$ 后 $\epsilon^2\le r\le\epsilon$，且 $12r$ 小于目标孔与源孔实际支撑值之差。增大 $C_\eta$ 保证全部尺度下界。若 $d_{{\rm cl},n}(e_n+x)\le c_*\sqrt m(\epsilon r)^{3/2}$，则 $D_j^+(e_n+x/2)\le C$，矛盾。由 (1) 前的参照比较即得 (6)。$\square$

## 4. 开窗及分母

例如对上述点数，取 $C_\eta m^{-1/6}\le x\le x_\eta$，则
$$
   \frac{F_n(t_m(e_n)+)-F_n(t_m(e_n+x))}{n}
            =D_n(e_n+x)-D_n^+(e_n).
$$
这里必须减右迹。如果恰在 $e_n$ 发生大跳，$D_n^+(e_n)$ 本身可以很大，不能直接在右边减 $L$。无条件可把左端改为 $e_n-x$，此时 $D_n^+(e_n-x)\le L$，因而
$$
  \frac{\mathcal H((e_n-x,e_n+x))}n+
            \int_{e_n-x}^{e_n+x} D_n'(E)\,dE
                           \ge c_\eta\sqrt m\, x^3-L .             \tag{9}
$$
全部端点跳幅都未进入 (9)。对任意点数用 (2) 同理。若 $x\le \log^{-3}(2m)/4$，在 [WindowSum](WindowSum.md) 的原带上，选 $L$ 还超过其左端稍内处的统一亏损常数。则这些窗严格在其开窗内部。确实原窗左端加 $\tfrac12\log^{-3}(2m)$ 仍有有界右迹，原窗右端减去同量仍有趋于无穷的闭亏损，由 [FiniteBridge (1)](FiniteBridge.md) 给出。

(6) 只压低了可能的高分区间，没有给出累计连续损失的上界。换成相对于 $\Theta(R_n)$ 的超额需要额外的收敛速度。
