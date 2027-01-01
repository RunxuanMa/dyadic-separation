# 完整排的高度回落与中央通道能否共用竖力

这里对接副分支 [ThroughLevels](https://github.com/RunxuanMa/dyadic-separation/blob/a14bd6370ca5f2932b8eccb7be23beef79a56069/papers/bulk-jumps/proofs/ThroughLevels.md)、[ReturnRays](https://github.com/RunxuanMa/dyadic-separation/blob/a14bd6370ca5f2932b8eccb7be23beef79a56069/papers/bulk-jumps/proofs/ReturnRays.md) 和 [ReturnRanks](https://github.com/RunxuanMa/dyadic-separation/blob/a14bd6370ca5f2932b8eccb7be23beef79a56069/papers/bulk-jumps/proofs/ReturnRanks.md)，三篇均固定到同一个快照。下面的**不重叠、相反斜率的间距、四个位置的上界**均在同一个窗口、同一构型和同一份归一化平衡中使用。

## 1. 两笔竖力在中央线的位置不重叠

取上述三篇与 [ChannelClose](ChannelClose.md) 的共同条件。具体为第一深窗的闭值最优者、起始得分比较、固定小正孔、$mg\to G>0$，上墙力归一且体力系数趋零。固定
$$
          R<\delta<.02,\qquad R>2D,\qquad s=\sqrt3,\quad\alpha=s/2.
$$
这里的 $\delta$ 是 ReturnRays 的对称截口半距。沿共同子列取其联合极限 $\Pi$，以 $a,b$ 记同一路在下、上两个截口的向上高度，以 $\xi_0$ 记中央线上相对方形中心的有号横坐标。取达到所需上极限的子列，记
$$
             H=\lim D_{\rm mid}=\int(a-b)_+\,d\Pi .
$$
高度均在 $[0,1]$ 内。$\Lambda$ 记中央线上总量为一的原方形竖力，横坐标采用 $\xi$。在各翼改用 $x=1/2-|\xi|$，以下写 $\Lambda_i$ 表示它在第 $i$ 翼的限制和换坐标。

这两处取的确为同一截力。在 $x\le D$ 及稍大邻域，孔外标号完整，实际路径的中央边缘由 ReturnRays §3 给出。与 [WingTraces §2](../bulk-jumps/proofs/WingTraces.md) 的近中央排隙切口比较，可直接在同一批完整路上把截口移动 $o(1)$，因 ReturnRays §3 的速度界，除去 $o(1)$ 质量，各路横坐标只动 $o(1)$。小邻域与其外的比较用连续测试。带体力端点的路径总量为 $o(1)$，没有把一条路的两次横移算成两份竖力。

对中央 $0<x<D$ 有正水平功的翼，取 [ChannelClose](ChannelClose.md) 中的 $d_i<D,\ U_i=U(d_i+)>0,\ Y_i=Y_{d_i}>0,\ P_i=\int_0^{d_i}\pi_i$。其开口记 $J_i$。令
$$
  E_i=\frac{Y_i}{2U_i}+
       \int_{\pi_i>0,\ 0<x<d_i}
       \frac{\pi_i}{J_i-\sqrt{\pi_i/(2q_{H,i})}}\,dx,\qquad
       q_{H,i}=G c_{H,i}.
$$
无此功的翼令 $E_i=0$，$E_{\rm wall}=\sum_i E_i$。$c_{H,i}$ 为标记总质量。这个 $E_{\rm wall}$ 是竖力下界，与窗口的能量参数不同。

**定理 1。** 记 $W_\delta=\{|\xi|>1/2-\delta\}$。则
$$
 \boxed{\quad H\le 1-\Lambda(W_\delta)\le 1-E_{\rm wall} .\quad}  \tag{1}
$$
确实，ReturnRays 定理 1 把所有正回落定位在 $\xi_0=\pm R$ 或 $R<|\xi_0|\le 1/2-\delta$，包括碰到边界的直路。每路回落至多一。另一方面，ChannelClose (3) 给 $Y_i/(2U_i)\le\Lambda_i\{d_i\}$，[LinePower (3)](../bulk-jumps/proofs/LinePower.md) 给积分项至多是 $(0,d_i)$ 上的绝对连续截力，分母严格为正。两笔不交，且都在 $W_\delta$。这就得 (1)。

若有 [ChannelScale (2)](ChannelScale.md) 的三排模型，还可将该翼 $E_i$ 提高至其与下式的较大者。
$$
       b_0\epsilon(1+\epsilon/(2s))+
          \frac{s b_0 r\,S(S-1)}{4U_i},\qquad S=1+\epsilon/s .    \tag{2}
$$
$b_0$ 是保留的荷载倍数，$\epsilon=rGl$。第一项由 [ChannelExit (7)](ChannelExit.md) 读 $(0,l)$ 的实际竖力，要求该份竖力也保留。第二项用 ChannelClose (9) 在 $d_i\ge l$ 读原子，即使 $d_i=l$ 也没有交集。两种下界不相加。

## 2. 同一高度还可比较相反斜率

令 $N_\delta=\{R\le|\xi|<R+2\delta\}$，
$F_\delta=\{R+2\delta\le|\xi|\le1/2-\delta\}$。
定义 $A_4$ 为 $\Lambda$ 在 $N_\delta$ 内任意至多四个点的质量和的上确界。

固定高度 $v$，只取 $b<v<a$ 的路。在同侧避孔直路中令 $c=|\xi_0|$。按该侧正向读坐标，下口、上口横坐标分别为
$$
                   X=c-\zeta\delta,\qquad Y=c+\zeta\delta,
                    \qquad\zeta=\pm1 .
$$
与另一条路的上口、下口交叉比较。若两条直路斜率相同，$0<|c_1-c_2|<4\delta$ 不可能，见 ReturnRays §3。若斜率相反，则
$$
                 |X_1-Y_2|=|c_1-c_2|=|X_2-Y_1| .
$$
两口都严格大于 $R-\delta$，故 $|c_1-c_2|<2\delta$ 时，ReturnRays (2) 给 $a_1\le b_2$，与 $b_2<v<a_1$ 矛盾。这也排除同位反斜率。

因此在 $N_\delta$ 的每一侧，除切位外至多还有一个中央位置。切位 $\pm R$ 各算一个，**每个高度至多四个点**。对高度积分就有
$$
           \int_{\,\xi_0\in N_\delta}(a-b)_+\,d\Pi\le A_4 .        \tag{3}
$$
不同高度选出的四点可以不同。此处没有把全部回落路径断言为四条。

## 3. 较远直线的横移跳差要占用整翼面积

设 $I=\max_i I_{u,i}$，两翼各用 ChannelClose §1 的加权横移。置
$$
 L=\frac{GI}{\alpha(\delta-D)(R+\delta)},\qquad
 \theta=\min\left\{\frac{L}{1+L},\
       \frac{\sqrt{1+8GD/\alpha}-1}{\sqrt{1+8GD/\alpha}+1}\right\}.
$$
**定理 2。** 有
$$
 \boxed{\quad H\le A_4+\theta\,\Lambda(F_\delta)
           \le\theta(1-E_{\rm wall})+(1-\theta)A_4 .\quad}        \tag{4}
$$
这里 $I\le C_A D^3$，在有中央近墙功的一翼还可用 ChannelScale (1)。若 $H\ge\eta>\theta(1-E_{\rm wall})$，则 $N_\delta$ 中至少一个中央截力原子有质量
$$
              \ge \frac{\eta-\theta(1-E_{\rm wall})}{4(1-\theta)} .
                                                                    \tag{5}
$$

**证明。** 只需对 $c=|\xi_0|\ge R+2\delta$ 的每条正回落线控制该组的最大回落 $h_L$。此处 $h_L$ 的下标代表直线。按 ReturnRanks 定理 1，必要时水平反射为右上行，记 $j(w)$ 为原实际水平位移分量的宏观跳差除以 $s$，按从左至右取右减左。则
$$
       Q^l-Q^r\ge h_L+2j(w),\qquad
       h_L\le\frac{4G}{\alpha}\int_{-D}^D j(w)^2\,dw .            \tag{6}
$$
因该文 $J_U=s j,\ s^2/\alpha^3=4/\alpha$。在右上坐标中 $Q=V-U/s$。这里每个线点都有
$|\xi|\ge c-D\ge R+2\delta-D>R+|w|$。因此左右两迹的 $Q$ 都在 $[0,1]$ 中，用 [WingRelay §4](../bulk-jumps/proofs/WingRelay.md) 的完整锚排比较，也可先在固定开管内逐线夹住两斜投影，再取迹。故 $0\le j\le(1-h_L)/2$。代入 (6) 得 $h_L\le(2GD/\alpha)(1-h_L)^2$，解二次式即为 $\theta$ 第二项。

在本翼改回从墙向内的横向正号。$u$ 非负非减，跨过这条线增长了 $j(w)$，即使反射，所取差也不变。在同一排更靠内的区间
$$
                         R+D<|\xi|< c-D
$$
上，$u\ge j(w)$。该区间在 $\mathcal D$ 内，因 $R+D>.98R+|w|$。故
$$
   I\ge\frac{(c-D)^2-(R+D)^2}{2}\int_{-D}^D j(w)\,dw
            \ \ge\ 2(\delta-D)(R+\delta)\int_{-D}^D j(w)\,dw .
$$
用 $j^2\le (1-h_L)j/2$ 代入 (6) 就得 $h_L\le L(1-h_L)$。这给 $\theta$ 第一项。对可数条直线用 ReturnRanks (2) 的同一分组，远部至多付 $\theta\,\Lambda(F_\delta)$。加 (3)，再用 $A_4+\Lambda(F_\delta)\le1-E_{\rm wall}$ 即得 (4)。有限测度的正原子可按质量递减列出，故 (5) 成立。$\square$

## 4. 远处的所有直线还可合并计数

上节对一条线的面积估计可以保留到整组。对一翼 $i$，用 $\mathcal L_i$ 表示中央位置在 $F_\delta$ 且有正回落质量的全部直线，两种斜率均计。令
$$
           L_i=\frac{G I_{u,i}}{\alpha(\delta-D)(R+\delta)},\qquad
           M_i=\sup_{\xi\in F_\delta\ \text{本翼}}\Lambda\{\xi\}.
$$
每条线的回落 $h_\ell$ 按 ReturnRanks 取本质上确界，不乘路径质量。则
$$
     \boxed{\quad \sum_{\ell\in\mathcal L_i}\frac{h_\ell}{1-h_\ell}
                         \le L_i .\quad}                          \tag{6a}
$$
确实，由 (6) 有 $h_\ell/(1-h_\ell)\le(2G/\alpha)\int j_\ell$。每条线均有 $h_\ell<1$。逐条使用右或左坐标系得到的 $j_\ell$，换回本翼从墙向内的坐标，都是同排横移的正跳差。在几乎处处的固定排上，这些横坐标两两不同，因为直线至多可数，交点高度也至多可数。在公共区间
$R+D<|\xi|<R+2\delta-D$
的每一点（取非减代表），$u$ 下控这些非负跳差的**总和**。区间上权的积分为 $2(\delta-D)(R+\delta)$。先对有限组积分再取上确界即可。

故在本翼远部，能承担至少 $\eta\in(0,1)$ 回落的直线条数至多 $\lfloor L_i(1-\eta)/\eta\rfloor$。远部的回落积分还可用 $\sum_i M_i L_i$ 作上界，因为每一组路的质量至多 $M_i$。该项和 (4) 的 $\theta\,\Lambda(F_\delta)$ 取较小者，不相加。

## 5. 怎样在副分支上使用

对 ThroughLevels (7) 的等长双折情形，可取 $\eta=.145$。若每条主力整链满足该文 (5) 的双大步条件且整链功趋一，可取 $\eta=.0101$。只有这些链确在给定两个截口的外带中，才可使用相应下界。举例说，若 $\theta\le .025$ 且等长情形成立，则由 (5) 有一个中央原子质量至少 $2/65$，即约 $3.08\%$。这里没有预设 $\theta$ 一定小。

另一种直接换算是令 $A_0=64C_*D^2$，由 (1)、ChannelScale (1) 及 $J_i\le1$，
$$
     H+P_{\text{中}}+
       \frac{P_{\text{中}}}{(1+2GD/s)A_0}\le1 .                       \tag{7}
$$
这给出了同一份竖力内两个机制的联合限制。若 $P_{\text{中}}=0$，(7) 本身不排除回落。若 $G$ 很大，两项 $\theta$ 也可能靠近一。切线位置、近孔的避孔直线，以及截口以内的整链，还须进一步检验。
