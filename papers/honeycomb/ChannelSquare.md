# 三排传力放回正方形时的宽度限制

局部输入用副分支的 [ChannelWidth](https://github.com/RunxuanMa/dyadic-separation/blob/62978dba5df68d51938fcd3c8eda972608613be0/papers/bulk-jumps/proofs/ChannelWidth.md)、[ChannelForce](https://github.com/RunxuanMa/dyadic-separation/blob/62978dba5df68d51938fcd3c8eda972608613be0/papers/bulk-jumps/proofs/ChannelForce.md) 和 [ChannelBlock](https://github.com/RunxuanMa/dyadic-separation/blob/62978dba5df68d51938fcd3c8eda972608613be0/papers/bulk-jumps/proofs/ChannelBlock.md)。以下先检验**得分与整翼的兼容性**。[ChannelExit](ChannelExit.md) 再单独检验外部怎样接力。两次检验的假设不同。

## 1. 结论

使用 [WingDiamond §1](../bulk-jumps/proofs/WingDiamond.md) 的第一深窗假设，特别是在同一点数上
$$
 \mathfrak l(E;Y)=O(1),\qquad
 \mathfrak l(E;Y)-\mathfrak l^+(E-m^{-\kappa})=o(1),
 \qquad 0<\kappa<1/9 .                                             \tag{1}
$$
要求固定充分小的正孔，$s=\sqrt3,\ \alpha=s/2,\ mg\to G\in(0,\infty)$。从所考察的竖墙向内量 $x$，$w=(y-1/2)/s$，$D=\max_K|w|$。实际位移写成 $g(su,v)$，均相对同一公共格。下面使用完整的孔外紧集标号及其 $O_{\rm loc}(g)$ 误差。记 $X=1/2-.98R$，$R=\max_K(|x-1/2|+|w|)$。

**定理 1。** 下面两个条件任取一个，都推出本翼在 $0<x<X-|w|,\ |w|<D$ 内的极限横移 $u=0$ 几乎处处。

* **三排条件。** 在 $w=o(1)$ 有两条实际排，下排不高于上排。某个包含 $D$ 的开横区间上，下排 $v+u\le b_m+o(1)$，上排 $v-u\ge t_m-o(1)$，$\liminf(t_m-b_m)>0$。误差在内紧段上一致。无需假定两排以外的平整度。
* **两块条件。** 存在 $L,H>0$，$L+H>D$。在 $0<x<L,\ -H<w<0$ 和 $0<x<L,\ 0<w<H$ 的孔外部分，实际 $(u,v)$ 在每个内紧块上分别等于 $(0,b_m)$ 和 $(0,t_m)$，允许一致误差 $o(m^{-\theta})$，其中某个 $\kappa<\theta<1/9$，$b_m\le t_m$。只需检查 $|w|<D$ 及近墙部分。上下两块也可分别用不同宽高，只需各自的和严格大于 $D$。

若再有 [WingTraces §1](../bulk-jumps/proofs/WingTraces.md) 的实际非负平衡，上墙力为一，得分体力为 $c_m\nabla S/n^2$ 且 $0\le c_m=o(1)$，则本翼 **$|w|<D$ 的全部实际水平接触功为零**。不限制外部怎样重接，不需要 $B_x=o(m)$。这里不含 $|w|=D$ 的两条接口。

**对原模型的含义。** 取 $N/m\to l>0,\ h/g\to r>0$，通道的长排位于 $w=o(1)$。若中排的极限受力按 ChannelForce (1) 乘固定 $b>0$，前 $N$ 步的水平功以 $g$ 为位移单位时是
$$
            b\,r\,\epsilon/2>0,\qquad \epsilon=\lim Nh=rG l .
$$
因为 $g|\Delta W|^2$ 等于以 $h$ 为单位时相应量的 $h/g$ 倍。三排侧排除靠墙首个例外外都是平的，符合第一条件只需 $l>D$。保留 ChannelBlock 可动区的平移格时，宽 $l$，单侧排高 $l/2$，故只需 **$l>2D/3$** 就矛盾。若连 [ChannelScore §1](https://github.com/RunxuanMa/dyadic-separation/blob/62978dba5df68d51938fcd3c8eda972608613be0/papers/bulk-jumps/proofs/ChannelScore.md) 的整个 $4N$ 横步、两边各 $4N$ 排的背景也原样嵌入，限制为 **$l>D/6$**。用 $D$ 的单位比较排数时，一排高是 $1/(2m)$，一横步是 $1/m$。这里 $N$ 始终按可动区编号。

这排除在 (1) 下把相应规模的构型和正功平衡一起放进真实全局最优者。得分比较涉及 $E-m^{-\kappa}$ 的右迹，未构造在原间距处逐点改善的运动。若保留点位却使中排在实际平衡中的相对荷载趋零，上述正功矛盾就不成立。

## 2. 两条端排怎样读到内部

在 WingDiamond 的有限目标格上用半步 $d=1/(2m)$。两条端排在 $w=\pm a$，$a=D_m+\omega/2+O(d)$。先取小的固定 $\omega>0$，再令 $m\to\infty$。横移非负，在端排为零。斜投影 $P=v+u,\ Q=v-u$ 分别沿右上、左上非减。本文此处的 $u,v$ 均指**目标格**。在下端排横坐标 $z$ 记高度 $B(z)$，上端为 $T(z)$。

从下端经时间 $t$ 走到 $(x,-a+t)$，若
$$
                      |z-t|\le x\le z+t,                          \tag{2}
$$
且格位奇偶相合，则可先左后右走到，左端转点在 $(z+x-t)/2\ge0$。投影只在转点从 $Q$ 换到 $P$，有 $P-Q=2u\ge0$。即使没有末段也有
$$
               B(z)\le P(x,-a+t),\qquad Q(x,a-t)\le T(z).         \tag{3}
$$
第二条从上端往下读，在时间反向时把竖移取负。所用路线都在近墙的完整矩形。

下文只须对 $z_0,z_1\ge0,\ z_0+z_1<2a$ 证明
$$
                         B(z_0)-T(z_1)\le \lambda/4,
                         \qquad\lambda=m^{-\theta}.               \tag{4}
$$
这使 [WingDiamond (2)](../bulk-jumps/proofs/WingDiamond.md) 对 $c=0$ 成立，包含每条近墙路径。其定理 1 给 $I_u\le C\omega^2$，令 $\omega\downarrow0$。由于 $u\ge0$ 和权 $1/2-x>0$，得到定理中的零横移。再按该文推论 2 及 WingTraces (2) 得实际横功为零。用到的正向比较是对同一点数和整翼进行的。

## 3. 三排条件的证明

在包含 $D$ 的开区间选固定余量。取充分小的常数 $\eta>0$，在 $w=-\eta+o(1)$ 及 $w=\eta+o(1)$ 各取一条目标排。对 $z\in[0,2a]$，(2) 可取
$$
                         x=\max(|z-t|,D)
$$
再截到 $z+t$ 并取最近的区间内相合格位。这里 $t=a-\eta+O(d)$。端点本来就是相合格位，特别 $z=0$ 时取 $x=t$。如此 $|x-D|\le\eta+O(\omega)+o(1)$。

先在真实格上，距上述下方位置一个小固定邻域内，沿右上直线走到假设中的下排。每步的 $P$ 负增量至多 $Cg$，因为分离给 $e\cdot\Delta W\ge-g|\Delta W|^2/2$，而 $e\cdot W=\alpha P$。横向总偏移至多 $2\eta+o(1)$，仍在所给区间内，故 $P\le b_m+C'\eta+o(1)$。在上方邻域从假设中的上排沿左上直线走来，得 $Q\ge t_m-C'\eta-o(1)$。常数取自固定稍大紧块，独立于 $\eta$。

这些单侧界保留到目标格，另有 $o(1)$ 误差，定量核对见 §5。代入 (3)，先选 $\eta$ 使 $2C'\eta$ 小于高度差的下极限，再选 $\omega$ 充分小，得 (4) 左端严格为负。此处只对 §1 第一种条件使用严格高度差。$\square$

## 4. 两块条件的证明

只需 $0<H<D$，较高时略缩短。可将 $L$ 缩至 $2D$ 以内。把每一端按 $z\le a$ 和 $a<z\le2a$ 分成近段和远段。近段从本端走到同半边的平块，远段走到另一半边的平块。表中每次可独立选择测量位置。

| 出发端 | $z\le a$ | $z>a$ |
| --- | --- | --- |
| 下端 $B(z)$ 的上界 | $b_m+o(\lambda)$ | $t_m+o(\lambda)$ |
| 上端 $T(z)$ 的下界 | $t_m-o(\lambda)$ | $b_m-o(\lambda)$ |

证明近段时在 $t\in(a-H,a)$ 中选取与 $z$ 最近的时间，远段在 $(a,a+H)$ 中选。严格地，先把两个时间区间各向内缩固定 $\eta$，再向相应闭区间投影。各用所读平块的 $H,L$。因 $D-H<L$，可先取小 $\eta$ 再取小 $\omega$，使
$$
                  |z-t|\le \max(a-H+\eta,\eta)<L-\eta .
$$
另有 $z+t\ge a-H+\eta>\eta$。故 (2) 内可选离墙和右界有固定余量的 $x$，例如把 $|z-t|$ 提至至少 $\eta/2$ 即可。将时间取到最近实际排再选横坐标，最多损失 $O(d)$。这些点全部处在平块内的固定紧集。由 §5 得目标格上相应的高度与投影读数到 $o(\lambda)$。这就证明表中的全部四项。

两个端点不能同时在远段。同在近段时用 $b_m\le t_m$，有一个远段时两次读同一高度。于是得到 (4)。这是需要 $o(\lambda)$ 的地方。$\square$

## 5. 核对目标格取样精度

上述测量位置离墙、离孔、离 $w=0$ 和 $|w|=D$ 都有固定正余量。使用 [CollarScale §3](../bulk-jumps/proofs/CollarScale.md) 采用的 $\rho=\delta$ 版本。按 [SmoothStrip §§1–2](../bulk-jumps/proofs/SmoothStrip.md)，长排子网的仿射插值和非负单位核保留局部常值误差以及线性投影的单侧界。若构造中还对辅助盘填零，盘半径总和 $O(m^\eta/\delta)$（此处 $\eta$ 是 CollarScale 的指数），在卷积中所占比例至多 $O(m^{2\eta-2}\delta^{-4})=o(\lambda)$，使用固定外部紧块的有界性。横向修正至多 $C\rho\sup d(w)$，竖向修正至多 $C\int d(w)\,dw$，这里 $d(w)$ 是 SmoothStrip (5) 的函数。两者都至多
$$
                    C m^{\eta-1}\delta^{-4}=o(\lambda)
$$
由 CollarScale (5)。[CapTrace (3)](../bulk-jumps/proofs/CapTrace.md) 在这里直接读 $(rx,rw)$，$1-r=O(\delta)$，上述有余量的邻域对这一改动稳定。比较用的是最后整体缩放和扣宽之前的格场。故 §3 不需假设强收敛有固定速度，§4 用的是实际平块给出的定量控制。

[有限检查](channel_square.py) 逐端口核对奇偶、过墙、两块可达范围及绕路的投影求和。它不替代 (1) 或上述渐近传递。
