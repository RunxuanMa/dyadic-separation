# 短通道迫使真实完整带在指定方向上有位移变化

[ChannelRelay](ChannelRelay.md) 的第一个检验读整理网的有限端排。本篇把一个必要条件写成**原最优者的宏观位移**的不等式。还给出当近墙区无法转走负标记时，力必须继续走到哪里。

## 1. 在真实完整带上量一次

沿用 ChannelRelay 的假设及 $z<X-2D$。在上、下两片完整带分别使用同样的向内坐标 $t$ 和标量 $b$：
$$
           (t,b)=(-w,-v)\quad\text{上侧},\qquad
           (t,b)=(w,v)\quad\text{下侧}.
$$
这里 $t<-D$，$v$ 是向上位移的宏观极限。各自从近墙量 $x\ge0$。取前缀 $0\le x\le L<X-D$。在完整带 $u=0$，故两条向内投影都非减，$b$ 在 $|dx|\le dt$ 的锥内非减。特别
$$
                   \mu=(\partial_t-\partial_x)b\ge0
$$
是局部有限测度。可令 $b$ 在竖墙上作偶延拓，两个导数不等式仍成立。以下在 $x=0$ 处会用这种延拓。

固定非负光滑函数 $\varphi$，紧支于 $(1,2)$，积分为一。定义
$$
 \begin{aligned}
       M_\rho(L)&=\frac1{2\rho}
       \int_{0\le x\le L} \varphi\!\left(\frac{-D-t}{\rho}\right)d\mu(x,t),\\
       M(L)&=\lim_{\varepsilon\downarrow0}\liminf_{\rho\downarrow0}
                           M_\rho(L+\varepsilon).
 \end{aligned}                                                       \tag{1}
$$
$L$ 端从右留余量。可以为无穷。该量测的是下一个更靠内、也更靠墙的格位比原来高多少。常值区内为零。若 $b$ 只有 $x+t$ 的依赖，也为零。

**定理 1。** 上、下分别有
$$
                         Z_z(0+)\le e^{2KD}M(z+D).                 \tag{2}
$$
这里 $Z$ 对各自从中央向外、向右的射线读取，按 ChannelRelay 的方式反射。在 $d<D$ 处闭合时得到同时成立的限制
$$
 \boxed{\quad
     \min\{M_{\text{上}}(D+d),M_{\text{下}}(D+d)\}
             \ge e^{-2KD} y_*>0 . \quad}                          \tag{3}
$$
故即使各片平移格很短，只要其中一侧真实完整带在这一前缀上满足 $M=0$，便不能在 $d$ 闭合。若两边在某一开邻域都接近平移，这里仍须检验 (1) 的**平均增量**，不能用存在常值边界迹代替。证明不使用完整带内横力有界的条件。

## 2. 一次有符号求和

取固定充分小 $\rho$，在 [SameTransfer §4](../bulk-jumps/proofs/SameTransfer.md) 中用 $\omega=3\rho$。先在有限目标格工作。对 $\rho<-D-t<2\rho$ 的每一条候选端排以及邻排，有 $u=0$，斜步标量非减。用 $b_h$ 记 [CapTrace (3)](../bulk-jumps/proofs/CapTrace.md) 的相应标量，取整体缩放前的值。它在固定带上强 $L^1$ 收敛到 $b$，见 [WingDiamond §2](../bulk-jumps/proofs/WingDiamond.md) 的取样证明。此处只用固定 $\rho$，两种位置调整都趋于恒等。有限端排也可沿竖墙偶反射，反射把两个斜步交换。

在任一候选端排取一对相邻同排格位 $(x,t),(x+2h,t)$。下一排的 $(x+h,t+h)$ 同时高于两者或相等，故
$$
 (b_h(x,t)-b_h(x+2h,t))_+
       \le b_h(x+h,t+h)-b_h(x+2h,t).                              \tag{4}
$$
设 $f\ge0$ 是稍大完整开带内的光滑紧支测试。对所有格位按面积求和，
$$
 2h^2\sum_{(y,t)} f(y,t)
       \frac{b_h(y-h,t+h)-b_h(y,t)}h
                         \longrightarrow \int f\,d\mu .           \tag{5}
$$
这是把第一项平移回去后，对 $f$ 取差商。格基胞面积 $2h^2$，一项也不丢。只用强收敛，无需导数收敛。

取 $L=z+D$ 和足够小的固定 $\varepsilon>0$。令
$f(x,t)=\chi(x)\varphi((-D-t)/\rho)$，$0\le\chi\le1$，在 $[0,L+\varepsilon/2]$ 上为一，右端支撑不超过 $L+\varepsilon$，左端在负侧留小量。令 $D_h(t)$ 为端排从墙至 $L+\varepsilon/2$ 的全部下降步之和。由 (4)–(5)，
$$
 \limsup_m
 \frac{\sum_t h\varphi((-D-t)/\rho)D_h(t)}
      {\sum_t h\varphi((-D-t)/\rho)}
                       \le \frac1{2\rho}\int f\,d\mu .
$$
分母趋于 $\rho$，因每隔 $h$ 就有一排，各排各自从第一对实际格位开始。左端支撑缩至墙即可得到上界 $M_\rho(L+\varepsilon)$。这里对支撑递减的闭集用测度的上连续性，保留 $x=0$ 也无妨。每次取平均中的一条不高于平均的端排。

## 3. 为什么可以选这条端排

此处把 [WingSorting §1](../bulk-jumps/proofs/WingSorting.md) 的两端排放在 $\pm a$，$a$ 是刚选出的排的绝对高度。检查改动之处如下。

* 对固定 $\rho$ 及充分大的 $m$，$D_m+\rho/2<a<D_m+5\rho/2$。同一个 $\omega=3\rho$ 的中带仍在外面留有缓冲。两个端排的横移都是零，所有近墙斜步和横步满足原来的投影条件。两边格位奇偶类可不同。
* 只改 $|w|<a,\ x+|w|\le X$，距扣宽处仍有固定余量。有限整理的逐点等号证明不变，选择较小的一边时另一端只作固定边界。原来用以控制 $sA-B$ 的下界在 $a<1.01D$ 时一致。由同一点数的得分比较，整理带的损失上界仍是 $C\omega^2+o_\omega(1)$，与所选排无关。整理前后全部内部值的一致界由两条向右的斜线到外部给出。
* 因而每列固定的 $\rho\downarrow0$ 可先逐次令 $m$ 充足大，再选慢对角，使整理格强收敛到同一宏观场，且所选端排值未变。此处 $a\to D$，所以 ChannelRelay §3 的列位置与时间换算均不变。

若 $\liminf_{\rho\downarrow0}M_\rho(L+\varepsilon)$ 有限，沿实现它的子列做上述选择。ChannelRelay (2) 的 $C(L)$ 不超过这里选到的全部下降和的上极限，因为任意充分小的前缀扩大量都小于 $\varepsilon/2$。该文 (3) 遂给 (2)，最后令 $\varepsilon\downarrow0$。无限的情形无需估计。上下两个选择可分开做，左端 $Z_z(0+)$ 固定取自原有的同一份实际力网。$\square$

## 4. 近墙区没有闭合时仍能检验

设 $0<l<D$ 在正开口初段内，$L_0$ 满足 $l<L_0<X-2D$。若 $M_{\text{上}}(D+L_0)=0$，则对 $l<x<L_0$，
$$
              Y_H^-(x+)\ge e^{-K(x-l)}Y(l-).                      \tag{6}
$$
确实对 $l\le z<L_0$，由 (2) 斜线 $Z_z(0+)=0$。在中央线上用 $H,A$ 这一对的同侧负部比较，$Y_H^-$ 就没有下降原子。非原子部分用 SideChords，左端 $U(l-)=0$。下端有相同条件时，(6) 里的 $Y_H^-$ 改为 $Y_H^+$。

因此在相应的几乎处处 $x$，由 [ChannelRelay (4)](ChannelRelay.md) 还得 $Q(x,0+)-Q(x,0-)\ge e^{-K(x-l)}Y(l-)$。下端对应 $P=v+u$ 的上减下。如果上下条件同时具备，则整个区间两投影都有相同的正下界，结论可越过 $x=D$，无需在那里延用 CenterWave 公式。这里只把负标记推到更远的地方。靠孔剩下的地带仍需单独处理。

## 5. 用闭合点本身把常数降下来

在 [ChannelClose](ChannelClose.md) 推论 2 的情形，令 $Y_d=Y(d-)$。下面加强 (3)，没有传播指数的损失：
$$
 \boxed{\quad
  0<Y_d\le 2\Lambda\{d\}U(d+)
      \le \Lambda\{d\}\min\{M_{\text{上}}(D+d), M_{\text{下}}(D+d)\}.
 \quad}                                                           \tag{7}
$$
确实，在 §2–3 的上端选择中，固定 $L=D+d$。由 [DropTransport (2)](../bulk-jumps/proofs/DropTransport.md)，在整理格上半，$2u(x,w)$ 至多为从墙至 $x+a-w$ 的全部下降步之和。对足够小的固定 $\varepsilon>0$，取 $d<x<d+\varepsilon/4<D$，$0<w<\varepsilon/4$，沿慢对角充分靠后即有 $x+a-w<L+\varepsilon/2$。因此 §2 的 $D_h$ 控制整个小矩形。慢对角的强极限、中央强迹、水平右值依次给
$$
        2U(d+)\le\liminf_{\rho\downarrow0}M_{\rho,\text{上}}(L+\varepsilon).
$$
先作固定 $\varepsilon$ 的选择，后令它趋零。对下半取另一条慢对角。两次得到的是同一个 $U(d+)$。首个不等式用 ChannelClose (3)。这也说明第一深窗有正中央横功时，**一侧**完整带的相应 $M$ 在 $2D$ 为零就已经矛盾。

(7) 控制指定方向的总变化。[ChannelRelay (3)](ChannelRelay.md) 还能要求其中的正量来自比较端排上总宽趋零的步。不能由宏观极限光滑就认定这批步没有贡献。例如以半格步 $h=1/(2n^2)$ 取 $b_n(x,t)=\lfloor n(t-x)\rfloor/n$，沿两个向内格步非减，一致收敛到光滑的 $t-x$。在 $t=0$ 从 $0$ 至 $1$ 的偶列上，共有 $n$ 个下降步，每步 $1/n$，宽度之和 $1/n$，总下降为一。该例只检验这两个投影条件。
