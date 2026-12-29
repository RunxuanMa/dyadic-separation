# 正孔和真实体力下的幂次压力界

本篇把 [GrowingFace](GrowingFace.md) 的孔尖截力用于真实得分压力。先在收缩尺度上保留实际体力项，然后用 [SignedPorts](SignedPorts.md) 和 [ExteriorMesh](ExteriorMesh.md) 对孔尖内外分别求和。结论为一条带上墙力的上界。它仍允许连续损失承担第一层急降。

## 1. 结论

采用 [VerticalCone](VerticalCone.md) 的全局最优者，可取闭值或右迹，固定小正孔面积紧带，$g=m-\alpha k\asymp m^{-1}$，$\ell=m-\sigma$，$\sigma\asymp m^{-2}$，$d\le\ell^{\epsilon_*}$，$\epsilon_*<1/40$ 取自 [EdgeDecay](../../paths/EdgeDecay.md)。孔按当前 $\alpha n/\ell^2$ 取，极点高度 $w=\pm D$。密墙水平。取实际非负平衡，不加力偶，不归一化，记
$$
   F=\sum |f_i|,\quad M=m^2\max |f_i|,\quad X=B_x+F,\quad Y=B_y+F,\qquad
   P_*=X/m^2,\quad L=\log(2m),\quad l=\log(2L),\quad W=\sqrt{dLl/m}.
$$

**定理 1**　固定任意 $0<\zeta<1/100$，$0<\eta<\zeta/2$。取孔尖横半径
$$
            m^{-1/18}d^{1/6}\le a\le m^{-\zeta},\qquad
            4\rho=\lambda a^2
$$
其中 $\lambda>0$ 充分小且固定。则有
$$
 \boxed{\begin{aligned}
      P_*&\le C_{\eta,\zeta}
           \left(\frac{d^2m^\eta}{m a^6}Y+W a^3 M\right),\\
      Z(a,\rho)&:=\sup_{\big||w|-D\big|\le4\rho}
                       \lambda_m(w)\{|\xi|\le4a\}
         \le C_{\eta,\zeta}\big(M a^3+d^2 a^{-8} P_*+m^{-2}Y\big).
 \end{aligned}}                                                     \tag{1}
$$

**推论 2**　任给 $\epsilon>0$，有
$$
              B_x\le C_\epsilon m^{4/3+\epsilon}d(Y+M).           \tag{2}
$$
若 $M\le C_0Y$，还有
$$
          \boxed{\quad B_x\le C_{\epsilon,C_0} m^\epsilon
              \left(m d^2Y + m^{4/3} d\,Y^{1/3} M^{2/3}\right).\quad}      \tag{3}
$$
特别地，自应力可取 $M=0$。真实得分梯度有 $M=O(1),\ 1\lesssim F\le1$，下界由齐次恒等式和高分得到。故在正则点，
$$
               p\le C_\epsilon m^\epsilon
            \big(m d^2(1+B_y)+m^{4/3}d(1+B_y)^{1/3}\big).          \tag{4}
$$
这里 $p=-t F'_n(t)/n^2=B_x+B_y-F_n(t)/n^2$。

由 (1) 取最小 $a$ 得 (2)。为证 (3)，$Y=0$ 时用 [IntegerPaths (2)](IntegerPaths.md) 即可。否则令 $\bar M=\min(M,Y)$，用 $C_0$ 调整常数。取最小 $a$ 乘 $(Y/\bar M)^{1/9}$，过大则取最大 $a$，$\bar M=0$ 时也取最大 $a$。若截到最大 $a$，则 $\bar M\le Y\,m^{-1/2}d^{3/2}a^{-9}$。代入两项，先选 $\zeta<\epsilon/20$，再选 $\eta$，吸收对数即得。

## 2. 截力和几何输入

孔顶切平面和一致正曲率给出两类有缓冲的外部区域。第一类是 $|w|\ge D+\rho/2$，第二类是
$$
          |\xi|\ge a/2,\qquad \big||w|-D\big|\le 16\rho .
$$
两者离孔均至少 $c a^2$，第二类取 $\lambda$ 足够小。使用 [MovingDisks (1)](MovingDisks.md)，可在两者同时取
$$
         A=C_\eta \frac d{m a^4},\qquad
         B=C_\eta\frac{d m^\eta}{a^2},\qquad r=1/A .              \tag{5}
$$
确实对 $\delta=c a^2$ 可取 $\beta=1/2$。有
$$
         B=o(r),\qquad r L=o(m\rho),\qquad
         \sqrt{\sigma B}=O(A),\qquad m\rho A=O(B).
$$
此外 $m H_*^2\le a$，其中 $H_*=m^{-4/7}(d L)^{1/7}$。

在 [GrowingFace 定理 1](GrowingFace.md) 取 $h=4\rho$，有
$$
         \Lambda=\max(1/h,B/a,mA)\le C_\eta d a^{-4}
                                       \le m^{2/5}.
$$
用到 $a m^\eta=o(1)$。由 [StartingCuts (1)](StartingCuts.md)，$\tau=\sqrt{d/(ma)}=o(a^3)$，两次起始项均至多 $C(M a^3+m^{-2}Y)$。矩形内体力总和按分离至多 $CM a^3$。故得 (1) 第二行。这里起始截线取在孔顶之下或孔底之上，没有把它的竖力设为零。

## 3. 外带和链组

用 [ChainTransport §§2–4](ChainTransport.md) 的共同通道、参考高度 $z_P$、端口和夹层。先处理 $||w(z_P)|-D|>\rho$ 的链。由孔内排除及 $m\rho\gg1+\sqrt d$，这些链在 $|w|\ge D+\rho/2$。在第一类外部区域，每条这样的链满足
$$
               \sup|y_P-\alpha j_P|\le C(A+\sqrt{\sigma B})\le C A .
$$
事实上圆盘横投影总长 $O(B)$，沿链回到无例外点用 [ChainBlocks (5)–(6)](ChainBlocks.md)。在这些链的高度范围，把例外盘投影加上下各二十排。至多 $O(B)$ 条链的排号在所删处，每条用该文 (7) 付 $C A Y$。剩下的连续好带至多 $C B$ 个。在每个好带中从首链到末链用该文 (8) 的实际位移测试，端链振幅换成 $C A$，所有开部位移也由 (5) 控制。端口斜力、上下墙力和体力均可按 $Y$ 计，右墙非正。这批链总费用即为
$$
             \sigma\sum_{\rm outer}r_P\le C B A Y.                 \tag{6}
$$
仅需在首末排外再留定宽缓冲，外部区域的边缘无须垂直移动 $O(B)$。本处不需要 [OuterTransport](OuterTransport.md) 对更小的振幅 $H$ 做的细估。

其余为上下两组。按 [PortPressure §2](PortPressure.md) 在每组各链上用 $V_P=y_P-\alpha j_P$ 测试竖平衡。每组不遇水平墙，链和组内各开夹层合计的体力模之和至多 $C M\rho$，由分离及链高范围即可。于是
$$
       2\sigma\sum_{\rm two\ groups}r_P\le
         \sum G^V_{PQ}+\text{未配对口}+C H_* M\rho .              \tag{7}
$$
对未丢弃且 $N\le\eta_1$ 的好层按 PortPressure §2 作全宽测试。详细地，两端基准差的平移误差至多
$C H_*M\rho+C(d/m+m\sigma)Y$，由 [ChainTransport (7)](ChainTransport.md)。该文 (8) 中的 $\omega$ 在这个体力项可取 $C H_*$，因两端实际位移有此界，且 $\omega^2=O(1/m)$。将 (11) 的体力费用求和，利用 $\sum h_{PQ}\le C m\rho$ 及 $\sum h_{PQ}N\le C m d$（$h_{PQ}$ 是向上取整的层距），这些层合计至多
$$
              C\left((d/m)Y+H_* M\rho+(d/m) M\right).             \tag{8}
$$
特别地，未在整个方形上按 $H_*$ 乘总得分梯度。

## 4. 剩余端口与吸收

用 ExteriorMesh 的 $\chi$。剩余的配对及未配对口，外侧 $1-\chi$ 部分由该文 (1) 及 (5) 合计至多
$$
                         C B A Y+C m A^4 X .                      \tag{9}
$$
内侧 $\chi$ 部分，对未丢弃坏层用 SignedPorts (2)。对另外丢弃的 $O(\sqrt d+L)$ 层及未配对口，支撑中每口竖力至多 $Z=Z(a,\rho)$，因该侧出边通过同一水平截线。总得
$$
    C W(Z+H_*Y+ M a\rho)+ C(d/m)Z
                   +C H_* M a\rho+C(\sqrt d+L)H_* Z .             \tag{10}
$$
有 $(\sqrt d+L)H_*=o(W)$，$W H_*=o(1/m)$，$H_*=o(W a)$，$d/m=o(W a^3)$。结合 (6)–(10)，用 IntegerPaths (1) 中 $\sigma(B_x-\sum r_P)\le C Y/m$，可得
$$
             P_*\le C\{ B A Y+ W(Z+a^3 M)+m A^4 X\}.
$$
代入 (1) 第二行。需吸收的两项系数至多
$$
     C_\eta\left(W d^2 a^{-8}+\frac{d^4}{m a^{16}}\right)
       \le C_\eta\left(m^{-1/18}d^{7/6}\sqrt{Ll}
                            +m^{-1/9}d^{4/3}\right)=o(1)
$$
即使把 $d$ 的指数放到 $1/40$ 也成立。代回 $BA$ 即证 (1) 第一行。$\square$

## 5. 对第一层窗口的含义

取 [WindowSum](WindowSum.md) 的开窗 $u<E<v$，在其中只计 $d\le D_1$ 的正则部分 $U$。换元 $d\log t=g^2\,dE/(2\ell)$，由 (4) 和 Hölder 得
$$
 \boxed{\quad \frac1n\int_{t_m(U)} -F_n'(t)\,dt
   \le C_\epsilon m^\epsilon
        \big(D_1^2\,Q_U+m^{1/3}D_1 |U|^{2/3}Q_U^{1/3}\big),\qquad
               Q_U=\int_U(1+B_y)\,dE .\quad}                       \tag{11}
$$
$D_1\le\ell^{\epsilon_*}$ 时使用，或在略小的指数上统一取值。可测选择见 IntegerPaths §2。取 $D_1$ 为足够大常量时，(11) 适用于窗口初始一个固定单位的归一化损失。即使 $B_y=O(1)$，现有窗宽可和性也不保证 $m^{1/3+\epsilon}(v-u)=o(1)$。因此 (11) 是对连续损失的一部分上界，尚未和开窗总损失分离。
