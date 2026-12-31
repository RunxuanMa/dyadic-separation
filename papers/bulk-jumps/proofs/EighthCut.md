# 把体力项的压力指数降至八分之一

处理 [WallThreshold](WallThreshold.md) 的第一深窗实际平衡。对上墙力的系数保持不变，体力项中的 $5/32$ 可以降为 $1/8$。两处改动是对夹层误差作中间尺度估计，并在横向截段接近局部高度时仍保留固定的幂次余量。这给出全部合格网格、每个点数的逐点界。它还不足以和 [PowerLayers (1)](PowerLayers.md) 合并推出逐点上墙力发散。

## 1. 结论

取固定充分小正孔紧带，$g\asymp m^{-1}$，$\ell=m-\sigma$，$\sigma\asymp m^{-2}$，$d\le D_0$，$D_0$ 固定。定向密墙水平，在实际闭值或右迹全局最优者上用任意非负平衡，不加等高力偶。沿用
$$
 M=m^2\max_i|f_i|,\qquad F=\sum_i|f_i|,\qquad
 Y=B_y+F,\quad X=B_x+F,\qquad P_*=X/m^2 .
$$

**定理 1**　对每个固定 $\epsilon>0$，有
$$
 \boxed{\qquad B_x\le C_\epsilon m^\epsilon
                      (m^{9/8} M+mY).\qquad}                      \tag{1}
$$
对正则点的任一真实得分平衡，在 $E\in[1.28,1.31]$ 有
$$
   p=-t F'_n(t)/n^2\le C_\epsilon m^\epsilon(m^{9/8}+m B_y),
     \qquad D'(E)\le C_\epsilon m^\epsilon(m^{1/8}+B_y) .          \tag{2}
$$
这里 $D$ 取相对归一化损失，除数为 $n$。常数也可依赖上述固定参数。没有使用 $mg\le.51$。

**推论 2**　[PowerLayers 定理 2](PowerLayers.md) 的压力和完整匹配结论 (2)–(3)，包括密度一及幂次例外数的相应说明，对
$$
                     1/8<\nu<\xi<\kappa'<\gamma<1/6
$$
成立。这里 $\kappa'$ 代该文的 $\kappa$。若只取 $B_y>m^\nu,\ p>m^{1+\nu}$ 两个下界和完整匹配，直接用 (2) 及 PowerLayers §§2–4 即可。若还要 $p\le C m B_y$，须用下文 §4 对 [TipBalance](TipBalance.md) 的改动。

## 2. 夹层高度费用

在 [GapSquares](GapSquares.md) 的假设及记号下，其 (2) 右端的
$$
                  m^{-2/3}A^{2/3} H_1
$$
可换为
$$
                  m^{-1/2}A H_1,\qquad H_1=\sum_{p,q}\sqrt{q-p}.    \tag{3}
$$
两个估计可取较小者。只需在该文 (9) 已有的实际路线界中，对 (4) 的 $(q-p) A^2$ 项用
$$
             \min(x,m^{-2/3}x^{1/3})\le m^{-1/2}\sqrt{x}.
$$
在 $x\le1/m$ 和 $x\ge1/m$ 分别取前、后一项即可。其余部分不变。这里保留单个夹层的比较到最后再对 $\sqrt{q-p}$ 作和。

## 3. 各尺度

选 $0<\zeta<1/1000$，$\kappa=\zeta/10$，令
$$
          \lambda=1/8-10\zeta,\qquad a_0=m^{-\lambda}.
$$
按 [FirstUnit §§2–3](FirstUnit.md) 分组。该文定理 1 只陈述到 $11/96$，下面核对所需各步。$L=\log(2m)$，$l=\log(2L)$。允许隐含常数依赖 $\zeta$。每层 $a=m^{-z}$，从最外尺度 $a_J\in(m^{-\zeta}/2,m^{-\zeta}]$ 到 $a_0$。取横切尺度
$$
             b=m^{-w},\qquad
             w=\min(2z-\zeta/2,\lambda),\qquad u=w-z .
                                                                  \tag{4}
$$
于是 $m^{-1/8}\le b\le a$ 且 $a^2/b\le m^{-\zeta/2}$。内块横长 $U\asymp mb$，排数上界 $R\asymp ma^2$。工作区加宽后仍在距孔至少 $c a^2$ 处，理由同 FirstUnit §3。横向分块数 $O(m^u)$，有界重叠。

先处理第一组内口、逐层好夹层的全宽测试和最外区域。如 FirstUnit §2，$m H_*^2\le a_0$ 由 $\lambda<1/7$，其中 $H_*=C m^{-4/7}L^{1/7}$。起始项中 $(ma_0)^{-1/2}=o(a_0^3)$。第一组内口用 [SignedPorts (2)](SignedPorts.md) 及 [ClampedCuts (2)](ClampedCuts.md)，其中
$$
     m^{-1/2}a_0^{-4}=m^{-40\zeta},\qquad
     m^{-1/2}a_0^3=m^{-7/8+30\zeta}.
$$
故含 $P_*$ 项仍可吸收。单口的 $O(L H_*)$ 及体力估计中的 $H_*a_0^3$ 均小于相应的 $m^{-1/2}$ 及 $m^{-1/2}a_0^3$。全宽好层及最外区域只用 $a_J$ 和 $m a_0^2\to\infty$，同 FirstUnit (4) 得这部分合计
$$
             O_\zeta(m^{8\zeta}(m^{-1}Y+m^{-7/8+30\zeta}M))
                                  +o(P_*).                        \tag{5}
$$

中间层各工作区的截力加体力用 [SmallCuts (1)](SmallCuts.md)，
$$
          \mathcal Z=C_\zeta(M b a^2+ L b^{-4}P_*+m^{-6}Y).
$$
局部 $A=C m^{-1}a^{-4},\ B=C m^\kappa a^{-2}$。适用 FirstUnit (7)，因为 $u\le z$，$6z+2\kappa<1$。各局部 $B_i^2=o(R)$，$\sigma B=O(A^2)$，$UA\gtrsim1$，$Q_i=o(1)$，$(m Q_i)^{2/3}=o(U)$，最后一项由 $5z+u<1$。有 $H_*^2=O(U\sigma)$，因为 $w\le\lambda<1/7$。仅在 $z\le1/16$ 时用 $A^2=O(U\sigma)$，此时 $9z+u<1$。

按 FirstUnit (8) 及 [MarkedWork (2)](MarkedWork.md) 估计中间层，
$$
       \mathcal D\mathcal Z+
         \sqrt{\mathcal L Y\mathcal Z}+\sqrt{\mathcal P YP_*}.
                                                                  \tag{6}
$$
以下 $\mathcal D,\mathcal L,\mathcal P$ 均省略统一的 $O_\zeta(m^{3\kappa})$ 因子。对两个根号按 WallThreshold §2 逐块求和，第一个取 Cauchy 后只付一次块数，第二个按全局 $X$ 付两次。得
$$
      \mathcal L=m^{-2+4z+u},\qquad
      \mathcal P=m^{-2+7z+3u}.
$$
对直接费用，$z\le 1/16$ 用 SlidingPorts，得 $\mathcal D=m^{-1+6z}$，已包含 $O(L m^u A)$ 单口。$z\ge1/16$ 用 BrokenPorts 及本篇 (3)，得
$$
 \begin{split}
 \mathcal D={}&m^{-3/4+2z}+m^{-1+3z+u}+m^{-1+3z}+m^{-2+12z}\\
               &+m^{-1+4z+u}+m^{-1-2z+u}+m^{-1+4z}.
 \end{split}
$$
前四项照 FirstUnit (10)。第五项含单口及 (3)，用 $H_1\le C\sqrt{mL}$ 在每个工作区各自计费，第六项用 $m^u R\sigma$，第七项用 $\sum B_i^2/m$。

对这些幂有
$$
 \begin{array}{ll}
  \mathcal D b a^2\le C m^{-7/8+10\zeta},&
  \mathcal D b^{-4}\le C m^{-40\zeta},\\
  \mathcal L b a^2=m^{-2+z},&
  \mathcal L b^{-4}+\mathcal P\le 2m^{-2+8\lambda}.
 \end{array}                                                       \tag{7}
$$
例如外段的第一指数是 $-1+4z-w$，其最大值在 $z=1/16$。内段 $w=\lambda$，第一项的对应指数为 $-3/4-\lambda$，第五项为 $-1+z$。其余各式只需代入区间端点。全部线性检验见[有理重放](../certificates/eighth_cut.py)。

在 (6) 中吸收 $\mathcal D L b^{-4}P_*$，对含 $P_*$ 的根号使用 Young 不等式，每层可留 $m^{-\zeta}P_*$。体力与上墙力的混合项用
$$
        \sqrt{m^{-2+z} YM}\le (m^{-7/8}M+m^{-1}Y)/2 .
$$
把 $O(L)$ 层相加，连同 (5)、剩余横流的 $O(Y/m)$，得到
$$
        P_*\le C_\zeta m^{50\zeta}(m^{-7/8}M+m^{-1}Y).
$$
选 $50\zeta<\epsilon$ 得 (1)。用 [FirstUnit §1](FirstUnit.md) 的正则恒等式、$F+M\le C$ 和 $ng^2/(2\ell)\le C/m$ 得 (2)。$\square$

## 4. 高压处的整链功

取 $1/8<\nu<1/6$，$\eta=(\nu-1/8)/4$。在 TipBalance 定理 1 的其余条件下，若 $M\le C_*m^{-\nu} Y$，则该文 (1) 的两条功界和 $B_x\le C mY$ 均成立，第一式用这里的 $\eta$。

照该文除以 $Y$ 后令 $Y=1$，取 $\zeta=\eta/100$。用 (1) 的 $\epsilon=\zeta$ 得 $P_*\le C m^{-1+\zeta}$。按 TipBalance §2 向外延伸到固定半径。本节在 (4) 中取
$$
                     \lambda=1/8-3\eta/4 .                       \tag{8}
$$
$10\zeta\le3\eta/4\le.01$，故 §3 各幂检验仍成立，(7) 中 $10\zeta,40\zeta$ 分别换成 $3\eta/4,3\eta$。在 $a_i\ge m^{-\zeta}$ 处，TipBalance (3)–(5) 原样成立，只需要 $8\zeta-1+\zeta<-\nu$ 及 $X=O(m^{1+\zeta})$。该文 (6) 的第一组体力费 $M H_*a_0^3$ 小于下面计入的 $m^{-1/2-3\lambda-\nu}$。

对全部坏层和单口只使用截断到固定半径的各层费用。第一组 $\chi_0$ 的三项先不计对数为
$$
          m^{-1/2-3\lambda-\nu},\qquad
          m^{-1/2+4\lambda-1+\zeta},\qquad m^{-1/2-4/7}.
$$
于是第一项是 $m^{-1-7\eta/4}$，第二项至多 $m^{-1-3\eta+\zeta}$。中间层 (7) 两项新余量分别给
$$
        m^{-7/8+3\eta/4-\nu},\qquad m^{-3\eta}P_* .
$$
根号项分别按
$$
         m^{-1+(\lambda-\nu)/2},\qquad
         m^{-1-3\eta+\zeta/2}
$$
估计。加上 $m^{3\kappa}$ 和固定次对数后各项仍为 $O(m^{-1-\eta})$。固定半径至 $m^{-\zeta}$ 的外段按 TipBalance (8)，有更大的固定余量。最后该文 §§4–5 仅用固定外部完整及 §2 固定半径的截力和功界，照用即得结论。本节只需这些局部费用的 $O(m^{-1-\eta})$，未把估计总压力时的 $O(Y/m)$ 计入两尖。$\square$

**限制。** 对保持本证明的最内层处理，扩大 $\lambda$ 会使 $m^{-1/2}a_0^{-4}$ 不能吸收。此项来自实际竖截力所含的水平压力。若只在 (7) 改善夹层费用，仍有这一限制。
