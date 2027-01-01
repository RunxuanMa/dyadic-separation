# 不必先找到闭合点的中央横功上界

[ChannelEnd](ChannelEnd.md) 在 $d<D$ 使用两条臂。以下改用整个中央截面的力分配，不预先区分闭合位置。另一条证明见 [ChannelClose](ChannelClose.md) 和 [ChannelBand §5](ChannelBand.md)，后者把两端总和改进为较小者，并精确定位到一个截力原子。只要 [AllWings (1)](../bulk-jumps/proofs/AllWings.md) 的第一深窗得分比较和 [WingTraces §1](../bulk-jumps/proofs/WingTraces.md) 的实际归一化平衡同时成立即可。允许任意多排接力、竖力有原子、任一固定 $G=\lim mg>0$。

## 1. 直接以完整带为输入

在一翼用 $a_0=1/2-R$ 记中央线可能有水平力的右端。$\Lambda$ 是中央截口的竖力，$m_0=\Lambda([0,a_0])\le1$。两翼各自计算，两个 $m_0$ 的和至多为一。$\pi(x)\,dx$ 为本翼中央线上实际水平接触功，$P=v+u,\ Q=v-u$。取足够大的固定位移界，$K=4BG/s$ 如 [ChannelRelay](ChannelRelay.md)。

上下端使用 [ChannelBand (1)](ChannelBand.md) 的同一个 $\varphi$，设
$$
 {\cal B}=\lim_{\varepsilon\downarrow0}\liminf_{\rho\downarrow0}
      \left[M_{\rho,\text{上}}(2D+\varepsilon)
                  +M_{\rho,\text{下}}(2D+\varepsilon)\right].         \tag{1}
$$
两边必须在**同一厚度**相加后再取下极限。$M_\rho$ 只读 $D+\rho<|w|<D+2\rho$ 内原位移极限在指定斜向的变化。横坐标从同一面竖墙量起。

**定理 1。** 在 $0<l<D$ 记
$$
        Y_H^-(l-)=s\int (u_-(l-)-\zeta)_+\,d\gamma_{l-}(\zeta).
$$
则有以下第一式。若 [WingDiamond](../bulk-jumps/proofs/WingDiamond.md) 的横移积分 $I_u>0$，特别是当本翼开带内有正水平功时，还有第二式。
$$
 \boxed{\begin{aligned}
   \int_0^D e^{-K(D-x)}\pi(x)\,dx
       &\le m_0{\cal B},\\
   e^{-K(D-l)}Y_H^-(l-)+\int_l^D e^{-K(D-x)}\pi(x)\,dx
       &\le \Lambda([l,a_0]){\cal B}.
 \end{aligned}}                                                  \tag{2}
$$
第二行对另一侧阈值 $Y_H^+$ 同样成立。若 $\mathcal B=\infty$，右侧按无约束理解。上界本身无需先证 $d<D$。$\mathcal B=0$ 排除整个 $0<x<D$ 的中央横功。尾段 $x\ge D$ 的功和完整排本身的功都未计入左边。

对 [ChannelExit (6)](ChannelExit.md) 的三排模型取 $0<l<D$，$\epsilon$ 为 $N$ 乘通道额外高度的极限，$b$ 为保留的荷载倍数，$r$ 为原通道的位移单位与 $g$ 之比，$S=1+\epsilon/s$。在这一段宏观两侧横移均为零时，
$$
       \Lambda([l,a_0]){\cal B}
              \ge e^{-K(D-l)}\,sbrS(S-1)/2 .                     \tag{3}
$$
若前段有额外的横力份，仍可用原通道的份给负部作下界。单用总功也有 $m_0{\cal B}\ge e^{-KD}br\epsilon/2$。这两次检验的左端有重合，不相加。

## 2. 有限端排控制近墙的横移与远一点的开口

在 [WingSorting](../bulk-jumps/proofs/WingSorting.md) 整理的有限格上，端排高度 $w=\pm a,\ a\to D$。用 $b_i=v(ih,-a),\ t_j=v(jh,a)$，$h$ 为半格步。固定小的 $\varepsilon>0$，记从墙至 $2D+\varepsilon/2$ 的两笔费用
$$
         D_b=\sum_i (b_{i-2}-b_i)_+,\qquad
         D_t=\sum_j (t_j-t_{j-2})_+,\qquad A=D_b+D_t .             \tag{4}
$$
这里每笔按本排格位取前一项。沿慢对角列使 $A$ 收敛至 $A_*$，可先假设有界。下一节先用 $A_*$ 证明估计。

若 $I_u=0$，横移在 $\mathcal D$ 内几乎处处为零，由 [WingDiamond 推论 2](../bulk-jumps/proofs/WingDiamond.md) 知第一式左端为零。以下取 $I_u>0$。由该文 (2)–(3) 取 $c=0$ 的逆否，对慢对角上充分大的网总有
$$
                    i_0h+j_0h<2a,\qquad b_{i_0}>t_{j_0}.          \tag{5}
$$
此处及下文对角列均先选固定带宽再取足够大的网，保留该比较所需的误差界。端排允许像 ChannelBand §3 那样选取。取任一极小固定 $\delta>0$，$4\delta<\varepsilon/2$。在 $D+\delta<x<D+2\delta$ 的内段和离中央线充分近的两侧，每个向右斜着追到下端或上端的横坐标都在 $[2a,2D+\varepsilon/2]$。准确地，下端为 $x+a+w$，上端为 $x+a-w$，取 $|w|<\delta/4$。其列号 $i,j$ 不小于 $i_0,j_0$，从而
$$
       Q(x,w)\ge b_i\ge b_{i_0}-D_b,\qquad
       P(x,w)\le t_j\le t_{j_0}+D_t .
$$
这两个投影界是端排直接沿直斜路给出的。故在该横区间，取强极限和上下迹后有
$$
                  P_+(x)-Q_-(x)\le A_*\quad\text{几乎处处}.       \tag{6}
$$
另在 $0<x<D+2\delta$，由 [DropTransport (2)](../bulk-jumps/proofs/DropTransport.md)，有限整理格上两半分别有 $2u\le D_b,D_t$，只需上面相同的小高度邻域。上半使用 $-v$。取强极限，利用水平单调性，可在此开段**每个**点读
$$
                            2u_\pm(x+)\le A_* .                    \tag{7}
$$

## 3. 受力如何分摊

在中央线沿正向用下侧阈值 $Y=Y_H^-$。由 [SideChords (1)](../bulk-jumps/proofs/SideChords.md)，
$$
       (DY)_{\rm na}+K Y\,dx\ge \mathbf1_{(0,D)}\,\pi\,dx .       \tag{8}
$$
核对右端。在正开口初段内，阈值为零且由 [WallSaturation (1)](../bulk-jumps/proofs/WallSaturation.md) 正部 $X=0$，故 SideChords 的正部式给 $\pi_{>}=0$，即负部式读到全部功。其余 $x<D$ 由 CenterWave 和 LinePower (3) 有 $\pi=0$。在 $D$ 之外舍去非负项。

对 $0<z<D+2\delta$ 的每个点，由同侧比较及 (7)，
$$
       Y(z-)-Y(z+)\le Z_z(0+)
                 \le s c_{\nearrow}(z)u_+(z+)
                 \le A_*\,\Lambda\{z\}.                           \tag{9}
$$
中间由 [ChannelEnd §2](ChannelEnd.md) 以水平右均值读端点的论证给出。对几乎处处 $D+\delta<x<D+2\delta$，由 (6) 和 [ChannelRelay (4)](ChannelRelay.md) 未放大 $c_H$ 的形式，
$$
 \begin{aligned}
    Y(x)&\le \alpha c_H(x) [Q_+(x)-Q_-(x)]
                       \le\alpha c_H(x)A_*\\
        &\le A_*\,\Lambda([x,a_0]).
 \end{aligned}                                                     \tag{10}
$$
末步由 StarTrace 的变差界从 $x$ 积到零横力段。取这样的无原子 $x$。由 (8)–(10) 对 $e^{Kz}Y$ 积分，从 $l-$ 至 $x$ 得
$$
 e^{-K(x-l)}Y(l-)+\int_l^D e^{-K(x-z)}\pi(z)\,dz
        \le A_*\left(\Lambda([l,x))+\Lambda([x,a_0])\right).
$$
下降原子用 $x$ 左侧，剩下的水平力用 $x$ 右侧，两笔不重合。对 $l$ 向零时可舍去首项。让 $\delta\downarrow0$ 即得 $A_*$ 版 (2)。上下反射得到另一阈值的式子。

## 4. 换回原位移

对相同的 $\rho$ 与 $\varphi$，将 ChannelBand (4)–(5) 的两份非负量在每个可能的 $a$ 上先相加，再选共同的一对端排。上下的候选高度一致，因为 $j$ 与 $k-j$ 的 $w$ 互为相反数；水平奇偶无需一致。对每个固定 $\varepsilon$ 取慢对角，使
$$
       A_*\le\liminf_{\rho\downarrow0}
             (M_{\rho,\text{上}}(2D+\varepsilon)
                    +M_{\rho,\text{下}}(2D+\varepsilon)).
$$
再让 $\varepsilon\downarrow0$。$\square$

**检验范围。** 这个上界没有把 $\mathcal B$ 证明为零。即使 $\mathcal B=0$，完整排的接触功仍须另算。它与副分支的 [NineBudget](https://github.com/RunxuanMa/dyadic-separation/blob/d15b25a87933402c1af0de6684769538c19645cd/papers/bulk-jumps/proofs/NineBudget.md) 用途不同。那里把断排横功全部消去后，依旧需要对完整排的连续下降作进一步估计。
