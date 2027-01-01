# 对蜂窝分支的闭合、尺度和共同截力作独立核对

固定两个快照 [5b053b1](https://github.com/RunxuanMa/dyadic-separation/tree/5b053b1e6665783c1f255e83892c299a98af637a/papers/honeycomb) 和 [869a23e](https://github.com/RunxuanMa/dyadic-separation/tree/869a23ee980a6defd89adfaa2bd4c66db2212916/papers/honeycomb)。不依赖其分支后续变动。以下在第一深窗使用 [AllWings (1)](AllWings.md) 的得分比较及 [ReturnRays](ReturnRays.md) 的非负平衡，两者取自同一序列。归一到原方形上墙力一，$G=\lim mg\in(0,\infty)$。先固定充分小的正孔、外部参数、各项余量，再取大点数极限。这里只抽取后续需要的推导。

## 1. 闭合和尺度

在一翼 $0<x<D,\ w=0$ 写 $u=U_{\rm inward}/\sqrt3$，$p=(v+u)_-,q=(v-u)_+$。由 [CenterWave](CenterWave.md)，$p$ 非减，$q$ 非增，$J=(q-p)_+$，$U=(p-q)_+/2$ 是两侧共同横移。记 $J>0$ 的初段为 $(0,d)$，$\Delta=D-d$。$I$ 是 [WingDiamond](WingDiamond.md) 的 $I_u$，$C_A$ 为 [AllWings (2)](AllWings.md) 的常数。

**ChannelClose §§2–3。** 取 $0<\omega<D/100$ 和 WingDiamond 的目标网，端排在 $\pm a,\ a=D_m+\omega/2+O(h)$，$h=1/(2m)$。若 $c=0$ 端点检测失败，有一对反序的上下端点 $x_0+x_1<2a$。令上下各向中央且向内横走 $k$ 斜步，$kh<\omega/2$ 留固定余量，整排上的 $u=0$ 使反序保持。若首次 $x_0+x_1+2kh\ge2(a-kh)$，两端横距至多是前一步横坐标和，至多是新的时间差，因为前一步的不足按奇偶至少 $2h$。可以先向墙再离墙连接，转点 $P\ge Q$，矛盾。设 $r=kh$，$z_i=x_i+r,\ a'=a-r$，故 $r\le z_i<2a'-r$。从一端到同半部 $|w|=\eta$ 的点走同样的折线，条件恰为
$$
         |z_i-(a'-\eta)|\le x\le z_i+a'-\eta
$$
及格奇偶。上下两式有共同区间 $[a'-r+\eta,a'+r-\eta]$。于是下侧的 $P$ 均高于上侧的 $Q$，先固定 $r$ 的极限及内小块取强极限，再读中线迹，得到 $p\ge q$ 于 $(D+\omega/2-2\lim r,D)$。令 $\lim r\uparrow\omega/2$，得 $d\le D-\omega/2$。不需有统一正反序幅度。

**ChannelScale §§2–4。** 若检测通过，WingDiamond §3 收回至少 $.07 I$，在同一单位中，[SameTransfer (6)](SameTransfer.md) 的阶梯改为 $L_2=D_m+5\omega/4,\ q_0=D_m-2\omega$，高度系数 $5/4$。切换半宽 $13\omega/4<2\sqrt3\,\omega$，由孔的凸内接菱形有侵蚀后余量。在标量带扣宽的水平步上，$25/16>1.31$。同侧斜步跨阶梯时投影增加，跨 $D_m-10\delta_{\rm sm}$ 的两处仍用原来的 $2\widehat\sigma N$，$\delta_{\rm sm}$ 为平滑尺度。与整理翼域分开，接头余量只增加。两端支撑总面积上界是 $4(3\omega)(7\omega/4)=21\omega^2$。势的竖分量至多 $2\sqrt3(1.01D)$，误差系数 $21(5/4)2\sqrt3(1.01)<92$。原比较的其他误差先在固定 $\omega$ 下趋零，故 $I\le 1400D\omega^2$。若 $I>0$ 则 $\Delta>0$，否则每个充分小 $\omega$ 必通过而矛盾。若 $2\Delta<D/100$，取 $\omega\downarrow2\Delta$；否则用 $I\le C_A D^3$。因此
$$
       I\le C_*D\Delta^2,\qquad C_*=\max(5600,40000C_A).
$$
[DropTransport §3](DropTransport.md) 在上半给 $u(x,w)\ge U(x-w)$ 于 $w<x<D-w$，下半对称，故 $|w|<\Delta/2$ 时整段 $1/8<x<1/4$ 有 $u\ge U(d+)$。在 $0<d<D$ 时得 $I\ge\Delta U(d+)/32$。

## 2. 用实际力而非整理网计功

若在本翼 $0<x<D$ 有中央水平功 $P_0=\int\pi>0$，由 WingDiamond 推论 2 和 CenterWave 有 $I>0,\ 0<d<D$，功集中在 $(0,d)$。以 [WallSaturation](WallSaturation.md) 的负部 $Y=\sqrt3\int(-z)_+\,d\gamma$ 和原翼竖截力 $\Lambda$ 记
$$
        Y_d=Y(d-),\qquad q_H=G\|\gamma\|,\quad
        z_*=\sqrt{\pi/(2q_H)}\quad(\pi>0).
$$
核对 ChannelClose §§4–5、ChannelEnd 的闭合点论证如下。

* 在初段上，正部为零，$Y$ 无下降原子，且 $(DY)_{\rm na}=J\Lambda_{\rm na}-\pi\,dx$，后式由 [AxisFlux (2)](AxisFlux.md) 和蜂窝 WallSpread §2 的上下侧平均给出。具体地，非原子截力读到 $p,q$ 的连续点，两迹横移均零，故宏观功为 $(q-p)\Lambda_{\rm na}$；水平臂的横阈值是零。[LinePower (3)](LinePower.md) 给 $\pi\le(J-z_*)\rho,\ \rho=d\Lambda_{\rm ac}/dx$，所以 $DY\ge0$，包括奇异连续部分。
* [SideChords (1)](SideChords.md) 给 $\pi\,dx\le (DY)_{\rm na}+(2G/\sqrt3)Y\,dx$。这里用 [WallSaturation (7)](WallSaturation.md) 的单排比较，任一列入的排横步绝对高差的弱星极限 $a_j\le J\le1$，同时 $\sum q_j\delta_{U_j}\le G\gamma$。故 $0<P_0\le(1+2Gd/\sqrt3)Y_d$。
* 在 $d$ 右的内段，两迹为同一向量，横步标记等于 $U$，由两个穿向投影平均夹逼。令水平轴指向孔，用 [SameSideFlux (1)](SameSideFlux.md) 的顺时针负部，水平左口的 $Y_d$ 至多为右上斜臂的负部。沿该斜臂，用 $A=H+B'$ 向两轴后侧取样给 $z_A\ge u_L+(v_R-u_R)/2$，顺时针阈值为 $(v_R+u_R)/2$。这是 [WingAtoms (3)](WingAtoms.md) 的反向，$L,R$ 指左、右横移迹。因 $u_L\ge0$ 且 $u_R$ 在趋向 $d$ 时至多为 $U(d+)+o(1)$（先在右邻区间平均再收缩），故 $Y_d\le\sqrt3 c_A U(d+)$。反射得另一臂相同的必要条件。由 [StarTrace (4)](StarTrace.md)，$\alpha c_A\le\Lambda\{d\}$。因此 $U(d+)>0$，
$$
       0<Y_d\le2\Lambda\{d\}U(d+)\le64C_*D\Delta\Lambda\{d\}.
$$

以上并未把某个原尺度斜臂换成一条逐格接触链。ChannelScale 的模型不等式用其所说的**保留中排荷载及负标记**才可代入。的确 [ChannelForce (1)](ChannelForce.md) 的该项给 $Y(l-)\ge\sqrt3 b_0 r S(S-1)/2,\ S=1+rGl/\sqrt3$，与 $Y_d\ge Y(l-)$ 合并正好得到 $b_0Gr^2 l S\le128 C_*\Lambda\{d\}D\Delta$。若还保留了沿途竖力才可另用 ChannelReturn (2) 的第一项。下文不用三排模型。

## 3. 与回落共用截力

令 $E_{\rm wall}$ 是两翼下式之和，无上述正功的翼计零：
$$
       \frac{Y_d}{2U(d+)}
                    +\int_{0<x<d,\ \pi>0}\frac{\pi}{J-z_*}\,dx .
$$
两个量分别由 $\Lambda\{d\}$ 和 $(0,d)$ 内截力的绝对连续部分支付。采用 [BothSides](BothSides.md) 的 $\delta$，原方形中央线的 $|\xi|>1/2-\delta$ 有总质量 $W_\delta$。两翼的 $\Lambda$ 与中央路的位置边缘相同，由移动 $o(1)$ 高度的速度界。两翼计入的点都在此严格开集中，故 $W_\delta\ge E_{\rm wall}$。所有正回落的位置均在补集。令 $P_{\rm mid}$ 是所查两翼的 $P_0$ 合计，$A_0=64 C_*D^2$，得
$$
 \boxed{\quad H\le 1-W_\delta\le1-E_{\rm wall},\qquad
       E_{\rm wall}\ge P_{\rm mid}
            \left(1+\frac{1}{(1+2GD/\sqrt3)A_0}\right).\quad}      \tag{1}
$$
还可将 $H$ 换成**正回落路径质量**。若按原翼在 $[0,1/2-R]$ 的总截力 $m_i$ 计，$q_H\le Gm_i/\alpha$，由 StarTrace 的轴力变差界积至无水平力段。初段 $Y$ 的导数至少为 $\pi^{3/2}/\sqrt{2q_H}$ 乘长度测度。两翼 $\sum m_i\le1,\ \sum Y_d\le A_0$，Hölder 给 $P_{\rm mid}\le A_0^{2/3}(2GD/\alpha)^{1/3}$。这复核了 ChannelScale (1a) 和 ChannelReturn (7)。$P_{\rm mid}$ 不含更远的中央横功，也不含完整排的功。

## 4. 四位置原界与二位置替代式

原区 $R\le|\xi|<R+2\delta$ 内，同一高度每侧除切位至多一条直路。两条直路若相反斜率，交叉端点距正好为两中央横坐标差；同斜率时选相向的一对，相距为该差与 $2\delta$ 之差的模。因此原四点上界成立。以下统一令远区起点为 $C>R+2D$，终点 $1/2-\delta$。在每一翼 $i$ 写
$$
 K_C=\frac{(C-D)^2-(R+D)^2}{2},\quad
 L_i=\frac{2GI_i}{\alpha K_C},\qquad
 \theta_i=\min\left\{\frac{L_i}{1+L_i},
       \frac{\sqrt{1+8GD/\alpha}-1}{\sqrt{1+8GD/\alpha}+1}\right\}.
$$
$K_C$ 为横向积分的权，$I_i$ 为该翼的 $I$。若远区非空，对每条远区直路 $\ell$ 用 [ReturnRanks (1)](ReturnRanks.md) 的 $h_\ell$。在全开段 $|\xi|\ge C-D>R+D$，两个斜投影由完整带锚排夹到 $[0,1]$，必要时镜像反射。正横移跳差除以 $\sqrt3$ 记 $j_\ell$，则 $0\le2j_\ell\le1-h_\ell$ 且 $h_\ell\le(4G/\alpha)\int j_\ell^2$。于是
$$
       h_\ell\le (2GD/\alpha)(1-h_\ell)^2,\qquad
       \frac{h_\ell}{1-h_\ell}\le (2G/\alpha)\int j_\ell .
$$
同一翼上所有正质量的直路至多可数，除去交点高度，这些跳差沿排互不重合。在横区间 $R+D<|\xi|<C-D$ 上 $u$ 至少为其总和，由非负及横向非减性，故
$$
   \sum_{\ell\text{ 在该翼远区}}\frac{h_\ell}{1-h_\ell}\le L_i,
                          \qquad h_\ell\le\theta_i .               \tag{2}
$$
原值 $C=R+2\delta$ 给 $K_C=2(\delta-D)(R+\delta)$，系数与 ChannelReturn (4)、(6a) 相同。两翼的最大值记 $\theta$，空远区可置 $\theta=0$。

若 $\delta>R+D$，改取 $C=2\delta-R$，则 $K_C=2\delta(\delta-R-D)$。以 $A_2^*$ 为 [BothSides §3](BothSides.md) 所容许的近区单点或二点的最大质量（也计空集）。按回落覆盖的高度积分，远区 $F$ 按质量乘单路上限，得到
$$
  \boxed{\quad H\le A_2^*+\theta\Lambda(F)
                  \le\theta(1-E_{\rm wall})+(1-\theta)A_2^*.\quad} \tag{3}
$$
两式可以对相应区域各算一次再取较小者。不能只把原四改成二却仍用原来的远区起点。

**反向检验。** 若 $P_{\rm mid}=0$，(1) 的显式扣除为零。即使有 $\theta\ll1$，(3) 仍允许两个切位承担全部回落。更强的长步合流检验见 [PairedHits](PairedHits.md)。这里的 $H$ 是路径竖位移回落，既不是得分跳幅，亦不是连续得分损失。不同物理窗无共用的截力质量。

在上述快照以只读方式复跑两个分支原检验程序。channel_return.py 给出 226032 对不同位置、3060 个严格边界、2520 次质量分配。channel_relay.py 给出 7330 对端口及 597868 步阶梯邻步。它们只核验有限项，上述极限推导另行检查。
