# 短三排通道若在近墙区闭合，闭合点必须同时送出两条斜臂

[ChannelExit (8)](ChannelExit.md) 允许分散在许多地方的集中竖力。下面在 [CenterWave](../bulk-jumps/proofs/CenterWave.md) 的适用区间内进一步定位。用它和 [WallSaturation §1](../bulk-jumps/proofs/WallSaturation.md) 的全部假设，特别是得分比较与实际平衡来自同一序列。只看本翼中央线 $0<x<D$。

写
$$
 p=(v+u)_-,\quad q=(v-u)_+,\quad
 J=(q-p)_+,\quad U=u_-=u_+=(p-q)_+/2 .
$$
$J$ 在此表示位移的开口。$p$ 非减，$q$ 非增。设 $J>0$ 的初段为 $(0,d)$，$0<d\le D$，取 $0<l\le d$ 满足
$$
  Y(l-)>0,\qquad Y(x)=s\int(-z)_+\,d\gamma_x,\qquad
       y_*=\exp[-K(d-l)]\,Y(l-),\qquad K=4BG/s .
$$
$B$ 是足够大固定紧块上的位移界。对保留 [ChannelExit (6)](ChannelExit.md) 正荷载的通道，可在其内部或右端读 $Y(l-)\ge sbrS(S-1)/2$，$S$ 对应所读长度。下面不用通道内部的递推。

**定理 1。** 有
$$
                     J(d-)\ \ge\ Y(d-)\ \ge\ y_*>0 .              \tag{1}
$$
若 $d<D$，在 $x=d$ 的右上、右下两条斜臂均有正的原尺度轴力密度端值 $c_\nearrow,c_\searrow$，并有
$$
 \boxed{\qquad
  2\Lambda\{d\}\,U(d+)
     \ \ge\ s\min(c_\nearrow,c_\searrow)U(d+)
     \ \ge\ Y(d-)\ \ge\ y_* .\qquad}                               \tag{2}
$$
所以在近墙区内闭合时，开口必须从一个正量直接降到零，宏观水平位移同时从零变为正量，且此点有集中竖力。两条原尺度射线在起始一段上各有正的力密度下界。端值说的是可收窄到这些射线上的全部荷载，未要求逐格有一条接触链。

## 1. 实际横标记落在哪个区间

两斜向 $A=(1/2,\alpha), B'=(-1/2,\alpha)$ 满足 $H=A-B'$。在水平线的几乎处处、对 $\gamma_x$ 几乎每个标记，
$$
         \frac{p-q}{2}\ \le\ z\ \le\
         \frac{(v+u)_+-(v-u)_-}{2} .                              \tag{3}
$$
确实从该水平步的起点沿 $A$ 退到下方取投影下界，沿 $B'$ 进到上方取投影上界。相减即给左式。反过来得到右式。这里用 [WingAtoms §2](../bulk-jumps/proofs/WingAtoms.md) 的两向平均，角色旋转到 $H$。取距离 $\eta$ 到 $2\eta$ 的格点平均，每步分离误差至多 $Cg$，累计至多 $C'\eta$。每个取样格点反查到的水平步都穿过同一条平行于该斜向的邻隙，横穿力有界，单格权 $O(1/(\eta m^2))$。可先取标记差的正部，通过强收敛恢复宏观场，再令 $\eta\downarrow0$ 取两侧强迹。小内段耗尽即可。

在 $(0,d)$ 上 (3) 给 $|z|\le J/2$。由 [StarTrace (2)](../bulk-jumps/proofs/StarTrace.md) 将水平线密度向右积到无水平力段，$c(x)\le1/\alpha$，因为原翼的总竖截力至多一。于是 $Y\le s c J/2\le J$。在 $(d,D)$ 若非空，(3) 直接给 $z=U$。

## 2. 传到端点

在 $(0,d)$ 上 [WallSaturation (3)](../bulk-jumps/proofs/WallSaturation.md) 及其定理 1 给 $X=0$，每个内点 $Y(x+)-Y(x-)\ge J(x+)\Lambda\{x\}\ge0$。[SideChords (1)](../bulk-jumps/proofs/SideChords.md) 给 $(DY)_{\rm na}\ge-KY\,dx$。所以 $e^{Kx}Y$ 非减，含奇异连续部分。取左极限得 (1)。

设 $d<D$。对 $H,A$ 两轴按各自的顺时针侧读 [SameSideFlux (1)](../bulk-jumps/proofs/SameSideFlux.md) 的负部。$H$ 轴以 $U$ 为阈值，在端点左读 $Y(d-)$，右读零，后者用 (3)。舍去从左下进来的非负项，得到
$$
                  Y(d-)\le Y_A^-(0+).
$$
这里 $0+$ 是指从闭合点沿 $A$ 向外读。令 $u_L,u_R$ 为该斜线在相同高度的左右横移迹。将 WingAtoms 的上界反向取样，实际斜向标记满足 $z_A\ge u_L+(v_R-u_R)/2$，因为 $A=H+B'$，沿 $H$ 退到左边，沿 $B'$ 退到右边。顺时针侧的阈值是 $(v_R+u_R)/2$，于是
$$
                Y_A^-\le s c_A(u_R-u_L)\le s c_A u_R .
$$
沿该臂趋近端点时，$u_R$ 的本性上极限至多为 $U(d+)$。对任意充分小的固定 $\rho>0$，在臂上足够近处用水平非减性以上方同高 $[d+\rho,d+2\rho]$ 的均值控制，先取上侧强迹，再令 $\rho\downarrow0$。用 [StarMarks](../bulk-jumps/proofs/StarMarks.md) 的端值，得到右上臂的下界。反射上下两半得右下臂下界。最后每条臂均满足 $\alpha c_f\le\Lambda\{d\}$，且 $s=2\alpha$，这就给出 (2)。$\square$

**还需检验的两种情形。** 若初段一直延至 $D$，(1) 仍成立，(2) 的证明缺少右侧的 CenterWave 公式。若在 $D$ 以前闭合，两条臂也可能由频繁换排的接触组成，或在进入完整带以前转向。[ChannelExit](ChannelExit.md) 能检验其中的实际直段。将原尺度力线直接认成逐格直链会跳过这一关。
