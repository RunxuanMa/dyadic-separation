# 有功的通道必须在近墙区内部闭合

在 [ChannelEnd](ChannelEnd.md) 中原有两种可能，开口在 $d<D$ 处闭合，或一直开到 $D$。这里排除第二种，并用整体得分限制第一种。关键是比较网的上下端排离断排区**各有一段完整排**。在任意一对妨碍得分改进的端点上利用这两段，就能在靠墙中线上找出一段有固定宽度的无开口区。原端点可以贴着墙，反序的高度差可以趋于零。

## 1. 结论

在 [WingDiamond §1](../bulk-jumps/proofs/WingDiamond.md) 的第一深窗条件下，固定一个翼。用原构型的宏观位移 $(\sqrt3 u,v)$ 和
$$
 \mathcal D=\{0<x<X-|w|,\ |w|<D\},\qquad X=1/2-.98R,\qquad
 I_u=\int_{\mathcal D}(1/2-x)u\,dx\,dw .
$$
$x$ 从近墙向内量，$w=(y-1/2)/\sqrt3$。在 $0<x<D$ 记
$$
 p=(v+u)_-,\quad q=(v-u)_+,\qquad J=(q-p)_+,\qquad U=(p-q)_+/2.
$$
由 [CenterWave](../bulk-jumps/proofs/CenterWave.md)，$p$ 非减，$q$ 非增，$u_-=u_+=U$。令 $d$ 为 $J>0$ 初段的长度，空段取零。以下 $C_W$ 是 WingDiamond 定理 1 对 $c=0$ 的常数，$\omega_*>0$ 取到该定理对所有 $0<\omega<\omega_*$ 成立，且 $\omega_*<D/100$。

**定理 1。** 对每个固定 $0<\omega<\omega_*$，
$$
  I_u>C_W\omega^2\quad\Longrightarrow\quad
  p(x)\ge q(x)\ \text{几乎处处于 }D-\omega/2<x<D .
                                                                    \tag{1}
$$
因而
$$
 \boxed{\quad I_u>0\ \Longrightarrow\ d<D,\qquad
        2(D-d)<\omega_*\ \Longrightarrow\
                          I_u\le4C_W(D-d)^2 .\quad}                \tag{2}
$$
特别地，若初段一直开到 $D$，则 $I_u=0$。再有实际平衡时，本翼 $|w|<D$ 的**全部水平接触功**为零，用 WingDiamond 推论 2。

**推论 2。** 再加 [WingAtoms §1](../bulk-jumps/proofs/WingAtoms.md) 的实际平衡。若中央线上 $0<x<D$ 的水平功为正，则 $0<d<D$，且
$$
 \begin{aligned}
   Y_d&=s\int(-z)_+\,d\gamma_{d-}(z)
             \ \ge\ \int_0^d e^{-K(d-x)}\pi(x)\,dx>0,\\
   J(d-)&\ge Y_d,\qquad
            2\Lambda\{d\}U(d+)\ge Y_d .
 \end{aligned}                                                       \tag{3}
$$
这里 $s=\sqrt3$，$\pi$ 是功密度，$\Lambda$ 是中央竖向截力，$K$ 见 ChannelEnd。于是 [ChannelRelay](ChannelRelay.md) 的两条斜臂、[ChannelBand](ChannelBand.md) 对上下完整带的两次检验都**必须**成立。两边均可用 $Y_d$ 代替 $y_*$。

实际上，在 [AllWings (2)](../bulk-jumps/proofs/AllWings.md) 的常数 $C_A$ 下还有
$$
 \boxed{\quad
 (D-d)Y_d\ \le\ 64\Lambda\{d\}I_u,\qquad
 I_u\le C_A D^3 .\quad}                                           \tag{4}
$$
所以 $D-d$ 大时须用整翼的三次方上界，$D-d$ 小到满足 (2) 时又有 $Y_d\le256 C_W\Lambda\{d\}(D-d)$。这第二个常数只在固定孔带上使用。

## 2. 同时移动两个端点

从 WingDiamond 定理 1 取固定的 $\omega$。在 [SameTransfer](../bulk-jumps/proofs/SameTransfer.md) 的整体缩放和扣宽**之前**，用 [CapTrace (3)](../bulk-jumps/proofs/CapTrace.md) 的目标格。上下端排 $w=\pm a$，$a=D_m+\omega/2+O(h)$，$h=1/(2m)$，$D_m\to D$。暂不做 WingSorting。记本格的 $P=v+u,\ Q=v-u$。在近墙矩形中横移非负，$P$ 向右上非减，$Q$ 向左上非减。两端和往里走到 $|w|>D_m$ 的各整排均有 $u=0$。这是目标场的精确零值。

若 $I_u>C_W\omega^2$，对充分大的每张网，WingDiamond (2) 在 $c=0$ 必有违例。因此有下上端点 $x_0,x_1$ 满足
$$
        x_0+x_1<2a,\qquad b=v(x_0,-a)>v(x_1,a)=t .                \tag{5}
$$
不使用反序高度差的定量下界。

任取固定 $0<r<\omega/2$，置 $r_h=h\lfloor r/h\rfloor$。下端沿右上、上端沿右下**都走向右边**。走 $j$ 步后，两个位置为 $x_i+jh$，所在高度的绝对值为 $a-jh$。由于一直是整排，下方高度至少为 $b$，上方高度至多为 $t$。声称
$$
                 x_0+x_1+2r_h<2(a-r_h).                          \tag{6}
$$
否则取首次两位置之和不小于两排时差的步数。此刻两位置的差不超过该时差。确实其绝对值恒为 $|x_0-x_1|$，至多为初始和，而前一步两位置之和与当时时差的严格差至少为 $2h$，因为格奇偶相合。时差只减少 $2h$。故此刻能从下端先左上再右上到上端，转点横距为两位置和减时差再除以二，非负且在格上。在转点 $P\ge Q$，其余各步相应投影非减，首尾 $u=0$，与 (5) 矛盾。零步长分段、恰好在墙上转向均在此证明内。

写 $a'=a-r_h$，$z_i=x_i+r_h$。由 (6) 和 $x_i\ge0$，
$$
             r_h\le z_i<2a'-r_h,\qquad |z_i-a'|\le a'-r_h .
$$
从下端 $z_0$ 先左后右，到距中线 $\eta$ 的下半格点 $(x,-\eta)$，存在这样的走法当且仅当
$$
                  |z_0-(a'-\eta)|\le x\le z_0+a'-\eta             \tag{7}
$$
及格奇偶相合。上端 $z_1$ 向下对称。因此在
$$
                 a'-r_h+\eta\le x\le a'+r_h-\eta
$$
的下半所有该排格位 $P\ge b$，上半所有该排格位 $Q\le t$。这里只用各自半边的排。所有路都在 $x\le 3a$ 内。当上下排奇偶不一或中线没有格排时，$\eta$ 按该半边实际排取值即可。

## 3. 固定带宽取极限

沿子列 $b\to b_*,\ t\to t_*$，故 $b_*\ge t_*$。对任意紧含于
$$
             D+\omega/2-2r<x<D+\omega/2
$$
的横区间，(7) 给出了两个固定厚度的单侧矩形上的界。由 WingDiamond §2 在固定 $\omega$ 下的强 $L^1$ 收敛，原宏观场也满足相应界。取两侧强迹得 $p\ge b_*\ge t_*\ge q$，这里限制到 $x<D$。先作此步，再令 $r\uparrow\omega/2$ 即得 (1)。过程中没有要求一个随 $m$ 缩小的薄层上有强收敛。

(1) 给 $d\le D-\omega/2$。若 $I_u>0$，可取一个充分小的固定 $\omega$。若 $2(D-d)<\omega_*$，对每个稍大于 $2(D-d)$ 的可用 $\omega$ 都得 $I_u\le C_W\omega^2$，令其下降即得 (2)。$\square$

## 4. 全局横移的下界

中央近墙区有正功时，WingDiamond 推论 2 给 $I_u>0$。由 CenterWave，功只在正开口初段，故 $d>0$。在这段上，[WallSaturation (1)、(3)](../bulk-jumps/proofs/WallSaturation.md) 使标记正部为零且负部没有下降原子。[SideChords (1)](../bulk-jumps/proofs/SideChords.md) 于是将全部功记在负部，给
$(DY)_{\rm na}+K Y\,dx\ge\pi\,dx$。乘积分因子，从内点积至 $d-$，再让起点降至零，得到 (3) 首式。现在确有 $d<D$，可应用 ChannelEnd (1)–(2)。这也说明 [ChannelExit (6)](ChannelExit.md) 的正荷载三排模型若一直延至 $D$ 就已矛盾。

最后不需要用实际力的传播估计来控制宏观横移。在上半开三角 $0<w<D,\ 0<x<D-w$，由 [DropTransport 定理 2 末段](../bulk-jumps/proofs/DropTransport.md)，$u$ 沿右上非减。此处有限整理格上 $-Q$ 沿反向步非增且 $-P$ 非减，二者之差为 $2u$。取强极限再用中央上迹，得
$$
                  u(x,w)\ge U(x-w)\qquad(w<x<D-w)
$$
几乎处处。下半同理。对 $0<w<(D-d)/2$，区间 $(d+w,D-w)$ 有正长度，其上 $u(x,w)\ge U(d+)$。再由同排向右非减，该界在 $1/8<x<1/4$ 仍成立。此固定矩形在 $\mathcal D$ 内，且权至少为 $1/4$。两半合计得
$$
                        I_u\ge (D-d)U(d+)/32 .
$$
与 (3) 合并，再由 AllWings 控制整翼，得 (4)。$\square$

## 5. 开口内的负部不会衰减

这里利用 [WallSpread §2](WallSpread.md) 的局部恒等式，**不用**该文 (1) 的启动假设。令 $P_0=\int_0^D\pi(x)\,dx$，$\rho=d\Lambda_{\rm ac}/dx$。在 $(0,d)$ 中，标记正部为零，所以该文的 $T=Y$。有
$$
     (DY)_{\rm na}=J\,\Lambda_{\rm na}-\pi\,dx,\qquad
     Y(x+)-Y(x-)\ge J(x+)\Lambda\{x\}.
$$
[LinePower (3)](../bulk-jumps/proofs/LinePower.md) 给 $\pi\le J\rho$，故 $DY\ge0$。于是 (3) 还可加强为
$$
     Y_d\ \ge\ Y(l-),\qquad
     Y(l-)+\int_l^d\pi(x)\,dx\le [1+K(d-l)]Y_d,\quad 0<l\le d .   \tag{8}
$$
第二式直接将 §4 的微分不等式积分，用 $Y\le Y_d$。特别 $P_0\le(1+Kd)Y_d$。

在 (8) 中还可以把 $K$ 换成 $2G/s$，不涉及外部位移界。按 [RowMoment §3](../bulk-jumps/proofs/RowMoment.md)，$a_j$ 为指定排 $|\Delta v|$ 的弱星极限。[WallSaturation (7)](../bulk-jumps/proofs/WallSaturation.md) 的有限排比较给 $a_j^2\le E_j\le J^2$，首式对格胞用平方的弱下半连续性即可。$J\le1$ 由 [WingRelay 的完整锚排论证](../bulk-jumps/proofs/WingRelay.md) 得到，在此处 $x<D<1/2-R$。故 [SideChords (1)](../bulk-jumps/proofs/SideChords.md) 的右端至多为
$$
             2\sum_j q_j(-U_j)_+\le (2G/s)Y .
$$
这里 $q_j$ 以 $mg$ 乘实际排荷载，$\sum_j q_j\delta_{U_j}\le G\gamma_x$。每个固定名次可在同一慢带上增入一条指定排，再取可数交。此改进只用于开口初段。

若 $d=D$ 且只知 $Y(l-)>0$，也能排除这种情形。由 (2) 有 $I_u=0$，在 $\mathcal D$ 内两斜臂的 $Y_A^-$ 按 ChannelEnd §2 为零。在中央线上取下侧阈值零，由 [SameSideFlux (1)](../bulk-jumps/proofs/SameSideFlux.md) 没有下降原子，[SideChords (1)](../bulk-jumps/proofs/SideChords.md) 使 $e^{Kx}Y$ 非减，直至 $1/2-R$ 稍右的无横力段，矛盾。这里用 $X>1/2-R$ 留缓冲。

因此对正荷载三排模型，[ChannelTotal (3)](ChannelTotal.md) 中的参数直接满足
$$
       \frac{sbr S(S-1)}2\le Y_d,\qquad
       S=1+\frac{\epsilon}{s},\qquad \epsilon=rGl .                \tag{9}
$$
此式用 [ChannelForce (1)](https://github.com/RunxuanMa/dyadic-separation/blob/62978dba5df68d51938fcd3c8eda972608613be0/papers/bulk-jumps/proofs/ChannelForce.md) 在 $l-$ 给出的荷载和负标记，允许有别的荷载，$b$ 是保留倍数，$r$ 是模型高度单位与 $g$ 之比。**这里不需 $KD$ 有共同上界。** 由 (4) 对 $d\le (1-\tau)D$ 已有 $bGr^2l\le128C_A D^2/\tau$。下篇 [ChannelScale](ChannelScale.md) 核对当 $d$ 贴近 $D$ 时的常数，去掉 $\tau$ 条件。
