# 换排以后仍须沿原斜线走多远

[ChannelEnd](ChannelEnd.md) 在一个点推出两条非零斜臂。这里给出它们各自必须延续的长度，并把中途交给其他横排的份额与末端剩余份额合计。结论允许接触链在微观尺度上任意换排。基本工具是副分支的 [DropTransport](../bulk-jumps/proofs/DropTransport.md) 和 [SameSideFlux](../bulk-jumps/proofs/SameSideFlux.md)。从有限比较格转回真实完整带的检验见 [ChannelBand](ChannelBand.md)。

## 1. 记号与结果

沿用 ChannelEnd 的第一深窗输入、坐标和 $Y(l-)>0$。有正中央横功时由 [ChannelClose](ChannelClose.md) 必在 $d<D$ 处闭合。凡这样闭合，置 $y_*=e^{-K(d-l)}Y(l-)$。下文总用同一较大常数 $K=4B G/s$，$s=\sqrt3,\ \alpha=s/2$，$B$ 控制所用孔外紧块各轴坐标的归一化位移。设 $X=1/2-.98R$。全部结论对上下反射分别成立。先看上方。

令 $A=(1/2,\alpha)$，$H=(1,0)$。取 $0<z<X-2D$，斜线为 $x=z+w,\ 0<w<D$，沿线欧氏距离为 $2w$。以顺时针一侧的宏观位移投影除以 $s$ 作阈值，读实际标记的负部
$$
 Y_f^-=s\int(U_f^--\zeta)_+\,d\gamma_f(\zeta),\qquad
                 Z_z(w)=Y_A^-(z+w,w).
$$
对 $H$ 是下侧，对 $A$ 是同高度的右侧。$Z_z(0+)$ 用 [StarMarks](../bulk-jumps/proofs/StarMarks.md) 的端值，斜线无力时补零。反射后重置顺时针侧。

**定理 1。** 若 $d<D$，则在上下两条原射线上分别有
$$
 \boxed{\quad Z_d(w)\ \ge\ y_*e^{-2Kw},\qquad
                  0<w<(D-d)/2 .\quad}                             \tag{1}
$$
可取区间内任一单侧值。并且在几乎每一这样的高度，斜线横移的右迹减左迹至少为 $y_*e^{-2Kw}/2$。其中一条实际直链可以很快断开，但全部受力点缩到这条线以后，仍有正量荷载。每条射线必须走的欧氏长度至少 $D-d$。

**定理 2。** 在 [WingSorting (4)](../bulk-jumps/proofs/WingSorting.md) 的任一适用慢对角列上，从上端整排向内计时。半格步为 $h=1/(2m)$，上端高度 $a\to D$。记端排的向内高度 $b_i=-v(ih,a)$，$i$ 取该排实际奇偶类。加一个公共常数不影响以下各式。令
$$
 d_i=(b_{i-2}-b_i)_+,\qquad
 T_m(L,\eta)=\max_{\substack{|I|\le \lfloor\eta/h\rfloor\\ i h\le L\ \forall i\in I}}
                         \sum_{i\in I}d_i ,
 \qquad
 C(L)=\lim_{\eta\downarrow0}\liminf_m T_m(L+\eta,\eta).           \tag{2}
$$
只计有前一格的列。$C$ 度量最陡的一批下降步可以合计下降多少，所选列总宽趋零，不要求在一个区间内。设 $0<t<D$，则
$$
 \boxed{\begin{aligned}
 Z_z(0+) &\le e^{2Kt} Z_z(t+)
               +e^{2Kt} C(z-D+2t),\\
 Z_z(0+) &\le e^{2KD} C(z+D).
 \end{aligned}}                                                   \tag{3}
$$
第一行把 $t$ 处的转出也算在内。对严格负的 $L$ 取 $C(L)=0$。第二行只收一次费用，允许无穷多次转出和重新流入。下端用 $b_i=v(ih,-a)$。

在 $z=d<D$ 时，**上下端排各自**从墙至 $D+d$ 都要满足 $C(D+d)\ge y_*e^{-2KD}$。若任一端在稍长前缀上一致满足 $d_i\le C_0 h$，或者对某 $p>1$ 有 $\sum h(d_i/h)^p\le C_0$，则 Hölder 不等式使 (2) 为零，排除这种闭合。条件指实际用的有限比较格，单凭极限曲线连续说不出变化集中度。

## 2. 斜线转走的份额

沿上斜线，在每个内点 $w$ 记
$$
                F_z(w)=Y_H^-((z+w)+,w).
$$
无水平线质量时为零。以 $Q=v-u$ 表示原坐标宏观场。水平线上的取样证明见 [ChannelEnd (3)](ChannelEnd.md)，那里推导标记区间时只用内点分离、横穿力界和强迹，故适用于任意水平内段。代入左端点得
$$
   Y_H^-(x,w)\le \tfrac{s}{2}\,c_H(x,w)
                      [Q(x,w+)-Q(x,w-)]
                 \le Q(x,w+)-Q(x,w-) .                            \tag{4}
$$
宏观斜投影给方括号非负。对水平力密度 $c_H$，按 [StarTrace (2)](../bulk-jumps/proofs/StarTrace.md) 向右积到 [WingTraces §2](../bulk-jumps/proofs/WingTraces.md) 的零横力段，有 $c_H\le1/\alpha$。这对每条固定 $|w|<D$ 的水平线成立。右端取值时可以先在右侧短区间平均 (4)，再把左边换为 BV 右值。

由同侧负部不等式和 [SideChords (1)](../bulk-jumps/proofs/SideChords.md)，
$$
    Z_z(w-)-Z_z(w+)\le F_z(w),\qquad
    (DZ_z)_{\rm na}\ge-2K Z_z\,dw .                               \tag{5}
$$
在 $0<w<(D-z)/2$ 的范围内，交点及其右邻在上方开三角内。DropTransport 定理 2 给 (4) 的两条 $Q$ 迹相等，所以 $F_z(w)=0$，包括有力原子的高度。于是 $e^{2Kw}Z_z$ 在这一段非减。由 ChannelEnd §2 在 $z=d$ 有 $Z_d(0+)\ge Y(d-)\ge y_*$，得 (1)。沿线的实际标记下界同该文，故在普通高度
$$
                Z_z(w)\le s c_A(u_R-u_L)
                        \le 2(u_R-u_L)\le2u_R .                   \tag{6}
$$
中间用了 $\alpha c_A\le\Lambda_w\{z+w\}\le1$。这也给 (1) 的横移结论。

## 3. 同时检查任意多次换排

关键是下面两个估计。第一式对任意有限个互异高度 $0<w_j\le t<D$，第二式对任意 $\eta>0$ 及满足 $\max(t,D-\eta/4)<v_*<D$ 的普通高度 $v_*$。
$$
 \begin{aligned}
      \sum_j F_z(w_j)&\le C(z-D+2t),\\
      \sum_j F_z(w_j)+Z_z(v_*)&\le \liminf_m T_m(z+D+\eta,\eta).
 \end{aligned}                                                     \tag{7}
$$
证明中只用整理格控制宏观迹。每个 $F_z$ 和 $Z_z$ 都来自真实力网。

在有限格上作上下反射，向内时间第 $k$ 步是 $w=a-kh$，固定斜列 $rh=x+a-w$，$r$ 按端排奇偶类取值。该列的入向投影是 $P_r(k)=-Q(x,w)$，另一个投影是 $-v-u$。记 $e_r(k)=(P_r(k)-P_r(k-1))_+$。以下三件事都在 DropTransport 定理 1 及其 (5)–(7) 的有限证明中。

1. 列上任意两时刻的正向净增量不超过中间 $e_r$ 的和。从端排到第 $k$ 步，还有 $2u(x,w)\le P_r(k)-b_r\le\sum_{i=1}^k e_r(i)$。
2. 对任意互异的 $k$ 集合 $J$，$\sum_{k\in J} e_r(k)$ 不超过端排前缀内最大的 $|J|$ 个 $d_i$ 的和。
3. 在第 2 项中可将输入限制到 $i\le r-2(\min J-1)$。确实在 [DropTransport (7)](../bulk-jumps/proofs/DropTransport.md) 的逐列转运中，截断输入 $(d_i-\lambda)_+$ 进入时刻一，每进两列至多把时刻增加一。删去不可达输入再对每个 $\lambda\ge0$ 相加，最后对 $|J|\lambda$ 加剩余正部取下确界。这里用的是任意阈值下的传递，未把多条路径各自的上界直接相加。

固定窄度 $\sigma>0$，横向平均取 $z<x-w<z+\sigma$。对每个 $w_j$，在其上下各距 $\delta$ 至 $2\delta$ 的两小区间平均 $Q$，取上减下。若使用第二式，还在 $v_*$ 的 $\delta$ 邻域加上 $2u$ 的平均。先使所有这些小区间及其配对的中间段互不相交，且在 $0<w<D$。逐列均匀平均，在该列上任意选定各个采样时刻，所有差值的和由所跨步的 $e_r$ 总和控制。末端的 $2u$ 用从 $k=1$ 到它自身的全部步，**这段不与其余各段重叠**。因此第一式使用 $h|J|\le4\delta\#\{j\}+O(h\#\{j\})$，且输入位置至多
$$
              z-D+2t+\sigma+4\delta+o(1).
$$
第二式可用 $h|J|\le D-v_*+O(\delta(1+\#\{j\}))+o(1)$，输入位置至多 $z+D+\sigma+o(1)$。每个固定 $z<X-2D$ 留有足够空间用 DropTransport，因 $rh<X-a$。

第一式先固定 (2) 中的 $\eta$，再选充分小的 $\sigma,\delta$，以上各平均的和不超过对应 $T_m$。取格极限，利用整理格强 $L^1$ 收敛即可换成宏观场。这里 $(x-w,w)$ 是线性剪切坐标，按整列均匀平均与按面积平均相同，边界取整误差趋零。先令 $\delta\downarrow0$，由强迹及水平平移的强连续性得到 (4) 右边的均值。令 $\sigma\downarrow0$，由 BV 右值及 (4) 得到各 $F_z(w_j)$ 的和。再令 $\eta\downarrow0$。

第二式的末端另须处理 $D-v_*$。对固定 $\eta$ 先选普通高度 $v_*> D-\eta/4$，其余极限同上，$2u$ 的右均值控制 (6)。取 $\delta,\sigma$ 充分小就能把步数和列位置都限制在所给的 $\eta$ 内。对固定的有限批可任意缩短采样区间，所以批次的大小没有统一上限。

## 4. 收尾

对 (5) 乘积分因子，只有 $Z_z$ 的下降原子需要付费，每个至多付 $F_z(w)$。固定 $t<D$，对这些下降取有限子和再取上确界，由 (7) 第一式得 (3) 第一行。

对 (3) 第二行，先取 $\eta>0$，选 $D-\eta/4<v_*<D$ 的普通高度。对 $0<w<v_*$ 的任意有限批下降，把它们和 $Z_z(v_*)$ 一起放进 §3 的同一批次，得到上界 $\liminf_m T_m(z+D+\eta,\eta)$。取有限批的上确界，便可把 (5) 从 $0+$ 积分到 $v_*$。所有权重至多 $e^{2KD}$，所以
$$
            Z_z(0+)\le e^{2KD}\liminf_m T_m(z+D+\eta,\eta).
$$
最后令 $\eta\downarrow0$。不需要在接口 $w=D$ 处认同两张网的逐点位移，也不需要假设到达接口的斜力一定沿同一根微观杆前进。$\square$
