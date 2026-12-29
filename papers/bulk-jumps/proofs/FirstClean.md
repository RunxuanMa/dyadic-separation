# 深窗起始损失中的无缺陷区

本篇用 [WedgeTransfer](WedgeTransfer.md) 的正缺数项直接选择真实全局最优者。先对同一网格的全部整数点数选一个共同的能量偏移，在大部分点数上得到正的损失区间。在这个区间中，**所有**全局最优者在指定的固定外部区域有完整标号。若这部分得分连续下降，几乎全部要由上墙力很大的正则点承担。这里的“起始”相对于本篇选取的严格子窗。

## 1. 结论

沿用 [WindowSum (4)](WindowSum.md) 的充分小固定正孔面积紧带 $I$，允许略微扩大，取
$$
   0<c_0\le mg\le .51,\qquad
     B_m=\{n:1-\alpha n/m^2\in I\},\qquad
         5/32<\nu<r<\kappa<\gamma<1/6 .
$$
开窗为 $(u_n,v_n)$，$\mathfrak l_n(E)=(F_n(1/m)-F_n(t_m(E)))/n$，右迹用上标 $+$。当前孔为 $K_{n,E}=K_{\alpha n/(m-Eg^2/2)^2}$。距离用单位方形坐标。

**定理 1**　存在 $G_m\subset B_m$，$|B_m\setminus G_m|=o(m^2)$。对每个 $n\in G_m$ 可取
$$
   u_n<s_n<t_n<v_n,\qquad 0<t_n-s_n\le3m^{-r},\qquad
       \mathfrak l_n^+(s_n)=\mathfrak l_n(s_n)=a_n\le C,\qquad
       \mathfrak l_n(t_n)>a_n+1 .                                \tag{1}
$$
$s_n,t_n$ 为能量参数。固定任一 $h>0$，存在 $z_h\in(0,1]$ 和 $C_h$，使下列结论对充分大的 $m$ 一致成立。

1. 在 $s_n\le E\le t_n$ 中，只要 $\mathfrak l_n(E)\le a_n+z_h$，则每一个闭值全局最优者在距 $K_{n,E}$ 至少 $h$ 的全部区域有完整的公共格标号，物理误差至多 $C_h/m$，允许贴墙、角。右迹构型用 $\mathfrak l_n^+(E)$ 代替 $\mathfrak l_n(E)$。每个构型可各自定向。可更一般地取任意可行 $X$，以 $(F_n(1/m)-S_\ell(X))/n$ 代替 $\mathfrak l_n(E)$。
2. 归一化连续损失量记作 $d\mu=-F_n'(t)\,dt/n$，$t=t_m(E)$。正则点上若有一个最优者及其真实得分平衡满足 $B_y\le m^\nu$，或有 $p=-tF_n'(t)/n^2\le m^{1+\nu}$，则在 $(s_n,t_n)$ 内、$\mathfrak l_n(E)\le a_n+1$ 时，所有这类点合计至多
$$
                          C m^{-(r-\nu)/2}                         \tag{2}
$$
的归一化连续损失。
3. 特别地，在开子窗内，前 $z_h$ 单位归一化下降中，除 (2) 外全由**真跳**或第 1 项有完整标号且 $B_y>m^\nu,\ p>m^{1+\nu}$ 的正则点承担。真跳按实际跨过的得分区间计，可以只计一部分。高压条件对该点的每一最优者、每一允许轴序及每一真实得分平衡同时成立。

无跳时有一个有用的子列形式。任取 $n\in G_m$ 的序列，若这些开窗内都没有真跳，则可选择正则点 $E_m\in(s_n,t_n)$，其损失与 $a_n$ 相差 $o(1)$，得到
$$
          p>m^{1+\nu},\qquad B_y>m^\nu,\qquad d\le C .            \tag{3}
$$
在**每个**固定外部紧集都有完整标号和归一化位移 $O_{\rm loc}(1)$。不必在这一选择中预先指定离孔距离 $h$。

## 2. 选择共同偏移

取 $r_m=\lceil C_*m^{2-\gamma}\rceil$ 如 WedgeTransfer，并记 $W=m^{-r},\,\Delta=2m^{-\kappa}$。在稍扩大的带中用 [ShiftWindow §5](ShiftWindow.md) 的门槛 $e_j$，其中 $0<\beta\le\min(.001,(1-6\gamma)/10)$。由该文及 [PowerWindow §1](PowerWindow.md)，有
$$
 \begin{gathered}
 u_j+\tfrac12\log^{-3}(2m)\le e_j\le v_j-\tfrac12\log^{-3}(2m),\\
 \mathfrak l_j(e_j+W)\longrightarrow\infty,\qquad
 \mathfrak l_j^+(e_{j+r_m}-C_1m^{-\gamma})\le C_2,\qquad
                         e_{j+r_m}-e_j\le C_1m^{-\gamma}.         \tag{4}
 \end{gathered}
$$
参照值改变只加 $O(1)$，因为 $d_{\rm cl}(0)=O(1)$ 且带权上界给 $F_j(1/m)\le\mathcal B_j(m)+O(j)$。两孔增量满足 ShiftWindow (4)，可以在 WedgeTransfer 增大 $C_*$。用 $e_j$ 一致有界和整数带端点交换可得
$$
 \frac1{|B_m|}\sum_{j\in B_m}|e_{j\pm r_m}-e_j|
                                        \le C m^{-\gamma}.        \tag{5}
$$
确实单向差有统一上界，带符号和至多剩下两个长 $r_m$ 的端段。这里无须 $e_j$ 随 $j$ 单调。

取 $u\in[1,2]$，令 $s_j=e_j-u W$，$t_j=e_j+W$。由 (4)–(5)，除 $o(m^2)$ 个 $j$ 外，对所有 $u$ 同时有 $\mathfrak l_j^+(s_j)\le C_2$，因为 $s_j\le e_{j+r_m}-C_1m^{-\gamma}$。取 $T_0>C_2+3$，设
$$
 A_j(u)=\min(T_0,\mathfrak l_j(s_j)),\qquad
 Z_j(u)=\min(T_0,\mathfrak l_{j-r_m}^+(s_j-\Delta)).
$$
两者都在 $[0,T_0]$ 内。对任一 $j$，$Z_j$ 与 $A_{j-r_m}$ 是同一单调函数的两个平移，至多还在有限个跳点的约定有区别。因此
$$
      \int_1^2 |Z_j(u)-A_{j-r_m}(u)|\,du
        \le T_0\min\left(1,\frac{|e_j-e_{j-r_m}|+\Delta}{W}\right).
$$
这可直接平移积分区间，因两被积函数差几乎处处同号。由 (5)，右边的点数平均为 $O(m^{r-\kappa})$。可选一个全带共用的 $u$，左端不再积分时的点数平均也有这个界，且所有 $s_j$ 均非跳点。仅需避开有限集，可将平均常数加倍。

对这个 $u$，一致有
$$
                             Z_j\le A_j+o(1) .                     \tag{6}
$$
若 $A_j=T_0$ 是平凡的。其余由有界损失知 $d_{\rm cl}(s_j)=O(1)$，用 WedgeTransfer (2)。另一方面
$$
     \sum_{j\in B_m}(A_j-Z_j)
        \le O(r_m)+\sum_{j\in B_m}|A_{j-r_m}-Z_j|=o(m^2).
$$
结合 (6)，绝对差的平均也是 $o(1)$。取一列趋零的容差并用 Markov，和上文 $\mathfrak l_j^+(s_j)\le C_2$ 的点数集相交，得 $G_m$。于是 (1) 成立，且对 $n\in G_m$ 一致有
$$
                   \mathfrak l_{n-r_m}^+(s_n-\Delta)
                              =a_n+o(1) .                          \tag{7}
$$
此处可以去掉截断，因为 $A_n\le C_2$。将真实损失截断而保留 $(6)$ 对全部 $j$ 成立，免去了大亏损点数造成的误差。

## 3. 将共同零点用于每个竞争者

若 $X$ 满足第 1 项的损失界，则有统一 $d=O(1)$。用 WedgeTransfer (1) 和 $E\ge s_n$，沿任一有外部缺数组的子列有
$$
 \frac{F_n(1/m)-S_\ell(X)}n
       \ge \mathfrak l_{n-r_m}^+(s_n-\Delta)
                       +\sum_D q_D L_*(z_D)-o(1)
       =a_n+\sum_D q_D L_*(z_D)-o(1).                             \tag{8}
$$
$E-\Delta$ 可能不在目标点数的急降子窗内，但始终在可行区间内部，(7) 和 (8) 只用单调性。取 $z_h$ 小于所有极限参数中距孔至少 $h/2$ 的 $L_*$ 正下界的一半，再取小于一。若集合空则结论平凡。任何无法在距孔 $\ge3h/4$ 匹配到 $o(1)$ 精度的反例序列，沿子列都会给出一个 $q_D\ge1$，与 (8) 矛盾。由外部总平方界、[NoBubbles](NoBubbles.md)，把 $o(1)$ 提到 $C_h/m$。紧性和反例子列证明了所需的一致性。对右迹，用递增分离侧的极限构型在闭约束下可行及其实际得分即可。

第 2 项由 [WallThreshold (2)](WallThreshold.md) 直接求积。上述损失有界时，$B_y\le m^\nu$ 蕴含
$$
             p\le C m^{1+\nu+(r-\nu)/2}
$$
因为 $37/32=1+5/32$。另一个条件更强。在正则点有 $d\mu=ng^2p\,dE/(2\ell)$，且 $ng^2/(2\ell)\le C/m$。用 (1) 即得 (2)。

归一化总损失为 $\mathfrak l_n(t_n)-\mathfrak l_n^+(s_n)$，由半代数分段光滑性恰为**开区间**连续积分和其中右跳之和。把损失函数截在 $a_n+z_h$ 处再用同一等式，即得第 3 项，未混入两端跳幅。无跳时取前 $m^{-(r-\nu)/4}$ 单位下降，其量大于 (2)，可选 (3)。任一固定 $h$ 最终满足 $m^{-(r-\nu)/4}<z_h$，因此这同一选择适用于每个外部紧集。$\square$

**尚余的问题。** 结论排除在起始高压点使用距孔固定正距离的有限缺陷来补偿功。没有得到缩向自由边的完整标号，也没有把竖墙反力或上墙反力直接界为有界量。不能由完整匹配单独断言开窗有跳或无跳。

## 4. 在有跳和无跳两种情形下都能抽取极限受力图

**推论 2**　每个 $n\in G_m$ 在 $(s_n,t_n)$ 内可选一个能量和其闭值全局最优者，$\mathfrak l_n(E)-a_n=o(1)$，满足下列二者之一。

* 在此有真跳，每个闭值最优者有非零非负自应力。
* 在此正则，满足 (3)。

在两种情形下，每个固定外部紧集都有定理 1 的完整标号。分别取任一非零非负自应力或真实得分平衡，以 $B_y=1$ 归一。设 $d_e$ 是实际接触的单位步，$\theta_e$ 为其方向到最近晶向的角距，记 $q_e=l_e|d_{e,x}|$，$r_P$ 是 [IntegerPaths (1)](IntegerPaths.md) 定义的最短贯穿链最小水平流（含墙端）。则在**全部**接触上同时有
$$
   \max_e\min(l_e,\theta_e)=o(1),\qquad
   \max_e\left(q_e-\sum_{P\ni e}r_P\right)
                              \le 2/\sqrt3+o(1).                  \tag{9}
$$
因而 [OuterWork (2)](OuterWork.md) 在 $|\xi|>R+D$ 的每个紧集内可计入斜步全额及扣去上述最小流后的横步全额。仍有
$$
 \limsup\frac g2\sum_{\rm compact}
        \left(l_e-\sum_{P\ni e}r_P/|d_{e,x}|\right)|\Delta W_e|^2
       \le 2(\lim mg)(1-2R+8D)/\sqrt3<.60 .                       \tag{10}
$$
在取到参数极限的子列上解释，空和取零，包括竖分力独有的边，$W_e$ 使用实际物理格位移除以 $g$。若 $4m^2-3k^2=1$，则 $mg\to1/8$，同一上界小于 $.15$。

**证明。** 取前 $m^{-(r-\nu)/4}$ 单位下降。若有真跳承担其中正量，则取该跳起点。若某闭值最优者的接触和贴墙约束可同时严格向内松开，则沿此一阶方向移动一小段即可严格增距并保持得分趋于闭值，矛盾。由线性不等式择一定理有非零非负自应力。$B_y>0$，否则 [IntegerPaths (4)](IntegerPaths.md) 强迫仅有水平承载，未满整数宽度不能直线贯穿。无跳承担该前段时仍由 (2) 取高压点。两类均可用 (8)。

归一化后 $Y=1+o(1)$，$M=O(m^{-\nu})$ 或零。[ExcessChains 引理 1](ExcessChains.md) 保证任何固定荷载且固定角偏转的接触都距孔有正余量。在那里两端有完整匹配，物理误差 $O(1/m)$，接触只能对应晶格单位步，故这样的接触不存在。这证明第一式，第二式由该文定理 2 得到。按该文 §3，(9) 允许在 OuterWork (2) 中用实际余力，得到 (10)。末项用 $D\le1/400$ 及 $R>2D$。$\square$

(9) 并未断言 $\max l_e\theta_e=o(1)$，大水平流乘小角度仍可能有正极限。特别是上述几何和力的共同必要条件不能排除自应力与高压正则点二者同时存在。要判别真跳，需要再利用两者之间的区别。
