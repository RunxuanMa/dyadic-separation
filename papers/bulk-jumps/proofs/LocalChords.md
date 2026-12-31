# 真实横荷载超过两侧横移的部分只能由原子或入口供给

这是 [ChordBalance](ChordBalance.md) 的局部加强。改测横移与阈值中的较小者，配合 [LoadQuantiles](LoadQuantiles.md)，就不必先把余项在整条线上积到零。适用于三个晶向，法向力原子可以稠密。

## 1. 定理

在 LoadQuantiles 的矩形内取任意一个晶向作为横向。用 [LinePower §1](LinePower.md) 的 $U^\pm,V^\pm$ 记两侧宏观横、竖移迹，横向位移仍除以 $s=\sqrt3$。取趋向本线的带，使两端排的横移强收敛到两迹，所有带内横荷载、功及标记测度收敛到这条线上的限制。记 $|u|+|v|\le B$，$\Lambda_a$ 是 $\Lambda$ 的纯原子部分，$\beta=\lim mg/s$。记
$$
       \nu_x(\mathbb R)=q(x),\qquad
       F(x)=\beta^{-1}\int z\,\nu_x(dz),\qquad
       p\,dx=\text{线上横接触功}.
$$
横向右读。$U^\pm$ 非减。在开内段 $I$ 取任意非减阈值 $C(x)\in[-B,B]$，要求 $C\ge\max(U^-,U^+)$，可取等。定义
$$
             \Phi=\beta^{-1}\int(z-C)_+\,\nu_x(dz),\qquad
             p_{>}=\sum_{j} \mathbf1_{\{U_j>C\}} p_j .            \tag{1}
$$
各 $j$ 为按最大横荷载列出的实际排极限，用 [RowMoment](RowMoment.md) 的 $U_j,q_j,p_j,a_j$，仅需前任意有限个名次的可列并。由 [LinePower (5)](LinePower.md)，$p=\sum_jp_j$。

**定理 1。** $\Phi$ 局部有界变差，且
$$
 \boxed{\quad D\Phi+p_{>}\,dx
       \ \le\ 2\sum_j q_j a_j (U_j-C)_+\,dx +6B\Lambda_a
       \ \le\ 4B\beta\Phi\,dx +6B\Lambda_a .\quad}                \tag{2}
$$
在 [WingTraces](WingTraces.md) 的整翼，从墙向内且 $C\ge0$ 时，(2) 在墙左延零后**包括墙**。在旋转的内段，把横轴倒过来可取 $C=-\min(U^-,U^+)$（自新的起点读），得到原坐标下从右端向左传播的低于两迹部分的估计。

例如，令 $c=4B\beta$。任意 $a<b$ 在内段中有
$$
 e^{-cb}\Phi(b+)+\int_a^b e^{-cx}p_{>}(x)\,dx
    \le e^{-ca}\Phi(a-)+6B\sum_{a\le x\le b} e^{-cx}\Lambda(\{x\}).
                                                                    \tag{3}
$$
墙端版本可以用 $a=0,\ \Phi(0-)=0$。一个直接推论是无原子整翼上几乎处处
$$
                 \operatorname{supp}\nu_x
                          \subset(-\infty,\max(U^-,U^+)] .        \tag{4}
$$
由 [DiffuseWings (1)](DiffuseWings.md) 的矩等号，此时甚至有 $\nu_x=q(x)\delta_{U^-(x)}=q(x)\delta_{U^+(x)}$。**所有**荷载都取这个值，允许其中一部分分散在最大荷载各自趋零的排上。

## 2. 选带和选表

在内段用稍大的紧段，端点避开 $\Lambda$ 原子。照 [WingTraces §2](WingTraces.md) 用上下各 $r_m$ 至 $2r_m$ 尺度的好排，$r_m\to0,\ mr_m\to\infty$，在距线最近的排隙配对竖流，配距 $\le r_m$，丢弃质量趋零。只需口排的横移强收敛，由两侧强迹及平均选排。可以同时选好横、竖移强收敛。内段的左右截口不必横力趋零，横边上穿口竖流总量为 $O(g)$，斜步穿口荷载在端点附近按宽 $\sqrt{r_m}$ 平均为 $O(\sqrt{r_m})$，见 [LinePower §4](LinePower.md)。以下均用内紧支测试，故侧口不另出功项。整翼沿用原来的低荷载右口。真实标记测度可先在稍大矩形按中点带标记取弱极限，再做选带，因而和横荷载一起按内外带夹逼取到线上限制。

以 $x$ 为配对标签，路径测度为 $\mathfrak p_m$，保留的贯穿路径所有横坐标距 $x$ 至多 $C_0 r_m$。按 [ChordBalance §3](ChordBalance.md) 及其引用的局部估计，沿真实竖力路径的水平步增高和 $H$ 一致可积，投影到标签有
$$
                         [H]=2p\,dx .                             \tag{5}
$$
方括号指按 $\mathfrak p_m$ 计的标签弱极限，沿子列读。配到 $\Lambda_a$ 的有横步路径质量趋零，用首横步的 $C_0/m$ 列界和配距趋零。故 $H$ 在该部分积分趋零。这里也可由极限受 $\Lambda_a$ 支撑和 (5) 得出，但需先截断 $H$。

取表含前 $N$ 名、两个口、[LoadQuantiles §2](LoadQuantiles.md) 的全部分位排。再用 [ChordBalance §2](ChordBalance.md) 的办法在每个初始排两旁各填至低平方变化的排，$b_N\ge4,\ N/b_N\to0$。内段可取任意奇偶，整翼仍只用长排封住缺口。初始排至多 $C_1(N+1)$，故在两表排间有漏排的弦端仍满足
$$
           \sum_{a,b:b>a+1}\int(E_a+E_b)\le C_2 (N+1)/b_N .       \tag{6}
$$
口排负变差为零时其项可省。这里 $E_j$ 是所有水平格邻的 $|\Delta W|^2$ 的逐格弱星极限，$(D U_j)^-\le(\beta/2)E_j\,dx$，$p_j=q_j E_j/2$。这两式不需要 $q_j$ 连续。单排的 $Q_{mj}$ 和 $u_{mj}$ 仍有强 $L^1$ 极限，由有限变差。先固定 $N$，对所用极限对角抽列。

## 3. 只需负导数的上界

记 $h(x,z)=(z-C(x))_+,\ k(x,z)=z-h(x,z)=\min(z,C(x))$。用插值标记测度 $\widehat\nu_{N,x}$，置
$$
                 A_k=\beta^{-1}\int k(x,z)\,d\widehat\nu_{N,x}.
$$
由 [LoadQuantiles (3)](LoadQuantiles.md)，$F-A_k\to\Phi$ 于 $L^1$。沿一条路，$L_k=\sum\varepsilon \Delta k(x,z)$，只计内部斜步，$z$ 在表排读 $U_j(x+)$，其间线性插值，$C$ 也取右迹。整个求和用同一标签 $x$。$L_h,L_{\rm id}$ 类同。真实下上口带内端点记 $i,o$，入、出号为 $\varepsilon_-,\varepsilon_+$。

重复 [ChordBalance (11)–(12)](ChordBalance.md) 的两次平衡测试，在原子处保留真实端点，得
$$
 \begin{split}
 F' &=p\,dx+[\,v_i+\varepsilon_-u_i-v_o-\varepsilon_+u_o\,],\\
 A_k' &=D_k+W_k\delta_0+
       [\,\varepsilon_- U^-(x+)-\varepsilon_+U^+(x+)+L_k\,] .
 \end{split}                                                      \tag{7}
$$
内段不计墙项。这里 $k(x+,U^\pm(x+))=U^\pm(x+)$。在墙端 $W_k\ge0$，每笔墙力都在长排，表上长排的 $U_j(0+)\ge0$，未列长排的两端也都为长排，且 $C(0+)\ge0$。

为明确测度和符号，固定表后先把 $U_j,C$ 向右读值作光滑卷积，必要时在端外常值延拓，再用 $k_\zeta(z,c)=z-h_\zeta(z-c)$，其中 $h_\zeta$ 从下方平滑逼近正部、$0\le h_\zeta'\le1$，在 $[\zeta,\infty)$ 斜率为一。在有限格上先读这些固定光滑测试，$m\to\infty$ 后让空间卷积尺度趋零，最后 $\zeta\to0$。在 (7) 的斜力项有 (12) 所用的每弦总变差控制，所以即使原子位置也收敛到所指定的**插值右迹**。真实端点在第一式未经卷积。

$D_k$ 是只令水平测试随空间变化产生的测度。对单个表排，光滑近似的导数中 $C'$ 的贡献非负，负项至多由
$$
         (1-h_\zeta'(U_j^\eta-C^\eta))
                      \frac{\beta}{2}(E_j)^\eta
$$
支付，$\eta$ 表空间卷积。乘 $q_j/\beta$，先让 $\eta\to0$ 再令 $\zeta\to0$，负项至多为 $\mathbf1_{\{U_j\le C\}}p_j\,dx$，用有界收敛即可。无需在横移跳点给 $q_j$ 指定乘积。未列排按 (6) 两端的负导数上界及 $q$ 有界处理。故有
$$
                 D_k\ge-\sum_{\rm 表}\mathbf1_{\{U_j\le C\}}
                                      p_j\,dx -\xi_N,\qquad
                   \xi_N\ge0,\quad\|\xi_N\|=o_N(1).               \tag{8}
$$
漏排段只计每个端点一次而不乘段长。$D_k$ 的有界性只需在固定表下成立，来自有限个表值的 BV 界。取极限时只丢非负项。

## 4. 把真实端点留到最后

由 (5)、(7)–(8) 及逐排功之和不超过 $p$，有
$$
 \begin{split}
 (F-A_k)' +\sum_{\rm 表}\mathbf1_{\{U_j>C\}}p_j\,dx
                      &\le [D_{\rm 路}]+\xi_N,\\
 D_{\rm 路}&=H+v_i-v_o-L_k\\
       &\quad+\varepsilon_-(u_i-U^-(x+))
                     -\varepsilon_+(u_o-U^+(x+)).
 \end{split}                                                       \tag{9}
$$
核对系数时，$F'$ 中的 $p$ 和 (8) 移到右边的至多一份 $p$ 合起来恰用 $[H]$，没有再减一遍横步增高。

在 $\Lambda-\Lambda_a$ 上，[ChordBalance §3](ChordBalance.md) 的全部弦端和中间排平均振幅论证适用，因为每次只需避开可数个不连续点。因此真实口横移可换成 $U^\pm(x+)$，且
$$
                 H+v_i-v_o-L_k=L_h-S,\qquad
                 S=v_o-v_i-H+L_{\rm id}.
$$
逐标签用 [ChordSigns (4)](ChordSigns.md)，阈值在同一条路上固定。因 $h(x,U^\pm)=0$，得到
$$
        [D_{\rm 路}]_{\rm 无原子标签}
          \le 2\sum_{\rm 表} q_j a_j (U_j-C)_+\,dx+\zeta_N,\qquad
                           \zeta_N\ge0,\quad\|\zeta_N\|=o_N(1).    \tag{10}
$$
详言之，只删走过表外横步的路，质量上极限 $O(N^{-1/4})$，用 $H$ 一致可积及 $|L_k|\le2B$。每个有横步的表排在一条好路上只计一次。按其首横步取样，边缘极限受 $q_j a_j\,dx$ 控制，故 $C$ 的可数多个不连续点亦可忽略。固定 $N$ 后才令 $m\to\infty$。这里 $|L_k|\le2B$ 由表排时间变差的望远镜界，即 [LoadQuantiles (2)](LoadQuantiles.md)，在右迹上也成立。

在 $\Lambda_a$ 上，$H$ 的积分趋零，$|v_i+\varepsilon_-u_i|,|v_o+\varepsilon_+u_o|\le B$，两项端表值各至多 $B$，且 $|L_k|\le2B$，所以
$$
                      [D_{\rm 路}]_{\rm 原子标签}\le6B\Lambda_a. \tag{11}
$$
这两种标签是配对的基底测度上的分拆，先取其各自的路径测度再取弱极限。除 $H$ 外的项有界，$H$ 可一致截断，因此不会把原子部分搬到别处，也不会因原子稠密而需要找无原子的开邻域。

最后先保留 (9) 左边任意固定有限个名次，右边的表排和上界于全部名次的和。可在初次对角化时也保留每个表排与每个固定名次的相等或不等关系。若一排的名次趋于无穷，其最大横荷载趋零，$q_j=0$。令 $N\to\infty$，用 $F-A_k\to\Phi$ 通过分布导数，再增加左边名次数即得 (2) 首式。末式用 $a_j\le2B$ 和 $\sum q_j\delta_{U_j}\le\nu_x$。右边是局部有限测度，因而 $\Phi$ 局部 BV。乘积分因子给 (3)。$\square$

**尚余的障碍。** (11) 的 $6B$ 是上界，不表示每个原子都能传递这笔差额。真实集中点的入射读数仍在 (9)。要排除由集中点出发的传力，不能把 (6) 的小量或标记耦合用于断言该处 $u_i$ 等于右迹。本篇约束的是各晶向线上实际力和位移，不是得分的导数积分本身。
