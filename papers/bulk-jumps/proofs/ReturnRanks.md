# 避孔直线上的回落怎样耗用横移跳差

这里处理 [ReturnRays](ReturnRays.md) 的第二类。对一条避孔直线，不只限制竖力的极限位置。任何固定量的回落都把中段路径限制到有界多条相邻斜格线上，**每条**都必须弯曲，连其中未受力的格步也计。通过两种横穿投影的迹，得到沿该直线的回落上界。换线与不换线须分开。

## 1. 定理

沿用 ReturnRays 的子列，再抽取 [LinePower §1](LinePower.md) 的场和测度。用 $\Pi$ 表示两截口的联合极限，中央位置亦记录。选中央位置及斜率固定的一组直路，$|\xi_0|>R$。必要时水平反射，使路为
$$
            L:\ \xi=c+w,\qquad R<|c|\le 1/2-d .
$$
横移仍向右读，记为 $U$（不除以 $\sqrt3$）。格步切向单位向量、向右法向量和投影写作
$$
 e=(1/2,\alpha),\qquad n_0=(\alpha,-1/2),\qquad
 A=e\cdot W/\alpha=V+U/\sqrt3,\qquad Q=V-U/\sqrt3 .
$$
用 $U^l,U^r$ 等记沿 $L$ 的左、右两迹，横向正跳差记为
$J_U=U^r-U^l\ge0$，只读 $-D<w<D$ 的开段。取本组 $a-b$ 正部的本质上确界 $h_L$，按 $\Pi$ 计；无此组正质量时置零。

**定理 1。** 若 $h_L>0$，则有
$$
 \boxed{\quad
       A^l(w)-A^r(w)\ge h_L\quad\text{几乎处处},\qquad
       h_L\le \frac{G}{\alpha^3}\int_{-D}^D J_U(w)^2\,dw .
 \quad}                                                           \tag{1}
$$
特别必须在正长度上有严格横移跳差，同时反向斜投影跳差满足
$Q^l-Q^r\ge h_L+J_U/\alpha$。一条线上的 $J_U$ 不是两翼的水平接触功。

对中央位置 $\pm R$ 的路另计其质量。在其余路上正回落仅涉及可数条上述直线（两种斜率要分别计），记本组正回落的质量为 $\beta_L$。从而
$$
 \lim D_{\rm mid}\le
   \Lambda(\{-R,R\})+
   \sum_L\beta_L\min\left\{1,\ \frac{G}{\alpha^3}
                                    \int_{-D}^D J_U^2\,dw\right\}.
                                                                    \tag{2}
$$
式中 $\sum_L\beta_L\le 1-\Lambda(\{-R,R\})$。可数性用 ReturnRays 定理 1 对有理中间高度取并。与 [WingAtoms (1)](WingAtoms.md) 不同，这里读沿**整条斜线**的横移跳差，既不用 $mg\le .51$ 也不用第七宽度的特殊表。

## 2. 真实路与可改走的斜格线

固定 $0<\eta<h_L$。可取质量有正下界的实际路径族，使 $a-b\ge\eta$，整条路距 $L$ 为 $o(1)$。事实上对 $a-b>\eta$ 的极限子族取开邻域，再按 ReturnRays §3 缩窄，速度与端点共同保证全程逼近。$L$ 的中段有固定孔外余量，因 $|\xi|+|w|\ge|c|>R$；在 $|w|\le D+\lambda$ 还离竖墙有正余量，$0<\lambda<(d-D)/4$。更外面直接用两完整带。所有常数可依赖 $L,d$、固定极限及其邻域。

在 $w=\mp(D-\lambda)+o(1)$ 取两内截排。先固定 $\lambda$，再令 $m\to\infty$。删掉 $o(1)$ 质量后，内截排之间没有原水平格步。为证此点，在固定内段的稍大矩形内沿平行于 $L$ 的截线测法向力。由 LinePower §2，截力一致有界。对宽度 $\delta_m=o(1)$ 的管（足够慢使全部相关步落在其中）作法向积分，所得水平格接触荷载和为 $O_\lambda(1+m\delta_m)$，因为它们与 $n_0$ 的夹角余弦模至少 $.8$。这些边的竖分力至多为 $O(g)$ 乘荷载。实际路径使用它们的质量至多是这些竖分力之和，为 $o(1)$。端点可读内截排的首个格位，管在两端略放宽。此处不需要法向截力趋零。

用 $P=(j-i)/2$ 作向右上斜格线编号。在两内截排的路上只有右上、左上两种步，$P$ 分别不变、加一。记该路内段的首尾编号为 $P_-,P_+$。对**任何**
$$
                p=P_-,P_-+1,\ldots,P_+
$$
在两内截排上取同一编号 $p$ 的两个格位，读 $A_p^-,A_p^+$。则有
$$
            A_p^-\ge a-C\lambda-o_\lambda(1),\qquad
            A_p^+\le b+C\lambda+o_\lambda(1).                     \tag{3}
$$
$C$ 与充分小的 $\lambda$ 无关。这两个点不一定在所选力路上。

**证明。** 写下外口点编号为 $P_0$。若 $p\ge P_0$，其差为 $o(m)$，在 $-d<w<-D-\lambda$ 的固定内部带插入这么多连续左上步，其余均右上。转点可取到 $\max|U|=o(1)$ 的排，因为在完整带 $\sum_j\max |U|=O_\lambda(1)$，同时禁两端坏排仍有选择。插段离墙有余量，若出发点在左墙附近，先沿右上步进入即可。若 $p<P_0$，实际路到下内截排的编号为 $P_-\le p$。每次首次降到下一个较小编号必经向右横接触，沿该步 $\Delta V>0,\ |\Delta U|\le Cg(\Delta V)^2$，故 $\Delta A\ge0$。按首次记录使用这些横步，到首次取到 $p$ 即止。记录之间和首尾只走同一编号的右上直线，所占排隙互不重叠。格位在两记录的横坐标之间，靠墙也不出界，最后一段到内截排仍远离右墙。所用位置都距 $L$ 为 $o(1)$。

在 $w<-D-\lambda$，用 [VerticalWork (5)](VerticalWork.md) 沿所选格步，累计不利投影误差 $O_\lambda(g)$，起点长排 $U=o(1)$。在 $|w+D|\le\lambda+O(1/m)$ 只用固定邻域的 $|W|\le C$，逐格误差 $O(g)$，共 $O(\lambda)+o(1)$。这给 (3) 第一式。把两坐标同时反射、倒走力路，编号变为常数减 $P$，投影变为常数减 $A$，同一证明给第二式。这是 [RayTransfer §4](RayTransfer.md) 的记录比较，所用编号范围扩大到了全部经过的编号。$\square$

## 3. 逐条线的弯曲和宏观迹

沿一条编号 $p$ 的右上直线，用 $\Delta$ 记格步差分。即使没有接触，分离仍给
$$
        \Delta A\ge -\frac{g}{2\alpha}|\Delta W|^2 .
$$
从 (3) 得
$$
  a-b-2C\lambda-o_\lambda(1)
          \le\sum_{p\ {\rm 上}}(\Delta A)_-
          \le\frac g{2\alpha}\sum_{p\ {\rm 上},\ \Delta A<0}
                                               |\Delta W|^2.      \tag{4}
$$
只取内截排之间。取 $2C\lambda<\eta/2$。在包含各条所用线的固定孔外管中，全部格步的 $g\sum|\Delta W|^2=O(1)$，由 BoundarySquares。因此所有这些路径经过的内段编号的**并集**大小至多 $C_L/\eta$，常数与充分小的 $\lambda$ 无关。特别每路左上步数也至多为这个数。并集可有不相邻的块，未限制两个块之间的距离。

现按 $w$ 向上读一条这样的线。对 $\Delta A<0$ 的步，$|\Delta A|=O(g)$，故 $\Delta V=-\Delta U/\sqrt3+O(g)$，于是
$$
            |\Delta W|^2=\alpha^{-2}(\Delta U)^2+O(g).
$$
在此编号上均匀按格位读 $w$，除去长度趋零的子集，两个端点的 $U$ 均在 $[U^l(w),U^r(w)]+o(1)$ 中。这正是 [LinePower §3](LinePower.md) 的横穿投影取样，这里只用原水平方向。具体地，从所读点左右各走宏观长度在 $[\epsilon,2\epsilon]$ 的水平段，分离的不利增量合计 $O(\epsilon)+o(1)$。取各侧平均，固定 $\epsilon$ 时有界场的强 $L^1$ 收敛给出均匀格段延拓后的 $L^1(dw)$ 收敛，每个格位所占权至多 $C/(\epsilon m^2)$。令 $\epsilon\downarrow0$ 得两迹。它们可按水平截线取，因 $U$ 横向不减，且这组迹与 LinePower 的投影迹相同（两种平移相差沿 $L$ 的一个趋零平移）。端点差一排用 $L^1$ 平移连续性。格位值有界，所以
$$
      \limsup_m\frac1{2m}\sum_{p\ {\rm 上}}(\Delta U)^2
           \le\int_{-D+\lambda}^{D-\lambda} J_U(w)^2\,dw .
$$
(4) 给出 $\eta-2C\lambda$ 的上界。先令 $\lambda\downarrow0$ 再令 $\eta\uparrow h_L$，得到 (1) 第二式。这里 $1/(2m)$ 是一步的 $w$ 时间，不是欧氏切向长度。

为得第一式，取一列上述高回落路的外口端值趋于 $a_*,b_*$，$a_*-b_*\ge\eta$。对 $L$ 左边所有小的固定偏移量 $v>0$，从下口先在完整带中插入约 $mv$ 个左上步，到达平行线 $\xi=c+w-v$，随后沿直线上行。可以同时对一条小开段中的所有编号如此做，分别选择好转排。离两口的真实端点足够远再转，所有这些线均在固定孔外。若某处靠近左墙，先走固定小段右上步再插入，内截排仍有固定墙余量。至 $-D-\lambda$ 处费用为 $o_\lambda(1)$。之后走到 $D+\lambda$，对全部不同格线的负投影误差和为 $O(1)$，仍由 BoundarySquares。因此任一这样的小开段内，在除去 $o(m)$ 条线后 $A\ge a_*-o(1)$。用强 $L^1$ 极限再取单侧迹得 $A^l\ge a_*$。同法从上端倒行在右侧得 $A^r\le b_*$。此处只用固定的充分小 $\lambda$。两迹存在见 LinePower §1。按可数的 $\eta\uparrow h_L$ 取交，即得 (1) 第一式及定理。$\square$

## 4. 哪些是带力接触

记 $L^\circ=L\cap\{-D<w<D\}$，以 [LinePower](LinePower.md) 的记号 $\mathcal P_e$ 只计真实的 $e$ 向格接触。若有质量至少 $\beta>0$ 的高回落路满足 $a-b\ge\eta$，逼近 $L$，且在每个固定小 $\lambda$ 的上述内段中始终走右上步（允许对每个 $\lambda$ 删 $o(1)$ 质量），则
$$
                          \mathcal P_e(L^\circ)\ge\eta\beta .     \tag{5}
$$
事实上沿这些路内段每步有 $\Delta A=-g|\Delta W|^2/(2\alpha)$，实际竖流量为 $l_f(\alpha+O(g))$。在 (4) 的中间式乘路径流量求和，全部功只需计一次。对两内截排的闭子段，先用任意固定小闭管的上极限，再令管宽趋零、$\lambda\downarrow0$，得到 (5)。

若允许换线，(4) 仍有效，(5) 右侧的费用则可以分流。对固定小 $\lambda$ 的高回落族，记 $\mathcal S_m$ 为这些路径所用的所有左上接触的并集，只在内段计。沿左上接触 $\Delta Q=-g|\Delta W|^2/(2\alpha)$，故
$$
 \boxed{\quad (\eta-2C\lambda)\beta\ \le\
     \mathcal P_e(L^\circ)
        +\liminf_m\sum_{f\in\mathcal S_m}l_f\,(-\Delta U_f)_+ .
 \quad}                                                          \tag{6}
$$
这里沿路向上取差。因为 $\Delta A=\Delta Q+\Delta U/\alpha$，每路左上步数有界，$O(g)$ 的总积分误差可略。对右上接触用前述上极限。若取下极限，先在达到它的子列上作此计算。由此没有把非接触格步的弯曲直接计入实际功。
