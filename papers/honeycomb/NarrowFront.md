# 参数 $G$ 增长时，只需控制它与位移误差的乘积

本篇加强 [FrontBudget](FrontBudget.md) 的系数及 [ExitMark](ExitMark.md) 的适用范围。沿斜切方向的长段与横向短段分开使用，可将一个正方形上的面积误差改为窄条上的误差。

## 1. 结论

容许第二重极限中 $G$ 无界。若 [StableRoof (2)](../bulk-jumps/proofs/StableRoof.md) 的实际积分误差满足
$$
                     G\mathcal E\ \longrightarrow\ 0,             \tag{1}
$$
则 [FrontBudget (2)](FrontBudget.md)、[FullWall (3)](FullWall.md) 仍成立。另加 [ExitMark (1)](ExitMark.md) 及相同的实际最优性、平衡输入，则四个交点处的薄层功消失，整面墙仍有
$$
               1\le\liminf E g B_x\le\limsup E g B_x\le2 .
$$
第一重极限仍须有 $mg\to G\in(0,\infty)$。这里没有把 $G$ 放在第一重序列内随 $m$ 变化。[StableRoof](../bulk-jumps/proofs/StableRoof.md) 给 $\mathcal E\to0$，没有给 (1) 所需的速度。

## 2. 每侧平台到斜界的距离只付一次

在 [FrontBudget §1](FrontBudget.md) 的固定交点矩形内，记 $x_f(w)$ 为当前斜界，$U$ 为物理横移除以 $g$，$V$ 为向内高度。先做宏观极限。取稍小矩形和任意充分小的 $t>0$。若 $|x-x_f(w)|\ge t$，所在侧的常值目标为 $(0,v_*)$，则
$$
       |U|+|V-v_*|\le C\mathcal E/t                              \tag{2}
$$
几乎处处，常数与 $t,G$ 无关。在再小的固定矩形上，实际格位也有同一上极限界，可增大绝对常数。

确实，从矩形两侧最外的两个固定常值区，用 [SeventhCore §3](SeventhCore.md) 及横向单调，整个小矩形宏观场 $|U|\le C\mathcal E$。令 $Q$ 是平行斜界的上行投影，即 $V\pm U/s$ 中相应一支。若 $|Q-v_*|>\lambda$，按偏差正负沿这条斜向前行或后退一段**固定**长度。与斜界的横距不变，投影仍有同号至少 $\lambda$ 的偏差。在此段每处，另两个轴向上至少一个有向投影与目标差达 $c\lambda$。保留固定比例的同方向起点，再沿它们走长度 $c't$。取 $c'$ 足够小，均在原平台。所得点集的面积至少 $c''t$，两权有统一正下界。故 $\lambda\le C\mathcal E/t$。可对矩形内部卷积后取极限。由 $U$ 的界得到 (2)。真实格位按 SeventhCore (7) 再作一次短距离传播，先对所选 $G,t$ 取 $m$ 极限。所用小块可以依赖这两个参数，(2) 的系数不依赖。用横距 $t/2$ 的宏观界包住横距 $t$ 的真实格位。

现在在给定的第二重序列中挑 $t=t_R>0$，使
$$
     t\to0,\qquad \mathcal E/t\to0,\qquad G t\to0 .
$$
例如 $\mathcal E>0$ 时取 $t=\sqrt{\mathcal E/(1+G)}$，若 $\mathcal E=0$，第 $k$ 个第一重极限可取 $t=1/[k(1+G)]$。按 FrontBudget (1)，$|U|,|V|$ 有共同上界。在斜界两侧距离至多 $t$ 的区域沿横格步向两边夹到距离 $2t$ 的格位，得
$$
   \limsup_m\max |U|\le C(\mathcal E/t+Gt)=o(1) .                 \tag{3}
$$
这是整个固定小矩形的结论，右端的趋零在第二重极限。它足以替代 ExitMark (4)。

## 3. 移动截断不会漏掉交点的功

在一条过渡高度上记 $r_R=x_f(\pm D)$。先在每个第一重极限中工作，取要计入的 $o(m)$ 排，仍允许前后扩到给定排。此层的斜界相对 $r_R$ 偏移 $o_m(1)$。令 $0\le\chi_R\le1$ 在 $|x-r_R|\le 2t$ 为一，$|x-r_R|\ge 3t$ 为零。在固定小矩形内，截断没有计入的部分分属两段，各自与目标的实际格位偏差至多 $C\mathcal E/t+o_m(1)$，由 (2) 在稍宽范围应用。按 [ThinLayer (2)](ThinLayer.md)，漏掉的功至多 $C\mathcal E/t$ 的上极限界。其系数独立于工作区间余量和 $G$。虽一次可能需要许多局部矩形，但薄层只支付一次竖力。故这些功在第二重极限消失。

入口、出口用 $V-b$ 乘竖力的项也只漏去 $o(1)$。在靠墙的平台用 (2)，在另一侧因 $x>r_R$ 且离它有当前第一重的正距离，按 [VerticalCone (2)](../bulk-jumps/proofs/VerticalCone.md) 没有极限竖力。这一步只涉及带权项，不要求 $\chi_R$ 捕获全部竖力。无权的项用
$$
  \limsup_{R\to R_7}\int\chi_R\,d\Lambda_R
                  \le\bar\Lambda(\{r_7\}),
$$
把变化区间先置于任意固定闭邻域后取弱极限即可。故这个方向的估计仍有效。

## 4. 包络的条带宽度也取 $O(t)$

把 FrontBudget §§3–5 的包络支撑限定到 $|x-r_R|\le4t$，右侧平均段可取偏移 $[5t,6t]$，工作区再加 $t$ 缓冲。变窄的是横宽。每个第一重极限中排数为 $o(m)$，最终为 $o(tm)$，所有锥比较均可进行。由 [BoundarySquares (1)](../bulk-jumps/proofs/BoundarySquares.md)，不用分片就有
$$
     \limsup_m g\sum |\Delta(U,V)|^2\le C G t .
$$
真实格位的共同有界性见 FrontBudget (1)。对右侧 $c_j$ 的变差，首尾平均高度误差至多 $C\mathcal E/t+o_m(1)$，其他误差分母为 $tm$，在第一重就消失。由 (3) 包络的端排校正也趋零。包络横步总变差为 $O(tm)+o(m)$，因为斜线的条数和顶排长度均按本工作带计。因此非满排 Cauchy 估计中的两个平方因子在第一重极限都至多 $C Gt$，合起来也是 $O(Gt)=o(1)$。截断斜率 $O(1/t)$ 是当前第一重极限的固定量，乘 [ThinLayer (4)](ThinLayer.md) 的趋零误差仍消失。

故薄层内截断计费的结论保持。结合 §3 和 (3) 便可逐项沿用 FullWall 及 ExitMark 的论证。特别是 ExitMark 的短转段先对当前序列和 $G$ 取极限，允许依赖参数选取固定的 $\lambda$，无须在所有第一重极限间共享长度。$\square$
