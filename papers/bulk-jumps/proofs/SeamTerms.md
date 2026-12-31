# 只按实际短边收取接缝费用

[局部通量](LocalFlux.md) 与 [斜截线](ConeDepth.md) 的证明允许把同一个 $h$ 换成短边的局部误差。此处给出所需的精确形式，供处理长弧和非直线底边。对实际点间距不作任何放宽。

## 1. 允许保留部分外部格位

$\Lambda$ 为单位三角格，物理坐标 $(x,\alpha y)$。$A$ 是任意有限单位分离点集，$B\subset\Lambda$ 有限。设
$$
                 Y_0=A\ \dot\cup\ (\Lambda\setminus B)
$$
为不交并，最小间距至少 $1-10^{-5}$。$B$ 可以漏掉被 $A$ 轻微挡住的格位，此时要对漏掉的短边付费。令
$$
 \mathcal C=\{(P,p)\in A\times(\Lambda\setminus B): |P-p|<1\},
 \qquad h_{Pp}=1-|P-p| .
$$
$V$ 是物理平面上的函数，$\operatorname{Lip}(V+y)\le\epsilon$，$\epsilon$ 为充分小的绝对常数。$y=r(x)$ 为它的零集。置
$$
          M_*=\sum_{\mathcal C} h_{Pp}(1+V(p)_+).
$$

**定理 1。** 存在绝对 $c,C>0$ 使
$$
 \boxed{\quad
          \sum_{p\in B} V(p)_+-\sum_{P\in A}V(P)
                   \ge c\sum_{P\in A} \operatorname{dist}(P,\Lambda)
                                      - C M_* .\quad}             \tag{1}
$$
无需 $M_*$ 小，也无需 $\#B\ge\#A$。若允许在 $B$ 中另加没挡住的格位，它们的正部贡献可以直接保留。更精确地，取 $\chi$ 为 ConeDepth §1 最后确定的函数，$p$ 距 $Y_0$ 至少 $.001$ 称为空缺，则 (1) 的右边还可加
$$
 c\sum_{P\in A}(y_P-r(x_P))_+
   +c\sum_{p\ \rm 空缺}\min(1,(r(x_p)-y_p)_+).                    \tag{2}
$$
第二项在读数差至少 $.4$ 时用 $L_{.4}$，较小时用 $U$，第一项用 $T$。可统一减小 $c$。

还可保留以下费用。令 $Y$ 为第 2 节的饱和延拓，$Z_T$ 为其 Delaunay 三角形的重心，$e_T$ 同 [LocalFlux (3)](LocalFlux.md)。在 (1) 右端可再加
$$
                  c\sum_{T:\ V(Z_T)\ge20} V(Z_T)e_T .              \tag{4}
$$
这是 [ConeDepth (7)](ConeDepth.md) 中 $D$ 的一部分，由 [FreeLayers (3)](FreeLayers.md) 的逐层计数给出。三项同时保留时把总系数减小。该式不要求预先在两种剖分中选同一共圆对角。

## 2. 对局部证明的修改

给出全部需要改变的估计。将 $Y_0$ **只加距已有点至少一的点**至饱和，得 $Y$。新增点及变动都局限在一个有界集合中，不要求其面积与 $\#A$ 可比。空圆半径至多一，短边仍只有 $\mathcal C$ 中的点对。记
$$
 a(z)=\sum_{\mathcal C:\ |p-z|\le100} h_{Pp},
 \qquad E_q=\min(1,\operatorname{dist}(q,Y_0))+a(q)\quad(q\in\Lambda).
$$
于是
$$
        \sum_{q\in\Lambda} a(q)(1+(r(x_q)-y_q)_+)\le C M_* .       \tag{3}
$$
因为每条短边只分给有界多个格位，$r$ 斜率有界，$V$ 对纵深的负差商在 $[1-\alpha\epsilon,1+\alpha\epsilon]$。

**三角形修正。** 在 [LocalFlux (2)–(4)](LocalFlux.md) 给每个三角形使用
$$
                     h_T=\sum_{PQ\subset T}(1-|P-Q|)_+.
$$
只在 $\min_T y<j+1$ 时需要加 $C_0h_T$。为检查 [RampPacking 引理 2](RampPacking.md) 允许如此修改，不能只作整体放大，因为外接半径已可能等于一。若三角形的最小角 $\theta$，外接半径 $R$，则
$$
     \arcsin((1-h_T)/2)\le\theta\le\pi/3,\quad
                       2R\sin\theta\ge1-h_T,\quad R\le1 .
$$
将最小角提高到 $\theta'=\max(\theta,\pi/6)$。需要改变时，可把三个角都按同一凸组合向 $\pi/3$ 移动到最小角为 $\theta'$，角误差为 $O(h_T)$。外接半径改为 $\max(R,1/(2\sin\theta'))\le1$，误差也是 $O(h_T)$。所得三角形可在不改变最高顶点的水平基准、方向只改 $O(h_T)$ 的情况下将每个顶点移动 $O(h_T)$。若原三角形全在 $j$ 以下，最后整体下移 $O(h_T)$ 保证仍在下方。由 LocalFlux §2 的一致 Lipschitz 比较得修正后的余量非负，内部还控制 $c e_T$。相邻两面 $K$ 的符号在**原剖分**上使用，没有要求这些修正三角形共同实现。

在 LocalFlux §4 近点的邻域里，一切分离误差都由该邻域格位的 $a(q)$ 支付。用 $y\ge j+1-C\xi$ 时只涉及折线近点和横距有界的邻点。变动区域无需限定在 $A$ 的邻域，只要在所有变动面及其固定缓冲中求和，$E_q$ 仍只被有界次使用。其余比较不变。故 (2) 的 Lipschitz 项用新的 $E_q$，第二项改成 $C\sum_{\min_T y<j+1} h_T\psi(x_{T,j})$。

**恢复排。** [FreeLayers](FreeLayers.md) 的 $M$ 用 (3) 的左边。内部三角形边误差和及新增点估计原样成立。末端裁区间时，$h_P$ 改为 $\sum_{Q\in Y_0\setminus\{P\}}(1-|P-Q|)_+$。遇到同排区间短缺或与前排近点的短缺时，这个量控制所需误差。其值至多 $10^{-5}$ 乘有界邻点数，且 $H_j$ 换为所涉格位的 $a(q)$ 之和（可将横缓冲由二十加到三十）。在 FreeLayers §3 中，所有这样的费用只在 $r(x_q)-j=O(1)$ 处出现，每个格位至多计有界次。三角形的显式费用用 $h_T$，直接按每条短边分到两个三角形来计重，所用 $j$ 数至多 $C(1+(r(x_p)-y_p)_+)$。

**斜截线。** [ConeDepth (3)–(6)](ConeDepth.md) 同样将所有附加的格位误差按 $a(q)$、单点分离误差按该点的实际短边和计。所有短边在 (5) 的局部近点检验中至多付有界次。特别在 (4) 的求和中，$h_T$ 被计至多 $C(1+(r(x_p)-y_p)_+)$ 次，$p$ 是相应短边格端。故总费用为 $O(M_*)$。其余吸收及面积积分未使用统一 $h$，照该文 (7)–(9) 即得 (1)–(2) 及 (4)。$\square$

可在有限区域中使用 (1)，只需在那里给出 $V+y$ 的同一 Lipschitz 上界，然后延拓。未入选的补位点数、真实外部的分离条件及实际得分的二次项仍需单独检验。
