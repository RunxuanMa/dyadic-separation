# 斜切点上任意大端力和实际弯曲功的区别

[SlantFan](SlantFan.md) 说明尖端力可能远大于作用在整个折块上的体力。这里允许尖端的外部点参与全局传力，不把它们当固定点。结论是，一大类朝孔内平移或分层折起的传力方式，连同所有能用同一单调函数检出的组合，只能支付体力尺度的法向平方功。最后给出若要突破此估计所需的实际流路。

## 1. 受力点集上的单调检验

用 [RayTransfer §1](RayTransfer.md) 的两种孔带或 [AllClean (1)](AllClean.md) 首单位内的任意闭值最优者。用原始体力系数 $c_f\ge0$，$f_i=c_f\nabla_i S/n^2$，$\ell\asymp m$。特别 $\max|f_i|\le c_f/n$。用公共格 $\Lambda$，$e_i=\operatorname{dist}(X_i,\Lambda)$，物理坐标。由 [ReverseHeights (1)](ReverseHeights.md)
$$
                          \sum e_i\le C m.                         \tag{1}
$$
这个界只用带权表面估计、ChainBlocks 的逐点比较和内孔排除。在 $R_7$ 邻域使用时按 [SeventhRadius §4](SeventhRadius.md) 和 [SeventhForce §3](SeventhForce.md) 核对相同的输入，$d_{\rm score}=O(1)$。本篇不要求所有点有相容标号。

任选固定方向 $n_0$ 作外法向，将每条非零轴力的接触按 $n_0\cdot X$ 严格增加定向，正交者不计。记 $b_{ij}=n_0\cdot(X_j-X_i)>0$，$l_{ij}$ 为荷载。取 $a_i\ge0$，在贴墙点为零，记 $A=\sum_i a_i$。选任意一批边 $\mathcal T$。有
$$
  \boxed{\quad
  \sum_{\mathcal T} l_{ij} b_{ij}^2
   \le \frac{c_f A}{n}+
         \sum_{\rm 全边} l_{ij} b_{ij}
             (a_j-a_i+\mathbf1_{\mathcal T} b_{ij})_+ .
       \quad}                                                       \tag{2}
$$
特别若
$$
             a_i\ge a_j+\mathbf1_{\mathcal T} b_{ij}
                  \quad\text{于各定向正力接触},\qquad A\le C m,    \tag{3}
$$
则所选边之和 $\le C' c_f/m$。这一式**不含墙力**。可取 $a_i\le C(e_i+1/m)$ 来验证总量界。对 $c_f=0$，(3) 连一条正力边都不能选入。

证明只需用 $a_i n_0$ 测试实际平衡，恰有
$$
                \sum l_{ij} b_{ij}(a_i-a_j)=\sum_i a_i n_0\cdot f_i .
$$
在墙上没有代价，减去所需量即得。式 (2) 对多个测试相加也成立，若总和 $\sum A\le Cm$，则其所能覆盖的各自不同方向的功仍只需 $O(c_f/m)$ 加全部错向项。重叠测试时不要求各点的边两两不相交。

## 2. 接上真实外部的折块

在上述任一最优者及非负平衡中，取互不交的内部点块 $A_\lambda$，允许贴近孔边，没有形状要求。给每块选一个常数 $b_\lambda>0$ 和一个外法向 $n_\lambda$。若对所有从块内指向块外的正力接触都有
$$
        n_\lambda\cdot(X_j-X_i)\ge0 ,
$$
取其中法向投影至多 $b_\lambda$ 的部分作 $\mathcal T_\lambda$，则
$$
   \sum_\lambda\sum_{\mathcal T_\lambda}
               l_{ij}\big(n_\lambda\cdot(X_j-X_i)\big)^2
                \le \frac{c_f}{n}\sum_\lambda b_\lambda\#A_\lambda .
                                                                    \tag{4}
$$
用 $a_i=b_\lambda\mathbf1_{i\in A_\lambda}$ 单独测试每个块。外部如何把尖端力接到四墙、外部点有多少其他接触均无影响。若 $b_\lambda\le C(e_i+1/m)$ 于块内每点，(4) 右端 $\le C' c_f/m$，允许块数增长。可包括反复嵌套的块，只要各点所计的 $b_\lambda$ 之和满足这个界。若允许负向接触，则在右方加
$$
  \sum_\lambda b_\lambda
      \sum_{i\in A_\lambda,\ j\notin A_\lambda}
                       l_{ij}\big(-n_\lambda\cdot(X_j-X_i)\big)_+ . \tag{5}
$$

一个例子是 [SharpSlip (5)](SharpSlip.md) 的向孔内平移片。只要原格的底位移为 $O(g)$，新增法向平移为 $b_\lambda+O(g)$，$b_\lambda=o(1)$，每个内部格点满足所需的 $b_\lambda\le e_i+Cg$。片按两条向内斜步闭合（删点除外），从片内到外的跨排步若为格邻，原外法向投影为 $\alpha$，小位移不改符号。切向折边的实际法向投影恰为 $b_\lambda$，可以选入。凡出现额外缺陷接触，须另验符号或按 (5) 计入。这样也涵盖 [SlantFan §1](SlantFan.md) 的块，只要它是按上述大小**相对公共格**内移，且无负向外接触。式 (4) 不能单从两个外锚的相对位置推断这一位移条件。

例如在 $b_\lambda^2\ge c g$ 的这些块上，所计折边的轴力总和只有 $O(c_f)$，因为 $m g$ 有正下界。即使小角度取 $b_\lambda^2\ll g$ 而容许巨大的端力，全部折边仍只有 $O(c_f/m)$ 的平方功。这两项对同一个 $n$ 的任意固定多个窗逐窗成立，不要求它们的孔尖排号匹配。

## 3. 如何检验多层与相反方向

给定 $\mathcal T$ 及力的正支撑。在所有站点上向外的有向图中令
$$
   h_i=\max_{\pi\ {\rm 从}\ i\ {\rm 出发}}
                   \sum_{ij\in\pi\cap\mathcal T} b_{ij}.            \tag{6}
$$
允许空路。高度严格增加，故无环。从终点倒推得到最小的非负 $a$ 满足 (3) 的边条件。存在不花墙力的这种检验当且仅当每个贴墙点 $h_i=0$。在有此性质的所有检验中最小总量恰为 $\sum h_i$。此处所说“最小”只在这类标量检验中。

还有一条不使用最坏路径的逆向结论。将 $l_{ij}b_{ij}$ 分解成真实有向流路，质量测度记为 $\omega$，源汇为各点法向体力及墙力之差。记 $H(\pi)$ 为 (6) 中路径上的和。则
$$
 \begin{split}
   \sum_{\mathcal T}l_{ij}b_{ij}^2
       &=\int H\,d\omega,\\
   \int_{\operatorname{start}(\pi)\notin\partial(\ell Q),\
         H(\pi)\le K(e_{\rm start}+1/m)} H\,d\omega
       &\le C K c_f/m .                                          \tag{7}
 \end{split}
$$
第二行以起点非墙为条件，适用于任意 $K>0$。因为非墙各起点的源量至多 $c_f/n$，再用 (1)。即使从墙经别的点进入所考察的小片，也按原来的墙源计。这里的路径沿**局部外法向**增大，和 RayTransfer 中按正方形竖向的路径一般不同。

## 4. 应用于过量的远墙力

再用 [RayLoss §2](RayLoss.md) 的 $R_7$ 近旁假设。固定 $\epsilon>0$，上墙合力 $B_y$ 取未归一量。设 $B_y>0,\ c_f/B_y\to0$，在该文第一重序列上有
$$
                    E g B_{\rm far}\ge(2+\epsilon) B_y .
$$
则沿子列一个固定斜切点的每个充分小固定方块有
$$
             \sum_{f\subset Q_\rho} l_f(b'_f)^2\ge c g B_y         \tag{8}
$$
对大网格成立。若用 (3) 的一批检验覆盖其中的边，$\sum A=O(m)$ 且错向项的和为 $o(g B_y)$，则矛盾。因此即使允许任意多不相交的 §2 折块和任意外部的非负平衡，所计折边也只能承担 (8) 的 $o(1)$ 比例。若 (8) 主要靠这些折边且允许 (5)，则 (5) 至少为 $c' g B_y$。再取 $\mathcal T$ 为 (8) 的所有边，任一法向分解必有至少固定正比例的所需功来自墙源或
$$
                      H(\pi)>K(e_{\rm start}+1/m)
$$
的路径，$K\to\infty$ 可取任意满足 $K c_f=o(B_y)$ 者。直接用 (7) 即得。

前面三节同样适用于 $1.29$，但没有把 (8) 的比值条件搬到那里。特别，若只满足力比接近一，当前并未证明正量的 (8)。即使满足 (8)，不同标号之间的中继及错向传力仍有待分析。
