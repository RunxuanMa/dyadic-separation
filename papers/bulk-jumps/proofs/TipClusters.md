# 第一深窗里负功所需的连通缺陷

[RankVariation (6)](RankVariation.md) 原先检验整个孔边的接触。以下把检验限制在六个切点的任意固定小邻域。还可以先略去很轻的一批荷载，并只考虑删去近格点后仍连通的**大分量**。这个结论对实际非零得分体力成立，亦用于 [SupportBand](SupportBand.md) 的支撑斜率。

## 1. 检验和局部化

取固定正孔紧带，$d\le D_0$，$1.28\le E\le1.31$，$c_0\le mg\le.51$。采用 [ArcWork](ArcWork.md) 的最优者和记号。用 $B_y=1$ 归一后的实际平衡，$M\le C m^{-.165}$。$T_j$ 是当前连续孔的六个切点。下文用 $d_{ij}=X_j-X_i$ 表示物理接触向量。

取一个站点集 $I$。锚是其中 $e_i=|X_i-p_i|\le m^{-.05}$ 的点，置 $Z_i=p_i$。其他点允许 $|Z_i-p_i|\le1$。设
$$
      D(I)=\frac1g\min_Z\,
             \sum_{\substack{ij\text{ 接触}\\ i,j\in I}}
             l_{ij}\big(d_{ij}\cdot(Z_j-Z_i)-1\big)_+ .           \tag{1}
$$
各无向接触只计一次。它是有限凸问题，最小值可达。也可以把圆盘改成含它的固定大小正方形，得到线性规划，下述结论同样成立。$D(I)$ 随集合扩大不减。定义两种检验集
$$
 \begin{split}
 I_\rho&=\{i:\min_j|Y_i-T_j|\le\rho\},\\
 I(a)&= I_{C_0a}\ \cup\ \{i:\operatorname{sdist}(Y_i,K_m)\ge b a^2\}.
 \end{split}                                                       \tag{2}
$$
有向距离朝占据区为正，$b$ 用 ArcWork 的常数，$C_0$ 固定充分大。

进入 [CompactPorts](CompactPorts.md) 的序列，固定任一许可的六口截线选择，以 $L_m$ 记 [RankVariation §2](RankVariation.md) 所用的负功和。这要求每个固定外部紧集有完整共同匹配，误差 $O_{\rm loc}(1/m)$。不要求在收缩余量上也成立。

**引理 1**　对任意固定 $\rho>0$ 有
$$
              -o(1)\le L_m\le D(I_\rho)+o(1).
                                                                    \tag{3}
$$
上界还可用 $D(I(a))$，其中 $m^{-.01}\le a=o(1)$ 任取。该引理对每一种固定的许可截口选择均成立，包括 [ChainRanges](ChainRanges.md) 所需的较小振幅检验。

**证明。** 下界由 CompactPorts 引理 2、3。先用 [VirialRemainder §2](VirialRemainder.md) 围出 $U_m$，包含孔及固定厚度的邻域。用 ArcWork 的角度和高度选 $B$。有 $B\subset U_m$，且距其边界有固定正余量，只须使 $a$ 充分小。当站点在孔管内、$z_i\le H$ 且 $i\notin B$ 时，$i$ 必在某个保留角区间，$|Y_i-T_j|\le C_0a/2$。这里使用弧长对法向角的一致 Lipschitz 界，$H\le2ba^2$ 及 $z_i\ge-C/m$。所以 $B$ 外的点全在 $I(a)$ 中。

对 $I(a)$ 取 (1) 的解，在 $B$ 外置 $W_i=X_i-Z_i$，在 $B$ 内置零。若改用 $I_\rho$，先把 $a$ 固定到上述要求且 $C_0 a<\rho/2$。此时 $B$ 外在 $I_\rho$ 以外的点以及与它们相邻的 $B$ 外站点，均有 $z_i\ge ba^2$ 或在管外。事实上如有一点 $z_i\le H$，这点及其全部邻点都在 $I_\rho$ 中。故缺少的点和所有跨出 $I_\rho$ 的边在 $B$ 外只涉及锚，取 $Z_i=p_i$，投影超额为零。这里及下文，任意两个锚的单位接触均对应单位格步。

两种选择都满足
$$
 |W_i|\le C m^{.05} e_i,\qquad
      \frac1g\sum_i |f_i|\,|W_i|
        \le \frac{C M m^{.05}}{g m^2}\sum_i e_i=o(1)               \tag{4}
$$
由 [ReverseHeights (1)](ReverseHeights.md)。在围域边界的固定小邻域，$W_i=X_i-p_i$。以 $W/g$ 在 $U_m$ 内测试实际平衡，按 VirialRemainder (7)，
$$
       \frac1g\sum_{ij\text{ 内边}} l_{ij}d_{ij}\cdot(W_j-W_i)
                               =-L_m+o(1).                        \tag{5}
$$
$B$ 内部边给零，穿过 $B$ 的边由 ArcWork (1) 给绝对和 $o(1)$。余边的负部已计入 (1)，因为 $|d_{ij}|=1$。得到 (3)。特别地，从未给 $B$ 内的接触假定零力。证毕。

## 2. 检验不能只靠小分量失败

把 $I$ 中非锚点按**正荷载接触**连成分量 $C$。记 $D_C$ 为只用至少一端在 $C$ 的边所作的 (1)，另一端如为锚仍然固定。则
$$
      D(I)=\sum_C D_C,\qquad
      D_C=0\quad (|C|\le k_m),\qquad
               k_m=\left\lfloor\frac{\log\log m}{4\log5}\right\rfloor .
                                                                    \tag{6}
$$
第一式由独立变量和锚间零超额。第二式用 [SmallClusters](SmallClusters.md) 取 $\delta=.05$，其单位边给 $d_{ij}\cdot(Z_j-Z_i)\le1$。对任一分量还有两个直接上界
$$
   gD_C\ \le\ \min\left\{
       \sum_{i\in C,\ j\ {\rm 锚}} l_{ij} e_j,\quad
        2\!\!\sum_{\substack{ij\ {\rm 涉及}\ C\\
                              |p_i-p_j|\ge\sqrt3}}l_{ij}\right\}.
                                                                    \tag{7}
$$
第一项在 $C$ 取 $Z_i=X_i$，第二项取最近格点。用 $|p_j-p_i|\le1+2/\sqrt3$ 即可。各和只计 $I$ 内实际接触。

若 $D(I)\ge c$，可先删总荷载小于 $cg/10$ 的任意一批接触，再划分非锚点。删后测试仍大于 $c/2$，因为任一允许位置的逐边超额不超过 $2+2/\sqrt3<4$。固定大小正方形的版本相应减小删除系数。因而在这些大分量中，至少有一个同时涉及锚及最近格距至少 $\sqrt3$ 的正荷载接触。它有超过 $k_m$ 个非锚点，物理直径 $\gtrsim\sqrt{k_m}$，后者用单位分离。按 (7)，所有 $D_C>0$ 分量的锚侧荷载之和至少 $(c/2)g m^{.05}$，大格距接触荷载之和至少 $cg/4$。这些是总和下界，不能归到同一个分量上。

## 3. 回到真实支撑和真实开窗

使用 [VerticalRelay §1](VerticalRelay.md) 的真实竖力路径分解，记
$$
 P_*=\mathfrak p_0\{\pi:L(\pi)\ge .002\}.
$$
$L(\pi)$ 为规定横步上增高的总和减最大项，和六口负功 $L_m$ 无关。当 $4m^2-3k^2=1$ 时，以下还可用
$$
             P_*=\mathfrak p_0\{\pi:L_2(\pi)\ge10^{-4}\}
$$
替换原式的路径检验，$L_2$ 的扣除规则用 [PairRelay (1)](PairRelay.md)。两事件未必包含，替换指另有一份结论。

**定理 2**　固定充分靠近零的正孔紧带。任给固定 $\rho>0$，有 $c>0$，使下列情形的任一所述最优者、平衡、路径分解都满足
$$
        \boxed{\qquad P_*\ge c\qquad\text{或}\qquad
                                D(I_\rho)\ge c .\qquad}           \tag{8}
$$
也可用 $I(m^{-.01})$ 替换 $I_\rho$。后一检验集在六处 $C_0m^{-.01}$ 邻域以外，只需要非锚点总数 $O(m^{.042})$。各结论都对充分大网格成立。

* [PrescribedLoad (1)](PrescribedLoad.md) 的所有预定支撑，取任一闭值最优者和符合该式的任一非负平衡。若支撑值连续，还可取 [DeepFaces 定理 1](DeepFaces.md) 的第二份平衡及所述凸组合。
* [ForcedFlow 定理 1](ForcedFlow.md) 的开子窗 $s_n<E<t_n$，取 $\mathfrak l_n(E)\le a_n+z$，其中 $z>0$ 充分小而固定。取闭值最优者上的任一非零非负自应力，或正则点上归一前 $B_y\ge m^{.165}$ 的实际得分平衡。

在后一开子窗的前 $z$ 个归一化损失单位中，允许选到一份违反 (8) 的正则最优者、平衡及分解的部分，包括允许选小上墙力的平衡，所占归一化连续损失至多
$$
                      O(m^{-(r_{\rm win}-.165)/2}).               \tag{9}
$$
开端右迹和末端闭值取法同 ForcedFlow (3)。不把端点跳幅或支撑位置的下折计为连续损失。

**证明。** 沿反例序列先令 $c\downarrow0$，第二种情形同时令 $z\downarrow0$。在两种情形都可先固定正孔极限及 $G=\lim mg$。得到 $B_y=1,\ M=O(m^{-.165})$，外部任一固定紧集的完整匹配和 [WingBudget (1)–(3)](WingBudget.md)。在预定支撑用 PrescribedLoad 定理 1 的输入核对及 DeepFaces 定理 1 的归一化，开子窗用 [FirstClean](FirstClean.md)。两者的能量都趋于 $\Theta(R)$，见 [WindowSum (4)](WindowSum.md) 和 [WallExcursion §1](WallExcursion.md)。

由引理 1 得所需全部固定选择下的 $L_m\to0$。于是 [RankVariation (3)](RankVariation.md) 给大步的竖力消失，按 VerticalRelay 定理 1 的证明得 $P_*$ 不能趋零。在指定奇网格的第二种检验下，改用 [ChainRanges 定理 2](ChainRanges.md) 及 PairRelay §§3–4，后者在有体力的部分只需要上述固定选择的 $L_m\to0$。这里特别核对预定支撑的输入。WallExcursion 用到的门槛极限已给出，端排价格比较只用实际可行性和有界亏损。[FlowTightness](FlowTightness.md) 对真实接触的抽样使用 FirstClean (9) 的逐边界、TipBalance (1) 和 WingBudget 的翼积分，三者在 PrescribedLoad §1 均成立。六口选择和沿编号求和也不需正则性。故同样得到矛盾。式 (9) 用 [FirstClean (2)](FirstClean.md) 的小上墙力包络。

最后用 [MovingDisks (1)](MovingDisks.md)，取余量 $b m^{-.02}$、$\eta=.001$。盘外物理误差 $O(m^{-.96})$，只有锚。盘总半径 $O(m^{.021})$，按面积和单位分离得非锚点数界。证毕。

**尚缺。** (8) 给出了在第一深窗承担正量连续损失所需的两类机制。它没有证明负功一定出现。即使有负功，仍允许随网格增大的连通缺陷，或在缩小的六个邻域之外出现少量这样的分量。若负功消失，路径也可能在同排多步或跨排接续。
