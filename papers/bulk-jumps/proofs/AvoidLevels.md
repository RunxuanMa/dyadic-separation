# 每个充分大点数避开任意固定有限批能量

[LogTangent](LogTangent.md) 对有限个能量可能没有一致常数。这里用**第一深窗本身**的可变阈值选择网格。无需 $\Theta$ 在每个小区间严格递增，也不使用第七宽度的力比。

## 1. 可选区间

取 $T=1/(2\sqrt3)$。对 $0<\sqrt{b/\pi}<.0013$ 用 [ExplicitHole](ExplicitHole.md)、[SlitTables](SlitTables.md) 的 $R(b)$ 和第一层阈值 $\Theta(R(b))$。复核 [ThresholdMotion (1)](ThresholdMotion.md) 所用的范围如下。

* 当 $R\downarrow0$，由 SlitTables (3)、[TableRecursion (1)](TableRecursion.md) 有极限不超过 $33173/25600=1.2958203125$。
* $T-27/94<.001442<.001455$。$R(b)$ 的像包含 $(0,.001455]$。对 $R=.001455$，$1/[2(T-R)]>47/27$。用 TableRecursion §1 的单排宽五输入，$d=.47,\ h=.5451$，$L=7,\ Z=47$。所得首列恒一表宽 $94$、高 $54$，能量至少
$$
   \min(1+h^2,(1-h)^2(5+6d^2),(1-h)^2(6+(1-d)^2))>1.297 .
$$
构造只用输入首列恒一及逐排锥序，宽五只在这里用一次，不要求自嵌迭代条件。由 [SlitCapacity (1)](SlitCapacity.md) 得下界。

所以连续函数 $\Theta(R(b))$ 的值域内部包括
$J_0=[1.29584,1.29597]$。给定任意有限实数集 $T_0$，取 $J_0$ 内一个与其有正距离的开小段，再取一条非退化正孔面积紧带 $I$，使 $\Theta(R(I))$ 完全落入该小段。比如在小段中两个不同值各取一个原像，以它们为端点，用单调性即可。可留出固定缓冲紧区间 $J'\subset(1.29130,1.29600)\setminus T_0$。选择只依赖 $T_0$，在选任意固定数目网格之前完成。

## 2. 不受格数和图数影响的上界

**定理**　任定正整数 $K,r$、常数 $C_1>0$ 和 $0<\xi<\kappa<1/9$。可先取一条如上正孔紧带，再固定 $0<G_-\le G_+$，使每个充分大的整数 $n$ 有 $9r$ 个 [NineGrids](NineGrids.md) 同范数网格，$G_-\le mg\le G_+$，各有第一层开能量窗 $(s,t)\subset J'$，物理闭窗两两分离且严格在可行区间内部。起点为非跳点，内部相对得分下降超过一，$h=t-s\in[3W,4W]$，$W=5\cdot10^5m^{-\xi}$。

在各窗首 $z$ 单位损失内，$0<z\le1$，在正则点中，若有一个真实闭值最优构型、一份实际非负得分平衡和一个至多 $K$ 群的表示满足 LogTangent (4)，就把该点列入 $A_m$。取 $T_0=T_K$，并用该文的 $C=C(K,J')$。则
$$
 \boxed{\quad
      \sum_{9r}\int_{A_m} Z\,dE\le
             2CC_1\sum_{9r}\frac{m}{\ell(t)}h
                         =O_{I,G_\pm,r,K,C_1,\xi}(n^{-\xi/2}).
       \quad}                                                    \tag{1}
$$
这包括任一最优者所有格位仅有 $K$ 种真实平移的情形，只需 $C_1$ 取到下述的总误差常数。允许在各处取最近格同距时的任何选择。若使用 LogTangent §4，则需事先给出有限表，取例外集的并。定理仍成立。

**证明。** 用 NineGrids §1 的整数构造，见 [NineBudget §1](NineBudget.md)。只用选整数部分。为明确正孔带范围，所用的能量输入不需要先对任意固定 $I$ 套用未标范围的渐近命题。

在本带上按 [ThresholdMotion §2](ThresholdMotion.md) 取
$D_n(E)=(\mathcal B_n(m)-F_n(t_m(E)))/n$ 和 $D_n(E)\le m^{b_*}/2$ 的最后能量 $e$，取 $0<b_*<\min(.001,(1-9\kappa)/2)$。该文 §2 的参照换算和 [ExplicitHole §4](ExplicitHole.md) 的 SlitTables 结论只需 $mg$ 在固定正紧带，故 $e=\Theta(R(b))+o(1)$ 一致，$D_n(e)\le m^{b_*}/2$。**不使用** ThresholdMotion 中要求 $mg\le .51$ 的修补结论。改用 [ConeRepair 定理 1](ConeRepair.md)，其 [MovingSquares §1](MovingSquares.md) 明确包括此显式带和任意 $g\asymp1/m$。取源和目标点数相同，$\epsilon=m^{-\xi}$，该文的 $r_{\rm repair}=\epsilon^2$，选择 $\xi<\gamma<1/6$。实际孔与 $b_{mn}$ 差 $O(m^{-3})$，源亏损至多 $O(1)+m^{b_*}/2=o(\sqrt m\,\epsilon^{9/2})$，故在 $e-W$ 有 $D_n^+\le C$。在 $e+W$ 已有 $D_n>m^{b_*}/2$。任取 $[e-3W,e-2W]$ 的非跳起点即可，也可如 [AllClean (1)](AllClean.md) 再用平均选择。整个窗终于在 $J'$ 内，非退化孔带给物理终点余量。

$A_m$ 在固定 $n$ 是可测的，因为格标号只有有限种，最优者、平衡及表示的存在性是半代数条件。逐点用 LogTangent (5)，积分得 (1)，不计换支次数。

为核对总误差输入，首单位处 $\mathcal B_n(m)-S=O(n)$，改用 $\ell$ 作参照时差为 $O(n/m)$。有界亏损下用 [ReverseHeights §1](ReverseHeights.md)：其带权误差积分只用 ExplicitHole 的带权表面界、孔外法向导数的固定正下界及凸性，外框的共相位方块链正是 ThresholdMotion §2 所列、半径 $.10$ 圆外的方块链。靠孔取半径 $c's$ 的块顺外法线走物理距离 $s$，扩张四十倍仍离孔 $\ge s/2$，因 $c'$ 可取固定且任意小。每级 $s$ 的误差总量按 $(1/s)O(s^2)$ 计，按同一质量的距孔余量求二进和，仍由该带权积分控制。孔边有界厚度内由凸孔周长和分离只有 $O(m)$ 点，孔内排除只需超额的一阶下界。因此在本带上有一个公共相位使 $\sum_i |X_i-Q_i|\le C_1 m$。这里的仅 $K$ 种平移指这个相位；若指定另一相位则仍须满足 (4) 的总和条件。$\square$

## 3. 九窗的剩余项

令 $C^{\rm other}_m=\int Z\,dE$ 只计首 $z$ 单位内部正则层中 $A_m$ 的补集。对每组九窗 $Q$，
$$
 9z-\sum_{m\in Q} C_m^{\rm other}
                  -2CC_1\sum_{m\in Q}\frac{m}{\ell(t)}h
 \ \le\ \sum_{m\in Q}H_{z,m}\
 \le\ 9z-\sum_{m\in Q} C_m^{\rm other}.                           \tag{2}
$$
端点如 NineBudget (1) 处理。若一组全连续，则除去长度至多 (1) 右端及有限个值的共同相对层后，该组的**每一份**真实平衡都要对每份总成本合格的 $K$ 群表示满足
$\mathcal D_U>g^2B/(4C)$。若用 [PowerLayers (1)](PowerLayers.md) 的低压删除，只需再舍去 $\sum c_t m^{1+\nu}h$，$0<\nu<\xi$。

特别地，三窗或九窗之间不能靠组合任意多批固定种数的共同平移来持续高压。这也不是对全部真实构型的排除。若 $K$ 趋于无穷，$J'$、孔带、选网常数和相对误差阈值均可能退化。即便按对角线让 $K$ 极慢增加，也还要控制 (2) 中的其余损失。
