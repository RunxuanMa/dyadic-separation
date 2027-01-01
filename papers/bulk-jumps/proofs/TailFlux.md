
# 两种上行力的累计传递，交叉点无正费用

在固定高压序列的内区，本篇合计任意多条线。结论把实际受力交叉区的原子消去，也把非原子费用限制在有确切斜号偏向的正功位置。在一个有向传播宽度较短或单向偏斜的区域内，给出不依赖网格数和交叉点数的判零标准。

## 1. 传递定理

取 [AxisFlux](AxisFlux.md) 的开内区，任意两个相邻晶向记为 $A,B$，使 $H=A-B$ 指向右方。两种轴的正向向上。只计这两种轴的正质量线。用 [OrderedMarks](OrderedMarks.md) 中的一条共同子列，从每条线的右侧累计名次，记 [TailMotion](TailMotion.md) 的 $X^*,Y^*,K,D,J,\rho,m_+,p$。沿每条线 $L$ 取正向 $f_L$ 和长度 $dx_L$，$\partial_L$ 为这个方向上的分布导数。定义
$$
 \begin{split}
    P_+&=\mathbf1_{\{X^*=K,\ D>0\}}\,[p-\rho(J+m_+D)]_+,\\
    P_-&=\mathbf1_{\{Y^*=-K,\ D<0\}}\,[p-\rho(J+m_+D)]_+,\\
    T&=X^*+Y^* .
 \end{split}
$$
可在 $P_\pm$ 中再对方括号的正部与 $[8\beta JT-p]_+$ 取小，本篇采用取小后的版本。$\beta=\lim mg/\sqrt3$。

**定理 1。** 下面各和在局部按总变差绝对收敛，且
$$
 \boxed{\begin{split}
     \operatorname{div}\sum_L f_L X^*\,dx_L
          &=\sum_L\partial_L X^*\ \le\ \sum_L P_+\,dx_L,\\
     \operatorname{div}\sum_L (-f_L) Y^*\,dx_L
          &=\sum_L(-\partial_L Y^*)\ \le\ \sum_L P_-\,dx_L,\\
                   P_++P_-&\le\min(p,4\beta JT).
 \end{split}}                                                     \tag{1}
$$
左侧不删任何原子。在 $P_++P_->0$ 处，$p,\rho>0$，且
$$
     P_++P_-<\min(p,4\beta JT),\qquad
                     -m_+D>\sqrt{p/(2q)} .                        \tag{2}
$$
从另一侧累计，使用对称式，(2) 改用 $m_-$，$P_\pm$ 两种位移差的条件也相应交换。以上不将两种侧别混合使用。

## 2. 为什么可合计无穷条线

先逐线限原子。沿某线用 [StarBudget (1)](StarBudget.md) 的 $S_f^f,S_f^{-f}$。对每一内点 $P$ 有
$$
        \big([X^*]_P\big)_+\le S_f^f,\qquad
               \big(-[Y^*]_P\big)_+\le S_f^{-f},                 \tag{3}
$$
其中跳差为右极限减左极限。若这两量为零，(3) 当然仍成立。这里的 $S$ 使用完整三轴。

为证首式，取 [TailMotion (4)–(5)](TailMotion.md) 的有限表。在 $P$ 的右迹按该文 (6) 选截断 $a$，也可为末排。用线性插值测试 $k$，从右侧取卷积，写 $T_k$ 为该测试在相邻表排上的绝对变差。所有值均在 $P$ 取右迹。由于 $k$ 在前段恒为 $C$，在余段是 $U_j$，且 $C$ 就是下口值，
$$
       T_k+|k_{\rm 上}-U^+|
                     \le\sum_{\text{相邻表排}}|U_{j'}-U_j| .
$$
若非全取，这是前段三角不等式。若全取，变差为零。按 StarBudget (8) 的插值平衡，记 $\lambda=\Lambda(\{P\}),\ M_\pm^0=M_\pm(\{P\})$，有
$$
             [A_k]_P\ge M_-^0 U^- -M_+^0 k_{\rm 上}-\lambda T_k .
$$
确实沿弦线性插值的变化合计至多 $T_k$，空间项负部没有原子。用 $|M_+^0|\le\lambda$ 和上述变差界，按 StarBudget (5) 得
$$
            [X_N]_P\le [F-A_k]_P\le S_f^f .
$$
第一步因左迹取最大值。第二步用 $[F]_P=s Z_f$，其中 $Z_f$ 为 [StarShift (1)](StarShift.md) 的两臂有号一阶矩之和。反向同理。对 $X_N\to X^*$ 不能把几乎处处收敛直接用于端值。由 TailMotion §§3–6 的有限表估计，正的非原子部分至多 $p\,dx_L+\xi_N'$，$\|\xi_N'\|\to0$，而原子部分的正部上界 $S_f^f$ 与 $N$ 无关。按 StarShift (3)–(4) 这些原子上界可和，所以取分布极限，再取单点得 (3)。

由 $S_f^{\pm f}\ge0$ 且 $\sum_f(S_f^f+S_f^{-f})=4\mathcal M(\{P\})$，对三个方向所有线合计，正原子总费用局部有限。每条线的非原子正费用由 $p$ 控制，合计有界。又 $0\le X^*,Y^*\le2s Bc$，$c\,dx_L$ 由应力迹控制。对非负光滑紧支函数 $\chi$，以 $|\nu|=2\nu^+-\nu$ 分别用在两导数，积分的末项由 $\int |\nabla\chi|T$ 控制。这给出全部局部变差绝对可和。

现在只计所选 $A,B$ 两种轴。由 [RankTails (3)](RankTails.md) 和 OrderedMarks §4，在任一点这两条线的正向 $X^*$ 跳差之和非正，反向 $Y^*$ 同样成立。缺线时该线两臂都取零。可数合计便无正原子。由此交叉点没有净的正费用，包括有左右水平力同时进入和离开的交叉点。

## 3. 连续部分

在 [TailMotion (1)](TailMotion.md) 的全取条件上，若 $X^*=K$，其普通导数与 $K'$ 几乎处处相同。$Y^*=-K$ 时反向导数也是如此。由 [SideChords (3)](SideChords.md)，
$$
             K'\le-p+2\sum_j q_j a_j|U_j-C| .
$$
每一重载排占有连续的一段名次，故
$$
                     q_j|U_j-C|\le\beta T .
$$
严格地，把该排加到 OrderedMarks §3 的表内。它之前、之后的两个顶点对应的 $L$ 差为 $s(q_j/G)(U_j-C)$，位于最大值与最小值之差内。由 [RowMoment (4)](RowMoment.md)，$\sum a_j\le4J$。故可与 $[8\beta JT-p]_+$ 取小。两种来源互斥，而 $J+m_+D\ge J-|D|$，正功处后者严格为正。将两种上界取平均即得 (1)–(2)。$\square$

## 4. 从上下端读数

以下为内区应用，边界条件必须独立验证。以 $y$ 表示垂直于 $H$ 的向上坐标，$\nabla y\cdot f_L=\alpha=\sqrt3/2$。可用有界开条带 $a<y<b$，并要求各内闭子带上本篇的通量及源的支撑都包含于工作区的紧子集。或者直接假设 (1) 可对只依赖 $y$ 的紧支测试使用，没有漏计正的侧边输入。记
$$
       X(y)=\sum_{L\ni(\cdot,y)} X^*_L,\qquad
       Y(y)=\sum_{L\ni(\cdot,y)} Y^*_L,\qquad
       \kappa(y)=(4\beta/\alpha)\sup_{L\ni(\cdot,y)} J_L .
$$
求和与上确界各取本带内的交点，无交点取零。假设 $X,Y$ 在全带有界，有端值，$\kappa$ 可积。由 (1)，有非负函数 $A_+,A_-$ 使
$$
   X'\le A_+,\qquad -Y'\le A_-,
       \qquad A_++A_-\le\kappa(X+Y),                               \tag{4}
$$
取 $A_\pm=\alpha^{-1}\sum P_\pm$，其和正时末式严格。此式按分布使用。于是
$$
 X(y)+Y(y)\le X(a+)+Y(b-)+
                       \int_a^y A_+(z)\,dz+\int_y^b A_-(z)\,dz .
$$
特别当 $X(a+)=Y(b-)=0$ 且
$$
                         \int_a^b\kappa(y)\,dy\le2\log 2           \tag{5}
$$
时，必有 $X=Y=0$。由 OrderedMarks 判零，所选两种力线的全部真实功均为零。

事实上若总来源非零，置
$$
             U(y)=\int_a^y A_+,\qquad V(y)=\int_y^b A_- .
$$
必有 $U+V>0$ 在闭区间上处处成立。否则由 $|(U+V)'|\le\kappa(U+V)$ 得恒零。故 $r=U/(U+V)$ 绝对连续，从零增到一，且
$$
     r'=\frac{(1-r)A_++r A_-}{U+V}\le \max(r,1-r)\kappa ,
$$
在总来源正处严格。积分 $r'/\max(r,1-r)$ 得 $2\log 2<\int\kappa$，矛盾。

还可限定来源顺序。令 $\kappa_\pm$ 为 $\kappa$ 只在 $P_\pm>0$ 的交点取上确界的版本。由 $U'\le\kappa_+(U+V)$，$-V'\le\kappa_-(U+V)$，只要总来源非零，就必须有
$$
 \boxed{\quad
  1<\int_a^b\kappa_+(y)\exp\left(\int_y^b\kappa_+\right)
                 \left[\exp\left(\int_y^b\kappa_-\right)-1\right]dy .
 \quad}                                                           \tag{6}
$$
反向交换正负也成立。事实上 $U(b)>0$，且 $V(y)\le U(b)(\exp(\int_y^b\kappa_-)-1)$，因为 $U\le U(b)$。将这个上界代入 $U'$ 的微分不等式，从 $U(a)=0$ 用积分因子，并在 $U'>0$ 的集合使用严格性，除以 $U(b)$ 即得 (6)。特别必须有先正后负的来源。若两种来源只有一种可能为正，或仅在低处有负向来源、高处有正向来源，同样判零，不需 (5)。

**边界。** 以上没有从正方形的四壁自动推出任意这类条带的入流为零。特别不能把整排的弯曲功、触孔边缘或未覆盖条带的输入丢掉。也没有对所有固定 $G$ 推得 (5)。结论约束同一平衡的两个方向，不能把从不同物理间距得到的量放进一张截面。
