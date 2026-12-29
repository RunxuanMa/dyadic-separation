# 局部间隙的对数变化与真跳幅的直接比较

使用 [WeightedKorn](WeightedKorn.md) 的记号。此处无须给定任何接触图、方程大小或分支数量上界。重点是量词。在每个正则点，可按**最省费用的一个全局最优选择**估计连续损失。此选择在不同参数处不必属于同一支。

## 1. 开窗的不等式

$g\asymp1/m$，固定小正孔面积紧带，$I=(u,v)\subset(1,2)$ 在可行区间内部，$t=t_m(E)$。令 $D=(\mathcal B_n(m)-F_n(t))/n$。取充分大的固定 $A$ 并记
$$
        W=A+D,\qquad
        \mathcal H(I)=\sum_{E\in I}
                      [F_n(t_m(E))-F_n(t_m(E)+)] .
$$
$W\ge1,\ c W\le d\le C W$，且 $d\le W$，由带权上界和 [UniformWindows (3)](UniformWindows.md) 得到。对 $1\le M\le\sqrt m$ 记 $W_M=\min(W,M)$。用 $W_M^+(u)$ 与 $W_M(v)$ 作两端值，$\mathcal H$ 不含端点。

正则点取一条解析最优分支，定义
$$
    P_X(E)=
          \max_{\{i,j\}\in\mathcal P:\,s_{ij}>0}
                \frac{|s_{ij}'|}{s_{ij}},\qquad
         s_{ij}=|X_i-X_j|^2-1,\qquad |X_i-X_j|\le100
                  \quad(\{i,j\}\in\mathcal P).
$$
空最大值取零，所有长度用物理坐标。后文也可将分母换成 $s_{ij}+m^{-2}$，此时最大值仍只需计非接触。接触在该段内保持。令 $P(E)$ 为各选择中最小的 $P_X(E)$。固定 $n$，非共线最优者的接触与墙等式有满列秩，见 [TwoPeriods §1](TwoPeriods.md)。所以固定参数下各图的最优者都是等式的局部孤立点，半代数性给出有限个，解析段内的速度也唯一。按论文 II 细分后，可忽略有限个例外点。可以用存在一个最优者通过某个检验来定义可测集。

**定理 1**　令 $I_M$ 为 $I$ 内 $W<M$ 的正则部分。对任意可测 $G\subset I_M$，有
$$
 \boxed{\quad
  W_M(v) \le
   \left(W_M^+(u)+\mathcal H(I)/n+\int_{I_M\setminus G}D'\right)
           \exp\left(C|I|/m+C\int_G P(E)\,dE\right) .
          \quad}                                                            \tag{1}
$$
这给出真跳幅的下界。例如 $W^+(u)\le C_0,\ W(v)\ge M\to\infty$ 时，若 $\int_{I_M}P=o(\log M)$，则 $\mathcal H(I)/n\ge M^{1-o(1)}$。若积分为 $o(1)$，则下界为 $(1-o(1))M$。相反，若开窗无真跳，则
$$
        \int_{I_M}P(E)\,dE\ge c\log M-O(1),\qquad
        \int_{\{E\in I_M:P(E)\le H\}}D'\,dE\le
                                  C M(H+m^{-1})\,|I|.                       \tag{2}
$$
第二式不要求无跳。

**证明。** 由 WeightedKorn (10)，在 $I_M$ 上
$$
                         D'/W\le C(P+1/m).
$$
若使用加 $m^{-2}$ 的分母，只多用 $\sum_{\mathcal P}r_{ij}\le C m^3$，故同样成立。$W_M$ 非减，各连续变化段绝对连续，可在端点用反常积分。把 $G$ 上 $D'/W$ 的不定积分取负指数，乘上 $W_M$，在 $G$ 上正则导数为零，在其余部分的连续增量至多为 $\int_{I_M\setminus G} D'$。各跳幅至多为未截断的原跳幅，因乘子连续且至多一。两端相减后即得 (1)。这一步的未截断恒等式是
$$
       W(v)-W^+(u)=\int_I D'(E)\,dE+\mathcal H(I)/n ,
$$
所以不会把下端本身或上端右侧的跳幅算入窗内。(2) 随即成立。$\square$

## 2. 不必让每个间隙都慢

若一个孤立的间隙违反检验，不能据此断定它可以支付所需下降。取 $H\ge0$，可依赖 $E$。每条正则最优分支定义
$$
             Z_X(H)=\frac1m\sum_{\mathcal P}r_{ij}
                                   (|s_{ij}'|-H s_{ij})_+ ,
             \qquad Z(H)=\min_X Z_X(H).
$$
在 (1) 中可将 $\int_G P$ 替换为
$$
                          \int_G (H+Z(H)/W).
$$
也可将指数只用 $\int_G H$，在圆括号内增加 $C\int_G Z(H)$。实际上由 WeightedKorn 定理 2，
$$
          0\le D'\le C/m+C H W + C Z(H) .                                  \tag{3}
$$
用全部局部点对代替其中的选择子集只会增加正部余量。第二种写法对 $G$ 上的 $C H+C/m$ 取负指数积分因子即可。$Z$ 和 $P$ 可以分别取不同最优者。

例如在 [PowerWindow (1)](PowerWindow.md) 的子窗中，固定 $0<\eta<1/10$，$H=m^{1/10-\eta}$。若无跳，从左端右迹先涨 $B$ 个归一化单位，$B>0$ 固定，记这段的正则部分为 $U$。则
$$
               \int_U Z(H)\,dE\ge c B-O_B(m^{-\eta}).
$$
而且除 $O_B(m^{-\eta})$ 的损失质量外，在每个正则点对每个最优者同时有 $Z_X(H)\ge c D'$。只需删去 $D'\le C_B H$ 的部分，$C_B$ 固定充分大。在 [ShiftWindow (1)](ShiftWindow.md) 的点数平均中，$H$ 可用 $m^{1/6-\eta}$，$0<\eta<1/6$，选 $\max(1/10,1/6-\eta)<\gamma<1/6$，删去部分的平均损失为 $O_B(m^{1/6-\eta-\gamma})$。与 [WallThreshold](WallThreshold.md) 取共同的 $\gamma=1/6-\eta/100$，除 $O_B(m^{2-\eta/100})$ 个点数，在无跳子窗首 $B$ 个单位中的 $B-O_B(m^{-\eta/100})$ 个单位必须**同时**有 $B_y>m^{1/6-\eta}$ 及上述超额间隙变化。

## 3. 在原收缩窗上

在 [WindowSum 定理 1](WindowSum.md) 开窗中，取 $M=m^{1/2-\beta}$，$0<\beta<1/2$。由端点界、参照分数差及 $A$ 的选择，定理 1 的两端假设成立。无跳要求 $\int_{I_M}P\gtrsim_\beta\log m$。因此即使对每个 $n$ 选择完全不同的解析段，若能够在一个整网格的正比例点数上把该积分压到 $o(\log m)$，就已得到相应点数的真跳。对于全部充分大的正 Pell 网格，这会推出 $\liminf_{X\to\infty}A(X)/X>0$，因相邻网格的比有界。

这个判据不强迫检查无界的间隙对数导数。带 $m^{-2}$ 截断的结论相同，或者可只估计 (3) 的超额总量。一个与接触刚刚脱开的间隙的未截断对数积分可能无穷大，而它对实际得分的贡献很小。
