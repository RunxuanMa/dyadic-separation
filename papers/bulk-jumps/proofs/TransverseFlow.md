# 接触图上消去得分体力的最小横向费用

[InversePressure](InversePressure.md) 中的 $T$ 有一个不含速度的精确表示。这里的向量流只用于线性检验。它可有正负符号，不是用来代替实际非负平衡的自应力。

## 1. 静态问题

用 InversePressure (1) 的任一正则最优者和任一非负实际平衡。设非共线。将每对点 $e=ij$ 任意定向，$d_e=(X_j-X_i)/|X_j-X_i|$，$\Delta w_e=w_j-w_i$，$J$ 为平面逆时针直角旋转。令 $\mathcal E$ 为全部接触，非接触置 $l_e=0$。置
$$
             a_e=\frac1B\left(l_e+\frac1{n^2|X_j-X_i|}\right).
$$
选取有符号实数 $c_e$（只对接触）、$r_e$（全部点对）及 $b_{i,\nu}^*$（只对活跃墙），使
$$
 \begin{split}
     \sum_{e\in\mathcal E}c_e d_e\cdot\Delta w_e+
                    \sum_{e}r_e Jd_e\cdot\Delta w_e
          &=\sum_{i,\nu} b^*_{i,\nu}\nu\cdot w_i
                      &&\text{对任意 } w\in(\mathbb R^2)^n,\\
             \sum_{\nu=\mathrm{右、上},\, i} b_{i,\nu}^*&= B .
 \end{split}                                                       \tag{1}
$$
$\nu$ 始终是外法向。只惩罚横向分量，定义
$$
                      \mathcal Q=\min\sum_e r_e^2/a_e .           \tag{2}
$$
也可只用接触，权重换为 $l_e/B$，记作 $\mathcal Q_c$，零分母要求分子为零，此项取零。无解的费用为 $+\infty$。由实际平衡，从 (1) 中扣去原轴向荷载和原墙反力，就是用横向分量和任意轴向修正消去得分体力，保持墙反力总量。

**定理 1**　对每个正则最优者，
$$
 \boxed{\qquad
 \mathcal Q=\frac{2m^2}{n^2g^2 T},\qquad
           \mathcal Q_c=\frac{2m^2}{n^2g^2 T_c}.
 \qquad}                                                         \tag{3}
$$
分母为零时右边取 $+\infty$。特别地，第一个最小值对同一正则点的全部真实最优者和实际非负平衡相同，第二个最小值可依赖最优者。若只需给 $\mathcal Q$ 上界，可在 (1) 的第二式改用任意非零总量 $b$，同时把所得费用乘 $(B/b)^2$。

**证明。** 记 $V$ 为所有保持接触长度不变、左下墙法向速度为零及右上墙法向速度同为 $h(w)$ 的速度空间。由 [TwoPeriods §1](TwoPeriods.md)，$h$ 在此空间单射，而 $\dot X=dX/dz$ 给出
$$
                h(\dot X)=-g^2/(2U)=-m/(nB)\ne0 .
$$
故 $V=\mathbb R\dot X$。选定 $r_e$ 后，可解出 (1) 中余下各系数的充要条件是
$$
                      \sum r_e Jd_e\cdot\Delta\dot X_e=-m/n .   \tag{4}
$$
具体地，先放总量为 $B$ 的一组任意符号墙力。总量为零的所有墙力行与所有轴向接触行的共同核正是 $V$，其行空间为 $V^\perp$。因此在 $V$ 上相等即充分，无须要求各墙上的点数相等。

(4) 是一个标量等式。最小值为
$$
             (m/n)^2\bigg/\sum_e a_e(Jd_e\cdot\Delta\dot X_e)^2 .
$$
这由加权 Cauchy 及取 $r_e$ 与 $a_e Jd_e\cdot\Delta\dot X_e$ 成比例即得。分母为零时 (4) 不可能。对接触，速度差垂直于接触向量。对所有点对，
$$
 D^2S(X)[w,w]=\sum_e(Jd_e\cdot\Delta w_e)^2/|X_i-X_j| .
$$
故上述分母为 $g^2T/2$，删去 Hessian 权重即为 $g^2T_c/2$，证毕。

## 2. 实际连续损失的检验

设 $g\asymp 1/m,\ n\asymp m^2,\ E\in(1,2)$，$I$ 宽 $h$。由 (3) 及 InversePressure (6)，对任何 $L>0$，
$$
  \boxed{\qquad
      \int_{I\cap\{\mathcal Q\le L\}} D'_E\,dE
          \ \le\ C\sqrt{ L h\,(1+|\mathcal K|+|\mathcal J|)} .
      \qquad}                                                     \tag{5}
$$
积分只走正则部分。单个正则点只要**存在一个**最优者、一组实际非负荷载和一份费用不超过 $L$ 的 (1) 即可。只用接触也可。除 (5) 外，还可取 $a=2m^2/(n^2g^2 L)$ 用 InversePressure (6) 中含 $R(r)$ 的界。

例如在 [WindowSum](WindowSum.md) 的第一层开窗，若没有真跳，则对任一 $0<\epsilon<1-2\beta$，全部损失中除 $O(m^{-\epsilon/2})$ 比例以外，必须有
$$
                  \mathcal Q>
            \frac{m^{1-2\beta-\epsilon}}{h\,(1+|\mathcal K|)} .  \tag{6}
$$
在 [ThresholdMotion](ThresholdMotion.md) 的较短窗内，若没有真跳，对任一 $0<\epsilon<1/10$，**首个固定单位损失**中除 $O(m^{-\epsilon/2})$ 个单位以外，必须有
$$
                 \mathcal Q>\frac{m^{1/10-\epsilon}}
                                         {1+|\mathcal K_1|} .     \tag{7}
$$
$\mathcal K_1$ 只计该单位开区间内的连续下折。在这里先取 $u+$ 的右迹作为首个单位起点，末点取达到该单位的首个参数。无跳假设让这种截取不受中途跳幅影响。若窗口本身有跳，(5) 仍可使用。

## 3. 最短横链的费用及余量

取 [IntegerPaths](IntegerPaths.md) 的 $m$ 步最短贯穿横链，$m$ 为整数，$\sigma=m-\ell\in(0,1/10)$。令
$$
          C_P=\sum_{e\in P}\frac{(d_{e,y})^2}{l_e}
$$
仍按零分母约定计算。只要某个 $C_P$ 有限，就有
$$
                    \mathcal Q_c\le
                       B^3\bigg/\sum_P C_P^{-1}.                  \tag{8}
$$
事实上沿每条选定的链沿全程传递一个水平常向量，取向自左向右，两个端点的墙力相同。路径不交，若传量为 $b_P$，总费用即 $B\sum_P C_P b_P^2$。取 $\sum_P b_P=B$ 求最小即得。因 $\ell$ 非整数，每条链至少有一条非水平边，无有限的零代价链。

当 $R=\sum_P r_P>0$ 时，$C_P\le 2\sigma/r_P$ 对正 $r_P$ 成立，故可用 $\mathcal Q_c\le 2\sigma B^3/R$。即使 $R\asymp B$，仍只有 $O(g^2 B^2)$。若 $B\asymp m/h$，这给的是 $h^{-2}$ 量级上界，超过 (7) 所需的临界量级。**单纯选水平常向量尚无矛盾。** (1) 允许在任何顶点用斜向接触改变横链的传力方向，也允许调整轴向力的符号。要排除连续机制，仍需控制这些选择的实际费用或反压力回升。

## 4. 独立小例核对

[精确根式验算](../certificates/inverse_pressure.py) 取四个角和 $X_5=(\ell/2,\sqrt{1-\ell^2/4})$，$\sqrt 2<\ell<2$。第五个点只触及下两角，竖向得分梯度为负，故两接触力严格正。角点的两项墙系数也严格正，墙与接触等式满秩，故为严格局部极大。具体地每个非零一阶可行方向至少一个约束严格松开，用正荷载测试得分导数严格负，反证序列取归一化极限即得局部结论。在三个代数样例，程序从
$$
        S=(4+2\sqrt2)\ell+2+
                     2\sqrt{\ell^2/4+(\ell-\sqrt{1-\ell^2/4})^2}
$$
直接求导，再独立用点对方向和实际受力组装横向流，核对墙和与 (3)。不用 Hessian 时，(8) 也达到等号。此验算只核对分支上的等式，不用五点全局最优性。
