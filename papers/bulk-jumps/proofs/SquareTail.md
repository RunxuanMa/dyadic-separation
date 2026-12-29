# 两侧横移都变化时的二次矩判据

[SlitWork](SlitWork.md) 的薄带有两个特殊的边界值。现在上下两端横移可以不同，也可以沿截面变化。这里证明极限排列的判据。[StackLimit](StackLimit.md) 说明怎样由实点得到这个排列，包括竖力取样的条件。下面只对一维变量 $x$ 求导，$x$ 从翼墙向孔增加。

## 1. 数据和结论

设 $x\in(0,L)$，$0<\beta$，$e^{\beta L}<5/4$。在应用中 $L\le1/2,\ \beta=\lim mg/\sqrt3\le.51/\sqrt3$。排号 $j$ 取全体整数。以下的功都已除以竖力单位和位移尺度。

* 横移 $u_j(x)$ 一致有界，各排为 BV，$\sum_{j\in\mathbb Z}|u_{j+1}(x)-u_j(x)|=T(x)$ 一致有界（几乎处处）。两个端值 $u_\pm=u_{\pm\infty}$ 都是非负非减函数，记
$$
 C(x)=\max(u_+,u_-),\qquad d(x)=|u_+-u_-|.
$$
* 横力 $q_j\ge0$ 绝对连续，$\sum q_j$ 一致收敛，$q_j(L)=0$。在 $q_j(0)>0$ 时 $u_j(0+)=0$。
* 在几乎处处的 $x$ 有竖力的有限路径测度 $\mu_x$，质量 $\lambda(x)$ 可积。路径在每两排之间走一步斜步，记其水平符号为 $\varepsilon_j=\pm1$。在同一排可有有限个横步，增高 $h>0$，整个路径的横步数几乎必然有限。斜步上
$$
                   \Delta v=-\varepsilon_j\,\Delta u_j,\qquad
                   \Delta u_j=u_{j+1}-u_j .                       \tag{1}
$$
这里的 $v$ 属于路径，$u_j$ 则对同一 $x$ 的所有路径相同。取 $T_j=\sum_{k<j}|\Delta u_k|$。沿每条路径有两个有界端值 $v_\pm$，令
$$
      e=v_+-v_--T,\qquad b=v_+-v_--d,\qquad
                     0\le e\le b\le1.
$$
在路径每个位置（包括每个横步的两端）要求
$$
                   0\le v-v_--T_j\le e.                            \tag{2}
$$
* 横向平衡与接触给出以下恒等式。记 $H_j$ 为在第 $j$ 排横步的总增高，$H=\sum H_j$。所有积分随 $x$ 可测。对任意有界非负 Borel 函数 $\phi$，存在每排的概率分布 $\nu_{j,x}$ 使
$$
 \begin{split}
   q'_j &=\int(\varepsilon_{j-1}-\varepsilon_j)\,d\mu_x,\\
   q_j\,du_j&=-\tfrac12\left(\int H_j\,d\mu_x\right)dx,\\
   \int\sum_{\text{横步在 }j}\phi(h)\,d\mu_x
        &=\beta q_j\int_{[0,\infty)} z\phi(z)\,d\nu_{j,x}(z).
 \end{split}                                                     \tag{3}
$$
横移等式为测度等式。在 $\{q_j>0\}$ 上横移局部绝对连续。$\nu_{j,x}$ 是按水平格步取样的高度差绝对值分布。沿竖力流取样要多乘一个 $z$。

**定理 1**　上述条件下
$$
                  \int_0^L\int H\,d\mu_x\,dx=0.                   \tag{4}
$$
允许 $\lambda$ 很不均匀。没有对相邻排的数目、速度或竖力换向次数作有限的统一限制。

## 2. 一次矩和二次矩

令
$$
 r_j=(C-u_j)_+,\quad Z=\sum q_j(C-u_j),\quad
 A=\sum q_j r_j^2,\quad W=\int e\,d\mu_x .
$$
$Z$ 可能为负。这正是直接应用定常尾段功证明的困难。我们证明分布不等式
$$
        Z'\ge W/4-\beta A,\qquad A'\ge-W-\beta A.                 \tag{5}
$$
用到 $C$ 的地方只需其增量非负。在有限排和上微分，$dC$ 的贡献可舍去。对二次矩在 $\{q_j>0\}$ 用链式法则，$C$ 的跳跃也只给非负项，$q_j=0$ 处的 $du_j$ 贡献消失。由 (3) 及竖向分部求和，令排号上下限分别趋于正负无穷，在右侧保留的密度下界为下列路径表达式的积分。可逐路径颠倒顺序，使起点的 $u_-\le u_+$。颠倒时将 $v$ 改为 $-v$，顺序和斜步符号同时反转，(1)–(3) 及两个矩的表达式不变。于是
$$
 \begin{split}
   Z'&\ge\int\left[-d-\int_{\rm 斜}\varepsilon\,du+H/2\right]d\mu_x
       =\int(b-H/2)\,d\mu_x,\\
   A'&\ge\int\left[-d^2-\int_{\rm 斜}2r\varepsilon\,du
                            +\sum_{\rm 横}r_jh\right]d\mu_x .      \tag{6}
 \end{split}
$$
斜步上对 $u$ 线性插值，$r=(C-u)_+$。第一行的 $-d$ 来自起点符号乘 $d$ 的下界（终点因子为零）。第二行同理。有限和的端项可以直接用负的绝对值，无须符号在无穷端收敛。所有内部斜步和由 $T$ 及统一的有界性控制，横步和由 (1) 和 $H=v_+-v_-+\int_{\rm 斜}\varepsilon\,du$ 控制。因此极限用支配收敛即可。二次矩的 $\sum r_jh$ 是横步**正**贡献，后文需要其系数。

## 3. 从第一次接触所选高度区间开始

若有横步，记第一步所在排的 $r_j$ 为 $r_0^*$。由 (2)，这一步之前 $v$ 至少上升了该段的横移总变差 $T_{\rm pre}$。等价地，(1) 使 $v-v_--T_j$ 在斜步上不增，第一步之前它恒为零。又 $T_{\rm pre}\ge d-r_0^*$，所以
$$
 H\le v_+-v_-+T-2T_{\rm pre}\le2b-e+2r_0^* .                    \tag{7}
$$
更一般地，只数 $r_j\le a$ 的横步，从第一条这样的步开始，(2) 给出此前 $v$ 的**净**增长至少是 $T_{\rm pre}$，故
$$
                     \sum_{r_j\le a}h\le2b-e+2a .                 \tag{8}
$$
如果没有所计横步，(8) 也成立。

由 (7)，$b-H/2\ge e/4-(r_0^*-e/4)_+$。无横步时直接保留 $e/4$。横步满足 $h\le e$，所以最后一项可用所有横步的 $(r_j-h/4)_+$ 之和控制。利用 (3) 和 $z(r-z/4)_+\le r^2$，代价不超过 $\beta A$。这证明 (5) 第一式。

## 4. 校正一次矩中可能为负的部分

在斜步上记 $d\gamma=|du|+\varepsilon\,du\ge0$。由于从 $r=d$ 到 $r=0$，
$$
      -d^2-\int_{\rm 斜}2r\varepsilon\,du
            =-\int_{\rm 斜} 2r(1+\varepsilon)\,du
            \ \ge\ -2\int_{\rm 斜}r\,d\gamma .
$$
沿路径写 $\rho=v-v_--T_j$，斜步上线性插值。它在斜步上下降 $d\gamma$，在横步上上升 $h$，始终在 $[0,e]$。对 $r\rho$ 分部求和，端点项都为零。$r$ 的正变差至多为 $u$ 的负变差 $(T-d)/2$，故
$$
             \int r\,d\gamma
                   =\sum_{\rm 横}r_jh+\int\rho\,dr
                   \le\sum_{\rm 横}r_jh+\tfrac12 e(b-e).
$$
合入 (6) 第二行，只需支付 $\sum r_j h$ 一次和 $e(b-e)$。对每次横步用
$$
            r_jh\le r_j^2/h+\tfrac14 e^2 h\,\mathbf1_{\{r_j\le e^2\}}.
$$
确实在 $r_j\ge h^2$ 时第一项已够，另一情形用平方配方。第一项在 (3) 下付 $\beta A$，在 $h=0$ 处取零，对无界测试用单调截断。第二项由 (8) 控制。最后
$$
          e(b-e)+\frac{e^2}4(2b-e+2e^2)\le e
             \qquad (0\le e\le b\le1).
$$
这证明 (5) 第二式。

## 5. 收尾

两个矩在 $L$ 处均为零，$Z(0+)\ge0$。由 (5)
$$
     A(x)\le\int_x^L e^{\beta(t-x)} W(t)\,dt,\qquad
     \frac14\int_0^L W\le\beta\int_0^L A
                           \le(e^{\beta L}-1)\int_0^L W .
$$
端值由一致收敛和单排的迹得到。积分也可先在开区间中用光滑截断，$A,Z$ 都有单侧极限。假设给出 $W=0$ 几乎处处，由 (2) 每个横步的增高至多为 $e$，故 (4) 成立。$\square$

**系数核对。** 这里 $u$ 是物理横移除以 $\sqrt3 g$，$v$ 是物理竖移除以 $g$，$q$ 是水平分力乘 $\sqrt3$。若使用未乘 $\sqrt3$ 的横力，(3) 第一行和最后一行不能同时照抄。上述指数门槛只用在最后一步。
