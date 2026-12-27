# 参数 23 的四原子跳点传给少一点的匹配类

## 1. 结论与适用范围

取 $s=\sqrt3$，
$$
 \begin{gathered}
 M+sk=(-2+3s)(2+s)^j,\qquad n=(M+1)(k+1)/2,\qquad
 \ell=Mk/\sqrt{M^2+k^2},\\
 N=2Mk,\quad v=\ell/M,\quad B=v(2v-1),\quad
 z=(16+s)/23,\quad L=1-z,\quad K=(1-4L)^{-1},\quad \theta=23/(4s).
 \end{gathered}
$$
$t_4=u/\ell$ 是 [FourOrbits 定理 1](../../paths/FourOrbits.md) 的 $a_4$，具体方程见 [AllLevels §4](../../paths/AllLevels.md)，取 $h=4,p=3$。已有结论为
$$
    0<t_4<T_n,\qquad F_n(t_4)-F_n(t_4+)>\frac1{20k}
$$
对充分大 $j$ 成立。这里研究**完全相同的有限间距**。

用 [Eleven §1](Eleven.md) 的单空位匹配类。放大到边长 $\ell$，对称后从偶格 $X$ 删去距墙至少 $\ell/4$ 的一个标号，剩余标号允许最大物理位移不超过一个固定小数 $\delta$。记这类 $n-1$ 点的最高分为 $F^{\rm mat}$，在单位方形计分，右迹取严格可行者的上确界。记 $D_1(t)$ 为从**任意**闭可行的 $n$ 点直接删一点能得的最高分。

**定理 1（有限间距）**　存在固定 $\delta>0$，使对所有充分大 $j$，
$$
          F^{\rm mat}(t_4)\ \ge\ D_1(t_4)\
                    > F^{\rm mat}(t_4+)+\frac{.18}k.                \tag{1}
$$
特别地，直接从原点数的一个四峰闭构型删去距方心最近的标号，便能超过所有严格可行的单空位匹配者，证明中有显式选法。两个值扣除 $R_0=S(X)-C_X(q_0)$ 后的常数项**相同**，见 [FifteenWindows](FifteenWindows.md)。这里 $C_X(q_0)$ 是在未变形格上删最近点的费用。

在原点数上还无条件地得到
$$
    \liminf_{j\to\infty} k\big(F_n(t_4)-F_n(t_4+)\big)
                    \ge \frac{23}{64}\cdot.041 c_1\cdot 2K>.189 ,     \tag{1a}
$$
其中 $c_1$ 在 §2 给出。这是同一已知真跳的下界改进。

**推论 2（有条件的全局传递）**　若 [VacancyLocation 的全平面单缺口性质](../../square/VacancyLocation.md) 成立，则对充分大 $j$，
$$
                 F_{n-1}(t_4)-F_{n-1}(t_4+)>\frac{.18}k.            \tag{2}
$$
反过来，即使只在无穷多项上 (2) 失败，也产生该性质的反例。这里全平面性质指从单位三角格删去有限点、加入比删点数少一的点、其余点作平方可和位移，若间距至少一，则结果是三角格恰少一点。这个性质仍未证明。

**另一跳点。** 同一列 $n$ 的 $t_2$ 上 [SignedVacancy 定理 1](SignedVacancy.md) 给出 $F_{n-1}(t_2+)>D_1(t_2)+.54$。因此同一轨道的两个已知跳点，对直接删除的反应已然不同。(1) 还不排除有某种非匹配缺陷超过该删点得分。

## 2. 用可复制的四个位置作比较

取 $L'k+R'M=1,\ 0<L'<M,\ Z=2L'k,\ T=Z-1,\ l=N-T$。用 FourOrbits §2 的离散原函数 $P_i$，包含墙切向项，物理位置 $\pi(i)=(i/M,i/k)\bmod 2$。该文给出
$$
  P_{-1-i}=P_i=P_{i+N/2},\qquad
   P_i/\ell=\Phi(\pi(i))+o(1)\quad\text{一致},\qquad P_*=-\min\Phi>.31 .
$$
若四个指标
$$
                   i,\quad -1-i,\quad i+N/2,\quad -1-i+N/2
$$
两两不同且循环间隔全大于 $l$，称 $i$ 可复制。令 $P_\circ$ 为所有可复制指标上的 $P_i$ 最小值。它们给出真实间距 $t_4$ 的闭构造。对
$$
                d(t)=\operatorname{dist}(t,\tfrac12\mathbb Z)
$$
有 $L/2<d(i/N)<1/4-L/2$ 且远离两端时就可复制。用 $o(k)$ 个横步可在保持物理极限为 $\Phi$ 最小点的同时进入上述区间，因为 $Z/N\to z$ 无理。所以 $P_\circ/\ell\to-P_*$。

**引理 3**　用 FourOrbits §4 的 $c_1$。这里取稍精确的初等下界
$$
   c_1=(2-2/s)\frac{\sqrt2-1+\log(1+\sqrt2)}2>.54 .
$$
等式由先沿横坐标积分得到。下界用 $\sqrt2>1.414$，以及对 $\log(1+\sqrt2)=2\operatorname{arctanh}(\sqrt2-1)$ 取前四个正项。对充分大的 $j$，若 $d(i/N)$ 在下列任一段，则
$$
\begin{split}
 & [0,.001],\qquad [.114,.115],\qquad [.131,.157],\qquad [.228,.25],\\
 &\hspace{32mm}P_i\ \ge\ P_\circ+.041c_1 .                         \tag{3}
\end{split}
$$

**证明。** 若沿无穷子列违反 (3)，则 $\pi(i)$ 必在进一步子列上趋于 $\Phi$ 的某个最小点。由 [InfiniteJumps §2.1](../../square/InfiniteJumps.md)，两坐标都远离整数墙。写 $R_{\rm step}=N-Z$ 表示本段的横向移位，$\alpha=R_{\rm step}/N=L+O(1/N)$。由 FourOrbits §3，$i$ 距离任何固定形如 $N(u'+2v'\alpha)/4$ 的分界指标至少 $\gg k$，$u',v'$ 为整数。有限多个移位同样成立。故在以下决定中可将 $\alpha$ 换成 $L$。用上述对称性让 $t=i/N\bmod (1/2)$ 在 $[0,1/4]$ 内，其值与原 $d$ 之差至多 $1/N$。各段人为设置的非端点有理界均非下列分界，故多出的 $1/N$ 无碍。

取 $|a|\le120$，设
$$
 \begin{split}
 D_0=D_1&=0,\qquad d_a=d(t+aL),\\
 D_{a+1}+D_{a-1}-2D_a&=
             \mathbf1_{d_a<L}+2\mathbf1_{d_a<L/2}-8L .
 \end{split}
$$
FourOrbits (6) 给出
$$
      (P_{i+aR_{\rm step}}-P_i)/c_1=a v_1+D_a+o(1),
        \qquad v_1=(P_{i+R_{\rm step}}-P_i)/c_1 .                  \tag{4}
$$
若 $L/2<d_a<1/4-L/2$，上述远离分界保证 $i+aR_{\rm step}$ 可复制，包括距界趋零的情形。

[精确检验](../certificates/copied_phase.py) 按全部 $d_a=L,L/2,1/4-L/2$ 将四段分为 $3,2,38,34$ 个开区间。每段内部判断固定，端点已由墙回避或相邻区间覆盖。在各段选可复制的 $b<0<a$，均有
$$
                 \frac{a D_b-b D_a}{a-b}<-.041 .
$$
程序在 $\mathbb Q(\sqrt3)$ 中排序及比较，最弱处可用 $.0417$。用 $a/(a-b),-b/(a-b)$ 对 (4) 的两式加权，$v_1$ 消失。两项原函数均至少 $P_\circ$，与假定矛盾。$\square$

## 3. 删除费用的误差是小于跳幅的

取上节 $P_\circ$ 给出的闭构造，删掉 $q_0$ 后的得分记为 $S_\circ$。对任意满足 [FourTangent](FourTangent.md) §1 得分下界的严格匹配竞争者 $Y$，用该文的 $x_i,A$，有
$$
 \begin{aligned}
 S(Y) &\le R_0-\frac{nB}{4\ell}\sum_i P_i x_i+o(k^{-1}),\\
 S_\circ&=R_0-\frac{nB}{4\ell}\,4A P_\circ+o(k^{-1}),
                        &\frac{k nB}{4\ell}&\longrightarrow\frac{23}{64}.
                                                                    \tag{5}
 \end{aligned}
$$
确实，把相位原函数在缺口补成相邻值的平均，令对应的点也在格上按这个位移补回。保留点的实际墙法向在展开中给非正的一阶贡献。由 [FourOrbits (3)](../../paths/FourOrbits.md) 的求和分部证明，整网得分公式有 $O(k^{-2})$ 余项，闭构造取等至同样余项。证明此公式只需位移 $O(B)$ 和反射关系，不用辅助点的间距。

对位移后辅助点的删除费用，逐项 Lipschitz 界只给 $O(1/k)$。以下说明多得的小量。记 $\mathcal K(x)=x/|x|,\ \mathcal K(0)=0$，原格单位位置 $p_b$，物理位移除以 $B$ 为 $w_b$。在 $C_X(q_0)$ 处展开，线性项为
$$
       \frac{nB}{\ell}\cdot\frac1n\sum_{b\ne q_0}
          \mathcal K(p_b-p_{q_0})\cdot(w_b-w_{q_0}).
$$
二阶项为 $O(n B^2/\ell^2)$，因倒距离和为 $O(n)$。括号中辅助点的位移有界，其系数由方心对称趋于零。其余位移中 $O(k)$ 个墙点的贡献在平均中消失。

为说明内部项也消失，注意
$$
             (i/N,\ Ti/N,\ \pi(i))
$$
在两单位圆和一个二周期方环面上联合均匀。对任意非平凡整数频率 $(a,b,d,f)$，几何和仅在 $a+bT+dk+fM\equiv0\bmod N$ 时非零。若 $b\ne0$，由 $T/N\to z$ 无理，最终不可能。否则先用 $M/k\to s$ 无理，再看常数项。因为 $w_i=Jf_i+\bar Jf_{Ti}$，而 $f_i$ 一致有界、有界变差、均值为零，取子列在圆上作 $L^1$ 收敛，两个相位坐标本身都是完整均匀网格，所以可以用连续函数逼近，再乘只依赖物理位置的有界黎曼可积函数。取原方块的示性函数和方向核即得所需结果。方向核中心的移动可先在小圆外处理，圆内用计数控制。这证明平均为 $o(1)$，得 (5)。

同样证明给出这条轨道上一般的精细删除公式。若 $N(\ell t-1)/B$ 有界且完整格点数可行，则
$$
           D_1(t)=F_n(t)-C_X(q_0)+o(k^{-1}) .                      \tag{6}
$$
对严格者取上确界时亦然，要求严格类非空。由 [TwoAtoms §2](../../paths/TwoAtoms.md) 完整竞争者都作 $O(B)$ 位移，投影原函数有界且有界变差。$q_0$ 与其余标号的删除费用有固定正差，见 [SignedVacancy §2](SignedVacancy.md) 及 FifteenWindows §3。因此所有充分大的格上最佳直接删除都在 $q_0$。上述消去一阶项的证明适用于每条子列，故对这些构型一致。特别地 $F^{\rm mat}(t_4)\ge D_1(t_4)\ge S_\circ$。

## 4. 严格者的统一上界

反证。若无穷多项有 $F^{\rm mat}(t_4+)\ge S_\circ-.18/k$，选严格竞争者使
$$
                       k(S_\circ-S(Y))\le.185 .
$$
由 (5) 的闭构造、$P_\circ/\ell\to-P_*$ 及 $nB/4\to c_{23}=23s/128$，这些竞争者达到 FifteenWindows 定理 1 的常数项。故可用 FourTangent 的全部结论，特别是其相位分类及命题 1。

写
$$
    W_i=(P_i-P_\circ)/\ell,\qquad
    W_i=\Phi(\pi(i))+P_*+o(1),\qquad
    E_k=\sum_i W_i x_i .
$$
在每个极限峰的充分小固定邻域内都有 $W_i\ge0$，且至少两个峰邻域全有 $W_i\ge .041c_1/\ell$。事实上 I 类两个距离都在 $[L/2,1/2-3L/2]$，其中 $[.115,.131]$ 本身可复制，其余由 (3) 覆盖。由 FourTangent 命题 1，至少一个距离在 (3) 的相对内部，该距离对应一对峰。II 类有距离零，以及在 $[L,.25]$ 的两个距离，同样满足。邻域可缩小到满足 FourTangent (6) 的取法。记该文误差为 $D$。

若 $ND$ 有界，所有负部及这些邻域以外的绝对质量都是 $O(1/N)$。此时由第一项正的曲率改进就得
$$
                  E_k\ge\frac{.041c_1}{\ell}(2K-o(1))-O(1/N).       \tag{7}
$$
须认真处理 $ND\to\infty$ 的子列。仍取出上述两个峰邻域的全部正质量乘 $.041c_1/\ell$，其值为 $.041c_1(2K+o(1))/\ell$。我们证明
$$
 \liminf\frac{E_k-(.041c_1/\ell)
                 \sum_{i/N\text{ 在所选峰邻域}}x_i^+}{D}
               \ \ge\ P_*\beta-\Delta_\Phi\chi>0 .                 \tag{8}
$$
这里 $\Delta_\Phi=P_*+\Phi(1/2,1/2)$，$\beta,\chi$ 取 FourTangent §4 的子列极限。

八个缺口步的物理位置在模一后都趋于方心，它们的 $|x_i|$ 总和是 $O(D)$，故在 (8) 中贡献 $-\Delta_\Phi\chi$。其余步取 $0\le\psi\le1$ 为峰集外紧支撑的连续函数，在各峰外要估计
$$
       \frac1D\sum_{i\notin\mathcal E}\psi(i/N)W_i x_i .
$$
这里总绝对质量是 $O_\psi(D)$。可把 $W_i$ 换成 $\Phi(\pi(i))+P_*\ge0$，误差趋零。用 FourTangent (3) 的第一式作下界，$d_i'$ 的误差趋零。共轭坐标 $Ti/N$ 在切口集 $\mathcal B$ 的小邻域内，丢弃 $G$ 的正部，负部由该文 (9) 控制。在其余各段上，$G(H_{Ti})/D$ 局部一致有界，沿对应网格在 $L^1$ 趋于
$$
                        K(2\mathbf1_{\mathcal L}-1)V .
$$
用本篇 §3 的联合均匀性，注意缺口步的共轭坐标远离切口且个数有界，穷尽得到下极限至少
$$
           \left(\int\psi\right) P_*
               \left(\gamma+\theta K\int(2\mathbf1_{\mathcal L}-1)V\right)
                    =\left(\int\psi\right)P_* \beta .
$$
这里用了 $\Phi$ 的物理均值为零。被减去的曲率改进在 $\psi$ 的支撑内只占 $O_\psi(D/\ell)$。令 $\psi$ 在缩小的峰邻域以外恒等于一。在剩下的邻域中正部已经足以支付相应的曲率改进，负部除以 $D$ 后随半径趋零。后一点由同一斜边不等式得出，先排除共轭坐标接近 $\mathcal B$ 的负部，再对其余有界被积量用小弧长度控制。这证明 (8) 的第一项不等式。

由 [CenterWeight §4](CenterWeight.md)、FourTangent (2) 和 [精确常数检验](../certificates/copied_phase.py)，
$$
     P_*\beta-\Delta_\Phi\chi\ge
                 \big(.31\cdot2\theta K-.013/.008\big)Q>0 .
$$
于是两种尺度都给出 $\liminf \ell E_k\ge .041c_1\cdot 2K$。因 $\sum x_i=4A$，用 (5) 得
$$
             \liminf k(S_\circ-S(Y))
                   \ge \frac{23}{64}\cdot.041c_1\cdot 2K>.189 .
$$
这与 $.185$ 的假定矛盾，得 (1)。事实上对任意严格匹配者的序列，如果 $k(S_\circ-S(Y))$ 有上界，完全相同的证明都给出这个下极限。以 $o(1/k)$ 的精度逼近匹配类右迹，得到 $k(S_\circ-F^{\rm mat}(t_4+))$ 的相同下界。由 (6) 的严格版本，$F^{\rm mat}(t_4+)\ge D_1(t_4+)=F_n(t_4+)-C_X(q_0)+o(k^{-1})$，连同 $S_\circ\le D_1(t_4)$ 及 (6) 即得 (1a)。$\square$

## 5. 全局结论还需要什么

若 (2) 在无穷子列失败，在每项选严格可行者使 $k(S_\circ-S(Y))\le.185$。沿此子列它们不能有匹配类子列。因得分至少 $S(X)-C_X(q_0)+O(1)$，可用 [Eleven §6](Eleven.md) 对 VacancyLocation 的归约，那里仅用固定正的 $3k^2-M^2$、互素异奇偶及放大后间距至少 $1-O(k^{-4})$。故唯一的净缺一组在宏观上趋于方心，其全平面极限若为标准单缺点则能重新编号进入匹配类，矛盾。该极限即给出推论 2 的反例。反向用反证即得 (2)。这里 $t_4<T_n\le T_{n-1}$ 保证严格内点。

对 [参数 11 的双原子间距](OpeningBall.md)，同一全平面性质推出少一点后整段无跳。本篇表明传递与丢失在同一类负错配问题中都值得区分，必须分别检查有限增距约束和缺口的得分贡献。
