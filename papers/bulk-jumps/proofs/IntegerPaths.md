# 整数步数与压力的有限估计

本篇可单独使用。不要求存在中央空洞、趋于三角格、点数接近容量或目标函数最优。输入是一组实际接触上的非负平衡。它将横向压力分成整步数最少的贯穿链及一个可由竖力控制的余量。

## 1. 设定和贯穿链

在 $[0,\ell]^2$，站点互距至少一。只在接触上取 $l_{ij}\ge0$，只在活跃墙处取外法向 $\nu$ 和反力系数 $b_{i,\nu}\ge0$。设
$$
      f_i+\sum_j l_{ij}(X_i-X_j)=\sum_\nu b_{i,\nu}\nu .
$$
记 $F=\sum|f_i|$，$B_x,B_y$ 分别为右、上墙反力和，$Y=B_y+F$。允许在 $f$ 以外另加任意多个等高竖向力偶，即每对只在竖向有分量、合力为零且两站点实际纵坐标相同。这些额外力不计入 $F$。

**命题 1**　取整数 $m\ge2$，$\ell=m-\sigma$，$0\le\sigma\le1/10$。从左墙到右墙只走 $m$ 条单位接触边的路径彼此无公共顶点。令 $\mathcal P$ 为全部这种路径。每条从左向右定向，$d_e=(a_e,b_e)$ 为单位步，取
$$
       r_P=\min\{\text{左端的左墙反力},\ \min_{e\in P} l_e a_e,
                                     \ \text{右端的右墙反力}\}.
$$
则有
$$
 \begin{split}
 0\le B_x-\sum_{P\in\mathcal P}r_P
       &\le F+\ell Y/(1+\sigma),                                  \\
 \sum_{P\in\mathcal P} r_P\sum_{e\in P} b_e^2/a_e&\le \ell Y,       \\
 r_P \max_{e\in P}|b_e|/a_e&\le Y .                                \tag{1}
 \end{split}
$$
特别地 $\sigma=0$ 时，每条这样的路径都是笔直水平排，扣除它的最小反力后仍有平衡。当 $0<\sigma\le1/10$，
$$
 B_x\le F+\frac{\ell Y}{1+\sigma}
       +Y\min\left\{\frac{\ell}{2\sigma},\
                      |\mathcal P|\sqrt{\frac m{2\sigma-\sigma^2}}\right\},
         \qquad |\mathcal P|\le\lfloor\ell\rfloor+1 .              \tag{2}
$$
在整数另一侧，若 $\ell=m+\delta$，$0<\delta<1$，则
$$
                    B_x\le F+\ell Y/(1-\delta).                   \tag{3}
$$

**证明**　沿 $P$ 有 $\sum(1-a_e)=\sigma$，故 $a_e\ge.9$。同一站点向右的这类邻点至多一个，因相距至多 $2\sqrt{1-.9^2}<1$。向左同理。故两路一旦相遇便全同。第一点只能是左墙唯一对应的起点，按墙上分离得到条数界。

用单位坐标的纵坐标测试平衡，以及将任何不经过站点的水平截线以上的平衡相加，得到
$$
         \sum_e l_e b_e^2\le\ell Y,\qquad
              \sum_{e\text{ 过横截线}} l_e |b_e|\le Y .            \tag{4}
$$
两式中都允许附加力偶。在一条边两端高度之间取截线，就得到 (1) 最后一式。第二式由不交及 (4)。

按 [ContactFlow 第 2 节](../../square/ContactFlow.md) 从左至右定向所有具有正横投影的边，横流量为 $l_e a_e$，将体力源汇与墙源汇分开。先抽出各条 $P$ 的横流 $r_P$，也同步扣除墙源汇。此步只分解横向流量，$\sigma>0$ 时**没有**断言剩余是二维平衡。余下流中贯穿两墙的正流路径必有至少 $m+1$ 步，每条代价
$$
       \sum b_e^2/a_e=\sum(1-a_e)(1+1/a_e)\ge 2(1+\sigma).
$$
代价乘流量再加总不超过 $\ell Y$。右墙吸收的其他流量至多 $F$。这给第一式，实际上其末项分母可再乘二。同样的论证给 (3)，也可再乘二。最短路径有
$$
      \sum b_e^2/a_e\ge2\sigma,\qquad
      \sum b_e^2=2\sigma-\sum(1-a_e)^2\ge2\sigma-\sigma^2 .
$$
将前者用于 (1) 第二式，后者用于最后一式即得 (2)。证毕。

## 2. 正则压力和累计损失

现在用单位方形坐标 $x_i=X_i/\ell$，$t=1/\ell$。在全局最优值的正则开段取 $f_i=\nabla_i S(x)/n^2$，不附加力偶。此时 $F\le1$，[ContactFlow](../../square/ContactFlow.md) 的平衡与坐标测试给
$$
        p=-tF_n'(t)/n^2=B_x+B_y-F_n(t)/n^2 .
$$
故 $|p-\sum_P r_P|\le C m(1+B_y)$。令 $I$ 为 $0<\sigma\le1/10$ 内的一段，积分只在正则点取，则
$$
 \left|\frac{C_n(I)}{n^2}-\int_{\sigma(I)}
          \frac{\sum_{P}r_P}{m-\sigma}\,d\sigma\right|
                \le C\int_{\sigma(I)}(1+B_y)\,d\sigma .           \tag{5}
$$
按固定活跃行可取可测荷载，例如最小平方和的平衡。在 $m<\ell<m+1/2$ 用 (3)，右边把 $d\sigma$ 换成 $d\ell$，左边无路径项。

**一个可检验的充分条件。** 对 [UniformWindows 第 2 节](UniformWindows.md) 的 $j$ 带，$\gamma=2^{1-j}<1$，$\sigma\in[0,Dg^2]$，$g\asymp1/m$。每个点数，若
$$
     \int_0^{Dg^2}(1+B_y)\,d\sigma=o(m^{-1-\gamma}),\qquad
     \int_0^{Dg^2}\sum_{P}r_P\,d\sigma=o(m^{-\gamma}),              \tag{6}
$$
则有真跳且累计跳幅 $\asymp n m^{1-\gamma}$。跨点数时，只需 (6) 左端在整带的算术平均满足同一上界，便有除 $o(m^2)$ 个以外的所有点数在开区间中有真跳。直接用 (5)、UniformWindows (4) 及 Markov 不等式。此处左端的无跳由 [RootTurns](RootTurns.md) 保证。对于只计开区间，也可直接用原来扣掉左端的估计。

不应把 (2) 当成已证 (6)。例如即使 $B_y$ 有界，用 (2) 的第二个平方根界也只能把第二个积分估成 $O(\sqrt m)$。第一式在 $B_y$ 有界时自动满足。对于 $B_y$ 有界的情形，更一般的充分条件是
$$
      \int_0^{Dg^2} \sum_{P\in\mathcal P}
                        \frac1{\max_{e\in P}|b_e|}\,d\sigma=o(m^{-\gamma})
$$
其中可只取有贯穿正流的链。这正是 (1) 的最后一式。

## 3. 可直接移用的检测

* 若 $m<\ell<m+1/2$ 且对所有非负平衡有 $B_y\le C F$，则没有非零自应力，正则压力至多 $C' m$。
* 在 $\ell=m$ 时，只要能对某一最优者证明全部自应力 $B_y=0$，就可排除该点的真跳。若每个最优者都满足这一点且各自至少有一条直排，则必为删除深度一的平方根折点，见 [RootTurns 第 1 节](RootTurns.md)。这部分无需统一的系数界。
* 近满网形情形可用 [VerticalWork](VerticalWork.md) 检验 $B_y\le C F$ 的充分条件。那里允许任意删点，但须能补回一张符合位移界的可行整网。中央孔情形的 [SlitWork](SlitWork.md) 不要求能补网，改用局部几何及上下半区贴墙极限。
