# 反向墙测试与实际接触路径

[论文 II](../../polytopes/SeparationPolytopes.tex) 中的反向墙问题判断是否存在非负自应力。这里把反向位移的代价写成一个只用实际接触路径的量。在深窗上允许横宽稍减，仍可由此排除一部分大反力。全篇允许没有标号的构型，也不要求列表中有任何一条贯穿整宽的水平排。

## 1. 消去横向位移

用 [IntegerPaths](IntegerPaths.md) 的物理坐标 $X_i\in[0,\ell]^2$，点距至少一，接触指点距一。用 $L,R,D,T$ 依次记贴左、右、下、上墙的指标集。令 $m>0$ 为一个归一化尺度。给定实数 $h_x,h_y$，允许负数。在非竖直接触上，按**真实横坐标**增加的方向定向，写
$$
        X_j-X_i=(a_{ij},b_{ij}),\qquad a_{ij}>0 .
$$
考察任意有向路径 $P$，允许单点，首尾记为 $i(P),j(P)$。给各点赋实数 $w_i$ 及 $r_i\ge0$，写
$$
     C(P)=\sum_{ij\in P}\frac{b_{ij}}{a_{ij}}(w_j-w_i),
     \qquad
     A_i=\begin{cases}0&i\in L,\\r_i&i\notin L,\end{cases}
     \qquad
     D_i=\begin{cases}\max\{-r_i,h_x\}&i\in R,\\-r_i&i\notin R.\end{cases}
$$
记 $\mathcal D(h_x,h_y)$ 为
$$
                      \frac1{m^2}\sum_i (r_i+|w_i|)               \tag{1}
$$
在下列条件下的最小值，无解取 $+\infty$。
$$
 \begin{array}{ll}
 w_i\le0\ (i\in D),\quad w_i\ge h_y\ (i\in T),\\
 w_j\le w_i &\text{竖直向上接触 }ij,\\
 C(P)\le A_{i(P)}-D_{j(P)} &\text{每一条上述路径。}
 \end{array}                                                       \tag{2}
$$
给定 $r,w$ 后，末行只需一次按横坐标的递推。即使 $\ell$ 极接近整数、接触方向极接近竖直，公式也不作角度截断。

**定理 1**　对任意有限构型有精确对偶
$$
    \boxed{\qquad \mathcal D(h_x,h_y)=
       \sup\{h_x B_x+h_y B_y:\ m^2\max_i\|f_i\|_\infty\le1\}.\qquad} \tag{3}
$$
上确界遍历该构型全部非负接触及墙反力，$f_i$ 满足实际平衡，不加等高力偶。这里 $B_x,B_y$ 是右墙和上墙反力。允许用零荷载。特别地，$\mathcal D<\infty$ 当且仅当没有 $h_xB_x+h_yB_y>0$ 的非负自应力。

**证明。** 对 $v_i=(u_i,w_i)$ 要求
$$
 \begin{split}
   (X_j-X_i)\cdot(v_j-v_i)&\le0\quad(ij\text{ 接触}),\\
      u_L\le0,\qquad u_R&\ge h_x,\qquad w_D\le0,\qquad w_T\ge h_y .
 \end{split}                                                       \tag{4}
$$
固定 $r,w$，加上 $|u_i|\le r_i$。每个非竖直步给 $u_j\le u_i-C(ij)$，墙及绝对值要求 $D_i\le u_i\le A_i$。必要性由相加得出。反过来取
$$
              u_j=\min_{P:\ j(P)=j}\{A_{i(P)}-C(P)\}.
$$
所有步骤严格向右，没有环。加一步即得边约束，单点路径给上界，(2) 给下界。故 (1)–(2) 恰为 (4) 下的 $\sum_i\|v_i\|_1/m^2$ 最小化。

以 $v$ 测试平衡，得
$$
 \begin{split}
 h_x B_x+h_y B_y
 &\le \sum_{i,\nu} b_{i,\nu}\nu\cdot v_i\\
 &= \sum_i f_i\cdot v_i+
        \sum_{ij}l_{ij}(X_j-X_i)\cdot(v_j-v_i)
 \le\sum_i f_i\cdot v_i .
 \end{split}                                                       \tag{5}
$$
对 (4) 四墙外向位移下界和接触负投影下界分别乘非负对偶变量 $b,l$。在 $v$ 处所得系数正是
$f_i=\sum_\nu b_{i,\nu}\nu-\sum_j l_{ij}(X_i-X_j)$。线性规划强对偶给 (3)，其中每点两个坐标的绝对值分别给一个对偶界。若 (4) 不可行，线性择一给 $f=0$ 且墙下界加权和严格为正的证书，可任意放大。反向由 (5)。$\square$

当 $h_x=0,h_y=1$ 且 $0<m-\ell<1$、$m$ 为整数时，任一非零非负自应力都有 $B_y>0$。事实上 $B_y=0$ 时竖位置测试只允许水平接触，必须有贯穿两墙的水平单位链，这会使 $\ell$ 为整数。因此 $\mathcal D(0,1)<\infty$ 足以排除该构型存在刚核。无限大只能认定有自应力，不能据此认定刚核。

## 2. 允许横宽缩减的首单位结论

用 [WallThreshold](WallThreshold.md) 的 $\alpha=\sqrt3/2$，$g=m-\alpha k\asymp1/m>0$，$\ell=m-Eg^2/2$，$1.28\le E\le1.31$，固定充分小的正孔面积紧带。沿选定晶向将密墙置于水平方向。对任意固定 $\kappa>0$，
$$
                  \mathcal D_\kappa=\mathcal D(-g m^{-\kappa},1).
$$

**推论 2**　对实际全局最优者，闭值或严格右迹均可，$d\le D_0$ 固定，有以下结论。

* 充分大时 $\mathcal D_\kappa<\infty$ 当且仅当没有非零非负自应力。闭值的某一最优者满足此条件即可排除该间距的真跳。
* 在正则点，对每个 $\epsilon>0$ 有
$$
     p=-tF_n'(t)/n^2\le
            C_{\epsilon,\kappa,D_0}m^\epsilon
                      (m^{37/32}+m\mathcal D_\kappa).             \tag{6}
$$
* 在 [ShiftWindow](ShiftWindow.md) 的整带点数 $B_m$ 上取 $c_0\le mg\le.51$。任给 $0<\eta<1/6$，可如 WallThreshold 取 $s=\eta/100,\ \gamma=1/6-s$ 及相应的 $\beta>0$ 和开子窗 $I'_n$。有
$$
   \frac1{|B_m|}\sum_{n\in B_m}\frac1n
       \int_{\substack{t\in I'_n\ {\rm regular},\ d\le D_0\\
                    \mathcal D_\kappa\le m^{1/6-\eta}}}
                  -F'_n(t)\,dt
                       \le C m^{-2s}.                              \tag{7}
$$
存在一个最优者及允许的定向使积分条件成立即计入。特别地，对每个固定 $B>0$，除 $O(m^{2-s})$ 个点数外，若窗内无跳，从左端右迹开始的前 $B$ 个归一化损失单位中，至少 $B-O(m^{-s})$ 个单位的所有正则最优者及允许的定向均有 $\mathcal D_\kappa>m^{1/6-\eta}$。

**证明。** 非零自应力有 $B_y>0$，按 WallThreshold (1) 有 $g B_x\le C_\epsilon m^\epsilon B_y$。取 $\epsilon<\kappa$，用定理 1。无自应力时有一阶严格开距方向，真跳判据见论文 II。

在正则点取实际得分平衡，$m^2\max_i\|f_i\|_\infty\le C$，由 (3)
$$
          B_y\le C\mathcal D_\kappa+g m^{-\kappa} B_x .
$$
再代入 WallThreshold (1)，取其中指数小于 $\kappa/2$ 和指定 $\epsilon$。吸收 $B_x$ 项，由 $p=B_x+B_y-F_n/n^2$ 得 (6)。用 $\epsilon=s$ 时，因 $37/32<7/6-3s$、$\eta=100s$，积分区内 $p\le C m^{7/6-2s}$。按 $ng^2/(2\ell)\le C/m$ 换元并用平均窗宽 $O(m^{-\gamma})$，得 (7)。选择条件可用有限图和线性不等式表述，在固定 $m,n$ 下阈值只是常数，故可测。最后如 [FirstUnit §1](FirstUnit.md) 用 Markov，取 $D_0$ 覆盖最初 $B$ 单位的亏损。开子窗两端分别取右迹和闭值，均不计端点跳幅。$\square$

## 3. 只查路径片段的版本

例如给定 $w\in[0,1]^n$，在底为零、顶为一，竖直接触向上不增。取 $R_*\ge1$。若在所有从左墙到右墙的路径上 $C(P)\le g m^{-\kappa}$，在所有其余路径上 $C(P)\le R_*$，则 $\mathcal D_\kappa\le n(1+R_*)/m^2$。用全体 $r_i=R_*$ 代入 (2) 即可。这里第二项要求的是所有片段，不是只检查不能再延长的路径。若连第一项中的小正数都可换成零，则 $\mathcal D(0,1)$ 有同一个界，可直接控制上墙反力。

(5) 还可用于有限位移。若某组 $Z_i$ 满足每条原接触上 $|Z_j-Z_i|\le1$，且 $v=Z-X$ 满足四墙下界，则
$$
 h_x B_x+h_y B_y+
       \frac12\sum_{ij} l_{ij}
         \left(|v_j-v_i|^2+1-|Z_j-Z_i|^2\right)
                       \le\sum_i f_i\cdot v_i .                    \tag{8}
$$
这是 (5) 中接触项的恒等展开。$Z$ 不要求分离，也不用比较任何未接触点对或未贴墙的墙距。该式给出一个由纯接触图出发的构造方向。
