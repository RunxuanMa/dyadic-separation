# 小上墙力时有很多不同夹层不能接回

在同一构型中控制最短链单口的一个用途，是把大水平压力转为一族两两分开的接触图障碍。障碍可用不含荷载的凸可行性检验识别。这里首先选择**全部**最短贯穿链，包含零荷载的步，以免测试图的选择依赖某一份平衡。

## 1. 几何检验

沿用 [SinglePort](SinglePort.md) 的定向、参数、位置和荷载。$e_i=|X_i-p_i|$，$p_i$ 是 [ReverseHeights (1)](ReverseHeights.md) 的最近格点，平手任取。$v_i=X_i-p_i$。最短左右贯穿链从下到上排列。相邻两条 $P,Q$ 连同它们之间的点形成一个闭带，后者称为内部点。只取同在上尖以上或下尖以下的一侧的链对，允许 [ChainBlocks §3](ChainBlocks.md) 的有界物理误差。带图取所有至少涉及一个内部点的实际接触。称两端链及内部点中的左右贴墙点为端点。记
$$
                    h_0=m^{-1/2},\qquad R_i=m^\chi e_i .
$$

以下称一个闭带有障碍，要求两端排号差至少四，所有端点 $e_i\le h_0$，且满足下述几何条件。

* 对每个 $h_0\le h\le1/3$ 在 $e_i>h$ 的带图上取一个连通分量 $C_h$，可取成随 $h$ 增大嵌套缩小。每个所取分量都使以下系统无解。记 $C=C_h$。
$$
 \begin{split}
       Z_i=p_i\ (i\notin C),\qquad |Z_i-p_i|\le R_i\ (i\in C),\\
       (X_j-X_i)\cdot(Z_j-Z_i)\le1
               \quad(ij\text{ 为带图中至少一端在 }C\text{ 的边}).
 \end{split}                                                       \tag{1}
$$
* 特别地，取 $h=1/3$，或有 $|C|\ge m^\chi/12$，或即使去掉 $R_i$ 限制，仍无法把边的要求加强到 $|Z_j-Z_i|\le1$ 后接回。还有一条涉及 $C$ 的接触满足 $(X_j-X_i)\cdot(p_j-p_i)>1$，其参考步长至少 $\sqrt3$。

第二项其实由第一项推出。若第二项的无半径、边长至多一的系统可解且 $C$ 有外部邻点，则沿一条至多 $|C|$ 步的路到外部邻点，得 $|Z_i-p_i|\le2|C|+2$，因参考误差均不超过覆盖半径。无外部邻点时在 $C$ 取同一格点即可。$|C|<m^\chi/12$ 时这就给出 (1) 的解。最后将所有 $Z_i=p_i$ 代入 (1)。以上只用有限多个 $h$ 所给的不同高点集。

**定理 1**　设 $0<\delta<7/171,\ \beta>0$，固定
$$
        0<\lambda<\min(\beta,7/171-\delta),\qquad
        0<\chi<1/9-\delta .
$$
若 $P_*=(B_x+F)/m^2>0$ 且
$$
             P_*\ge m^{-8/9-\delta} M,\qquad
             Y=B_y+F\le m^{1-\beta}P_* ,                          \tag{2}
$$
则每个充分大网格上至少有 $m^\lambda$ 个两两不共点的有障碍闭带。每个选中的带可同时要求 [WorkRoutes 定理 1](WorkRoutes.md) 中的有向路和嵌套传功量都至少为 $cP_*/m$。该传功结论使用实际给定的平衡。几何检验 (1) 可以用全部接触，亦可只用正荷载边并按正荷载取分量。

## 2. 截出互不相交的带

由 [ChainTransport §2](ChainTransport.md) 及 [ChainBlocks (6)](ChainBlocks.md)，各链点的最近标号是 $(i,\alpha j_P)$，误差 $O(m^{-4/7}\log^{1/7}(2m))=o(h_0)$，不同链的 $j_P$ 差非零且为偶数。无边能从下到上越过一条链，亦无直接接触把不同链相连。开带的点不碰水平墙，因它们与两链的排高相差均超过 $.8$。每个链点的非链接触都有 $|d_{ij,y}|>.75$。

若 $j_Q-j_P=2$，对每个内部点，在两链中各取一个水平距离至多 $1/2+O(\sigma)$ 的点。由分离性，该点高出下排及低于上排至少 $\alpha-o(h_0)$，故其高度等于中排高加 $o(h_0)$。再由分离性其横坐标距最近半整数（奇数除二）为 $o(h_0)$。这样的闭带不会有高点。

记 $\mathcal H_P$ 为 SinglePort (1) 的左端。取 $\lambda'$ 严格介于 $\lambda$ 与 $\min(\beta,7/171-\delta)$ 之间。由该文 (2)，
$$
           \max_P\mathcal H_P\le C m^{-\lambda'}P_* .              \tag{3}
$$
按 (2) 有 $M/m=o(P_*),\ Y/m=o(P_*)$。从 IntegerPaths 的路分解，
$$
      \sum_P r_P\ge B_x-F-\ell Y=(1-o(1))m^2P_* .
$$
所以有链。以 $V_P=y-\alpha j_P$ 代入 ChainTransport (4)。在所有链上，体力项绝对值之和至多 $C M/m$，由 ReverseHeights (1)。碰水平墙的标号只能在 $j=0,k$，相应费用 $O(Y/m)$。故
$$
       \sum_P\int V_P\,d(\mu_P^+-\mu_P^-)\ge cP_* .              \tag{4}
$$
首尾两个单口及跨越中央孔的至多一对相邻口，由 (3) 可略去。另删去开带内有左右贴墙点 $e_i>h_0$ 的链对。在固定宏观外框用 [MovingDisks (1)](MovingDisks.md)，任取 $0<\kappa<\lambda'$，除去总半径 $O(m^\kappa)$ 且半径至少一的盘外，贴墙点最近误差 $O(1/m)$。盘内在两条竖墙上共至多 $O(m^\kappa)$ 个点，故由 (3) 这项删除也只损失 $o(P_*)$。

对剩下每对定义
$$
        T_{PQ}=\sum_{i\in P\cup Q} b_i^{PQ}\cdot v_i,\qquad
        b_i^{PQ}=\sum_{j:\ ij\text{ 是带图的边}}l_{ij}(X_j-X_i).
$$
在 $P,Q$ 的端口，这是 (4) 中该对的竖向项加上 $O(\sigma Y)$，因为链上横移至多 $\sigma$ 且同侧非链荷载和至多 $2Y$。共 $O(m)$ 对，故
$$
            \sum T_{PQ}\ge c'P_* ,\qquad
             |T_{PQ}|\le C m^{-\lambda'} P_* .                    \tag{5}
$$
这里没有对各链取最小流之外的水平荷载上界。

## 3. 真实体力与局部接回

把开带内左右贴墙点也加进端点集，使用 WorkRoutes (2) 的 $W,\varepsilon$。开带中的实际接触没有漏掉，故非端点 $b_i^{PQ}=f_i$，贴墙点 $b_i^{PQ}=f_i-\sum b_{i,\nu}\nu$。后者有 $\nu\cdot v_i\le0$，由 $e_i\le h_0$ 及右墙位置 $\ell=m-\sigma$。令 $A_{PQ}=\sum_{\rm 内部点}|f_i|R_i$，有
$$
       W-2\varepsilon\ge T_{PQ}-2 A_{PQ},\qquad
       \sum A_{PQ}\le C m^{\chi-1}M=o(P_*).
$$
第二式仍用 ReverseHeights (1)，以及开带不交。由 (5)，保留 $T_{PQ}-2A_{PQ}\ge c''P_*/m$ 的链对，取 $c''$ 充分小，保留的和仍至少是 $P_*$ 的固定正倍。每一项至多 $C m^{-\lambda'}P_*$。按相邻链对的起始序号分奇偶，较多的一类有至少 $c m^{\lambda'}\ge m^\lambda$ 个，且闭带互不相交。WorkRoutes 定理 1 给出所述路径和一族嵌套分量。取任一正质量选择，该文 (4) 的第二行排除 (1) 的解。已有高点，故两端排号差至少四。证毕。

## 4. 固定点数的多个窗口

**推论 2**　任取
$$
  0<\lambda<7/171,\qquad 0<\chi<1/9,\qquad
  0<\omega<1/9-\lambda .
$$
在 [PowerLayers 定理 1](PowerLayers.md) 中取
$$
    \max(1/9-7/171+\lambda,\chi,\omega+\lambda)<\nu<\xi<1/9.
$$
对每个充分大的 $n$，每个网格 $m$ 的首单位内，记 $L_m$ 为存在一个正则全局最优者、一种合格定向和一份真实得分平衡，满足 $B_y\le m^\omega$ 且不具有上述至少 $m^\lambda$ 个不交障碍带的部分。则
$$
               \sum_{m\in\mathcal M_n}\mu(L_m)
                             \le C n^{-(\xi-\nu)/2}.               \tag{6}
$$
在 $p>m^{1+\nu}$ 处，每份 $B_y\le m^\omega$ 的平衡本身亦须有定理 1 的传功结论。

事实上 $p=B_x+B_y-S/n^2$，$M+F=O(1)$。在后一情形 $P_*\gtrsim m^{-1+\nu}$，(2) 可取 $\lambda<\beta<\nu-\omega$，$1/9-\nu<\delta<\min(7/171-\lambda,1/9-\chi)$，故 $L_m\subset\{p\le m^{1+\nu}\}$。检验只用有限图和实代数约束，或直接用外测度。于是 PowerLayers (1) 给出 (6)。若 $J(n)\le B$，则首单位除去右端量的损失层后，至少 $|\mathcal M_n|-B$ 个固定无跳窗在同一相对损失层上同时须满足此二择一。端点、右迹及跨窗计数均同该文。

这一结论没有给每个有障碍带计一个跳跃。各窗允许有极不相同的接触图，也没有排除所有窗都出现大上墙反力。
