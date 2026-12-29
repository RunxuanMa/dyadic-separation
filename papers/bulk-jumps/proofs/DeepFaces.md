# 第一深窗的连续支撑点必须保留整链

取 [SupportBand](SupportBand.md) 和 [PrescribedLoad](PrescribedLoad.md) 的同一批点数，$0<c_0\le mg\le.51$ 和 $.165<r_0<r_1<\kappa<\gamma<1/6$。$q\in[m^{r_0},m^{r_1}]$，$a\in\mathcal M_n(q)$。记 $\ell_0=m-ag^2/2$，$h=\ell_0-\ell$。先固定网格和 $n$，沿右支令 $h\downarrow0$。只有在起点的图、力和速度已经确定后，才用大网格估计。每个 $a$ 都在 [WindowSum (4)](WindowSum.md) 的严格开窗内。

## 1. 同一闭值上的两种平衡

**定理 1**　若 $a$ 处全局值连续，任取一条真正右最优支及其起点 $X$，则 $X$ 上有以下两份非负平衡。均按右上墙力和 $B=B_x+B_y$ 归一为一。

* 第一份使用全部接触和贴墙行，各行严格正，体力为 $(\lambda/q)f$，$f=\nabla S(X)/n^2,\ \lambda=ng^2/(2m)$。
* 第二份只用右侧保持的行 $G$，体力为 $c(\lambda/q) f$，其中 $0\le c<1$。有限右斜率时 $c=q/U_+$，$U_+$ 为 [PressureChords (1)](PressureChords.md) 的物理损失右斜率。无限右斜率时 $c=0$。

两份及其任意凸组合均有
$$
    B_y\asymp m^{-1},\qquad B_{\rm path}=\sum_P r_P\ge c_*>0.      \tag{1}
$$
这里 $P$ 是 $m$ 步的实际左右贯穿链，最小横力 $r_P$ 包括两个墙端。特别地，有**整条链连同墙端在真实右支上继续保持**。还可在每份平衡上先把 $B_y$ 调为一，使用 [RowRelay (2)](RowRelay.md) 的跨排传力或集中条件。

**证明。** 连续保证右起点 $X$ 也是闭值全局最优者，故有 PrescribedLoad (1) 的严格正解，给第一份。有限右斜率时，真实右侧平衡的 $B$ 趋于 $U_+/\lambda$，且 $U_+>q$。由总接触力至多 $\ell B$，沿子列取极限再归一。无限右斜率时 $B\to\infty$，先除以 $B$ 再取极限，得非零自应力。这两种极限只用保持行。

对体力系数 $d\in[0,\lambda/q]$ 的任一归一平衡，$M=m^2\max|d f_i|,\ F=\sum |d f_i|$ 均为 $O((mq)^{-1})$。取 $0<\epsilon<(r_0-.165)/2$。由 [WallThreshold (1)](WallThreshold.md)，
$$
          1\le C m^\epsilon\left(m^{37/32}M+m(B_y+F)\right).
$$
因 $37/32-1=.15625$，含体力两项趋零，故 $B_y\gtrsim m^{-1-\epsilon}$，$M/B_y=O(m^{-.165})$。由 [TipBalance (1)](TipBalance.md) 得 $B_y\gtrsim m^{-1}$。再用 PrescribedLoad §1 已核对的 ForcedFlow 和 RowRelay 输入，均只要求归一后的体力上界、同一闭值最优者及两翼预算。得 $B_x>.60m B_y,\ B_{\rm path}>.35m B_y$，从而 (1) 成立。链有正最小力代表每条边和两端贴墙均在所选正支持。$\square$

## 2. 有限斜率和无限斜率的不同检验

沿链向右记单位步为 $(a_e,b_e)$，$\sigma=m-\ell_0$。以下速度与位移均用物理边长减少量 $h$ 作参数。设 $v_0$ 为右支在 $h^1$ 处的系数。有限右斜率时 $u=X(h)-X=O(h)$，置 $v_1=0$。无限右斜率时取 [CrossedFaces](CrossedFaces.md) 的 $v_1$，即 $h^{1/2}$ 系数，允许有更低阶运动。用第 1 节第二份平衡；无限斜率时还可改取
$$
    \frac{M_1}{\beta A},\qquad
    \frac{W_1}{\beta A},
                                                                    \tag{2}
$$
或它们与第二份纯应力的任意凸组合。第一项用全部起始行的正向系数，第二项是右侧实际压力的极限。两者都满足 (1)。只有后者自动保留逐边精确的接触。

**推论 2**　对所取平衡的每个 $r_P>0$，令
$$
      K_P=\frac12\sum_{e\in P}\frac{|D_ev_1|^2}{a_e}.
$$
则有
$$
 \begin{split}
 \sum_{e\in P}\frac{b_e}{a_e}D_e v_{1,y}&=0,\\
 1+\sum_{e\in P}\frac{b_e}{a_e}D_e v_{0,y}&=K_P,\qquad
                           \sum_P r_P K_P\le1,                    \tag{3}\\
    \sum_{e\in P}|D_e v_{0,y}|^2
                    &\ge\frac{(1-\sigma)^2}{2\sigma}(1-K_P)^2 .
 \end{split}
$$
若右斜率有限，每条保留重链都要求 $\sum |D_e v_{0,y}|^2\gtrsim m^2$。若无限，则总最小流不小于 $c_*/2$ 的链满足 $K_P\le 2/c_*$。在深度 $k\ge2$ 时，(2) 支撑的每条正最小流链的每个站点上都满足 $v_k=0$。这里 $v_k$ 是最先出现的 $h^\beta$ 速度。

**证明。** 无限斜率时 (2) 的接触支撑在 $U_1$ 内。这些点的位移为 $O(h^{1/2})$，从 RightTiers (4) 及正向删除对 $\mathcal A_1$ 的估计可见。具体地，论文 II 的逐轮距离估计给 $D_eu=O(h^{1/2})$ 于 $E_{k-1}$，$\mathcal A_1$ 的连通图接两种法向的墙，在这些墙上 $R_a u=O(h)$。同样可用 [ReleaseLayers (3)](ReleaseLayers.md) 换物理坐标。这里对低阶运动只需这些投影，不假定位移没有中间幂。

所有正支持行都满足 $R v_1=0,\ R v_0+Q(v_1)=b$，其中 $b$ 是右墙和上墙标记。对 $M_1$ 用 (1) 的取等行，指 CrossedFaces 的式号。对右侧保持行直接展开。有限斜率时取 $v_1=0$ 也成立。沿链按 $a_e$ 除后累加，水平速度分别相消为 $0,-1$，得 (3) 前两式。无限斜率时归一应力的 $\sum l_e Q_e(v_1)=1$，由 CrossedFaces (4) 或 FaceWork (2)。$l_e\ge r_P/a_e$，最短链互不交，故有第三式。最后用 $\sum b_e^2\le2\sigma,\ a_e\ge1-\sigma$ 和 Cauchy。流量结论用 (1)，深度结论用 CrossedFaces (3) 和 RightTiers (4)。$\square$

## 3. 不能只在曲边上的局部空隙开启

设右斜率无限。取 [CrossedFaces](CrossedFaces.md) 的叠图和任一活动面 $P\in\mathcal B_r,\ r<k$。则
$$
     \exists\, x\notin U_r,\quad x\text{ 归属 }P,\quad
         v_k(x)\ne0,\qquad
      x\text{ 为起点某个非负自应力的正接触端点}.                  \tag{4}
$$
事实上 (4) 在该文取 $i=k$ 的左侧，给 $\mathcal A_k$ 上一条 $Q_e(v_k)>0$ 的边，它必有一个非零速度端点。$\mathcal A_k$ 恰是全部起点非负自应力的最大支持，不能在这里用实际体力平衡代替。由该文 (7)，每个末级活动面又都要有一条脱开的实际受力行，可用第 1 节第一份平衡计算所占损失。

在固定正孔下令 $\xi=x-1/2,\ w=(y-1/2)/\sqrt3$ 用单位方形坐标，$D=\max_K |w|,\ R=\max_K(|\xi|+|w|)$。按子列固定极限孔。令
$$
               Z=\{|w|\le D,\ |\xi|+|w|\le R\}.
$$
则**每个**活动面都含有归属它的首项运动站点，其到 $\mathbb R^2\setminus\operatorname{int}Z$ 的距离为 $o(1)$。确实，画 $\mathcal A_k$ 上的同时正自应力图，用 [FaceLines (1)](FaceLines.md) 及凸体收敛，$\operatorname{int}Z$ 的任意紧子集最终都在其中央开面内。由 (4) 即得。这允许每个网格都另选活动面。

特别地，取 $\partial K$ 上避开六个切点的任一紧弧。弧在 $\operatorname{int}Z$ 内，有固定正余量。若其充分小邻域内某站点有首项速度，则包含它的每个上述活动面直径都至少 $c m$（物理长度），而且在这一面的同一份首项损失中还要有距该弧至少 $c m$ 的运动站点。故只在这样的曲边附近若干直径 $o(m)$ 的分离小面内部运动，不可能解释无穷右斜率。没有要求这些小面有完整格标号。

**范围。** 若所有闭值最优者都不能通过有限斜率和无限斜率两类必要检验，该支撑点就是真跳。现在尚未排除有限斜率下折，也未排除穿过大面的多层开启。尤其 (3) 约束的是单点展开，不给出可沿 $E$ 积分的统一余项。在真跳处不能把右支给出的第二份平衡放到跳前较高的构型上。
