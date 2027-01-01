# 按实际缺陷密度选孔边带

[OpeningRates](OpeningRates.md) 先定一条很薄的宏观带，再在带中使用长度有固定上界的任意点对。若要把**当前的间隙总量**也算进去，即使这条带很薄，固定带宽仍然太贵。这里给出一个随位置变化的带宽。带内允许用那些点对，带外用真实胞元的压力。见 [CellWork](CellWork.md)、[SparseOpenings](SparseOpenings.md)。

## 1. 尺度、孔及速度

在物理方形 $Q=[0,\ell]^2$ 上，$m\asymp\ell\to\infty$。取固定充分小的正孔面积紧带 $0<b_1\le 1-a\le b_2$，$a=\alpha n/\ell^2,\ \alpha=\sqrt3/2$。$X_i$ 是闭值或严格右迹的全局最优者在物理箱内的位置，$x_i=X_i/\ell$。以下沿用 [WeightedKorn §§1–2](WeightedKorn.md) 及 [OuterResonance §1](../../paths/OuterResonance.md)，但允许
$$
   d=1+\left(\frac{\mathcal B_n(\ell)-S(x)}n\right)_+=o(m^2).
$$
这里 $S(x)$ 是单位箱得分。可先给任何趋零上界 $d/m^2\le e_m$，再令 $m$ 充分大。下文的固定常数不依赖 $e_m$。写
$$
 \begin{split}
 U(z)&=n^{-1}\sum_i |z-x_i|,\qquad \sigma_*=\min_i U(x_i),\\
 u(X)&=\ell\big(U(X/\ell)-\sigma_*+2/n\big),\qquad
 K=\{X\in Q:u(X)\le0\},\\
 F_i&=n^{-1}\sum_{j\ne i}(X_i-X_j)/|X_i-X_j|,\qquad
 r(X)=1+\operatorname{dist}(X,K),\quad r_i=r(X_i).
 \end{split}
$$
给任意物理速度 $v_i$，设
$$
 \begin{gathered}
 d_{ij}=|X_j-X_i|,\qquad r_{ij}=r_i+r_j,\qquad
 D_{ij}=(X_j-X_i)\cdot(v_j-v_i)/d_{ij},\\
 V=\sum_i|v_i|,\qquad A=\sum_{d_{ij}\le100} r_{ij}|D_{ij}|,\qquad N=V+A .
 \end{gathered}                                                     \tag{1}
$$
点对只算一次。$d$ 为亏损参数，$d_{ij}$ 为物理长度。

**引理 1。** $K$ 是凸体，在中心半径 $.11\ell$ 的盘内，所有站点严格在孔外，$Q\setminus K$ 有半径二的站点覆盖。设 $K_a^0$ 为单位箱连续孔。则
$$
 \begin{split}
 d_{\rm H}(K,\ell K_a^0)&\le C\sqrt d,\qquad
 c\operatorname{dist}(X,K)\le u(X)\le\operatorname{dist}(X,K)\quad(X\notin K),\\
 \sup_{X\in Q,\,p\in\partial u(X)}|p-\nabla V_a(X/\ell)|&=o(1).
 \end{split}                                                       \tag{2}
$$
$\partial u$ 用全平面经验势的凸次微分。若 $X\notin K$，$n_X$ 是从最近孔点向外的单位方向，则 $\operatorname{dist}(X,K)=o(m)$ 时，$p$ 与 $n_X$ 的夹角为 $o(1)$，$|p|\ge c$。在站点可取 $p=F_i$。

**证明。** WeightedKorn (5) 的推导只须 $d/n=o(1)$。具体地，负能量、负势和表面缺陷三项给
$$
 -\mathcal E(\mu-\rho_a\,dx)\le Cd/n,\quad
 \sum_i(\tau_a-V_a(x_i))_+\le Cd,\quad \mathcal D\le Cd .
$$
概率 $\mu$ 为当前经验分布。能量配对和减均值给 $\|U-V_a\|_\infty\le C(\sqrt d/m+d/n)\le C'\sqrt d/m$。在右迹处可在缩放后取收敛子列，表面项也可直接用于极限点集。$U(z)>\sigma_*+\sqrt2/n$ 的点离站点至多 $1/\ell$，由替换最小势点，右迹用严格余量。若 $\tau_a-\sigma_*\gg\sqrt d/m$，取两者差与小固定数的较小者 $h$，则 $\tau_a-h/2<V_a<\tau_a-h/4$ 所需的覆盖点使负势和至少为 $c n h^2$，矛盾。反向由所有站点在 $V_a\ge\sigma_*-C\sqrt d/m$ 及半径 $1/(\sqrt3\ell)$ 截断胞元的面积下界 $\alpha/\ell^2$ 得 $\sigma_*\le\tau_a+C'\sqrt d/m$，允许墙外面积 $O(1/\ell)$。这给 Hausdorff 界。中心有固定正的单位势余量。沿中心射线再走单位长度 $O(1/n)$ 即可从孔边附近达到严格覆盖门槛，因此物理覆盖半径可取二。

任取参数收敛的子列。经验与连续概率的弱极限相同，由严格负型和第一项即可。去掉以基点为心的半径 $s$ 小盘，梯度核在其外一致可连续截断，盘内两种质量合计 $O((s+1/m)^2)$。先取极限再令 $s$ 趋零，得到 (2) 末式，包括在站点的单位盘除以 $n$ 的不确定性。孔边无站点，梯度有正下界，外法向与梯度同向。这用到了固定正孔紧带的正法向导数，见 [WeightedSurface §1](../../paths/WeightedSurface.md)。由凸性、Lipschitz 界及沿最近点法线的比较即得其余断言。$\square$

## 2. 例外站点与带宽

取任一站点子集 $\mathcal B$，只要求
$$
                         \sum_{i\in\mathcal B} r_i\le C_* m d .    \tag{3}
$$
给定 $0<\lambda<1$ 和充分大的 $B$。带宽函数 $f$ 取在全箱上，满足
$$
      f\ge B\sqrt d,\qquad \operatorname{Lip}(f)\le\lambda,\qquad
      \max f=o(m),\qquad f_i=f(X_i).
$$

**引理 2。** 对任意固定 $\zeta>0$ 可选上述 $f$ 使
$$
 \begin{split}
   \sum_{r_i\le H f_i}r_i&\le C_H m d\quad\text{对每个固定 } H\ge1,\\
   \sum_{\substack{i\in\mathcal B\\u(X_i)\ge f_i/2}} |v_i|
                               &\le\zeta N\quad\text{对所有速度同时成立}.
 \end{split}                                                       \tag{4}
$$
$C_H$ 可依赖 $C_*,B,\zeta,\lambda$。后面只用它估计间隙量，不用于吸收速度误差。

**证明。** 先说明一个局部估计。在站点 $X_i$ 取 $h=\theta r_i$，$\theta>0$ 足够小，$h\ge1000$。对 $B(X_i,h)\cap Q$ 有一个刚体速度 $T$，令 $J_i$ 为 $B(X_i,40h)$ 中两端都在内且 $d_{pq}\le100$ 的 $|D_{pq}|$ 之和，则
$$
 \begin{aligned}
   \sum_{X_j\in B(X_i,h)} |v_j-T(X_j)|&\le C h J_i,\\
   \sup_{B(X_i,h)}|T|
     &\le C h^{-2}\left(\sum_{X_j\in B(X_i,h)}|v_j|+h J_i\right).
 \end{aligned}                                                     \tag{5}
$$
这是 [AnnularPairs §3](AnnularPairs.md) 的同尺度拟合，允许碰墙。用 [WeightedKorn §4](WeightedKorn.md) 的局部三点及光滑权，可在截箱的四倍球上得到场，其对称梯度的积分至多 $C J_i$。该域凸，包含半径与 $h$ 可比的小盘，用三个分散锚点及线段双积分给出 $L^1$ 拟合，常数不随截箱变化。回到离散点用半径 $1/4$ 小球与箱的交集，至少有四分之一盘。第二式也可直接由 $B(X_i,h)\cap Q$ 内三个分散小盘中各有 $\gtrsim h^2$ 个站点，比较三个点的值。小 $\theta$ 保证扩大球远离孔。

在 $\mathcal B$ 中只考察 $\theta r_i\ge1000$ 的点，写 $h_i=\theta r_i$。若 $B(X_i,h_i)$ 中至少有 $\gamma h_i^2$ 个 $\mathcal B$ 点，称其为高密度点，其余为低密度点。对低密度点按半径递减贪心取不交的 $B(X_i,h_i/10)$，则所取 $B(X_i,h_i)$ 覆盖全部低密度点。扩大到 $40 h_i$ 仍有绝对有界重数，由 $r$ 的 Lipschitz 性，碰到的半径可比。在每个所取球中用 (5)，只算其中的低密度点，合计至多
$$
               C(\theta A+\gamma V).
$$
其中 $h_i J_i$ 用 $r_{pq}\gtrsim h_i/\theta$ 控制。先定 $\theta,\gamma$ 使此式至多 $\zeta N$。

取
$$
 f(X)=\max\left\{ B\sqrt d,\ \max_{i\text{ 为高密度点}}
                                 (4r_i-\lambda |X-X_i|)\right\}
$$
并要求 $B>3000/\theta$。当 $u(X_i)\ge f_i/2$ 时必有 $\theta r_i\ge1000$，而高密度点不可能满足，因为 $u(X_i)\le r_i$。这给第二式。对高密度点另按半径递减选不交的 $B(X_i,h_i)$。它们满足
$$
          \sum_{\rm 选中} r_i^3
                  \le C(\gamma\theta^2)^{-1}\sum_{j\in\mathcal B}r_j .
$$
每个未选中的高密度点碰到先选的较大球，故所有锥的正支撑被所取中心的半径 $10 r_i/\lambda$ 球覆盖。其中站点的权之和至多 $C_\lambda\sum_{\rm 选中}r_i^3$。也有 $\max f\le B\sqrt d+C(md)^{1/3}=o(m)$。余下只需计算 $r_i\le HB\sqrt d$，由凸孔周长 $O(m)$、分离性和外平行带面积，该部分权至多 $C_{H,B}m d$。$\square$

## 3. 随带宽改变终点的单侧读数

记 $u_i=u(X_i)$，取 $C_2$ 足够大，单由 (2) 确定，使 $u_i\le 5 f_i$ 推出 $r_i\le C_2 f_i$。任给充分大的固定 $L,T$，要求 $B$ 充分大于 $L$，$\lambda$ 充分小于 $(T+C_2)^{-1}$。置
$$
 \begin{split}
 {\cal I}&=\{ij:\ d_{ij}\le200L,\quad
      r_i\le H f_i\ \text{或}\ r_j\le H f_j\},\qquad H=20(C_2+T),\\
 P_{\rm in}&=\sum_{\cal I}r_{ij}(D_{ij})_+,\qquad
 A_{\rm out}=\sum_{\substack{d_{ij}\le100\\
           u_i\ge 5 f_i/2,\ u_j\ge 5 f_j/2}}r_{ij}|D_{ij}|.
 \end{split}
$$

**引理 3。** 对上述 $f$ 有
$$
 \begin{aligned}
 \sum_{\cal I} r_{ij}(d_{ij}-1)&\le C' m d,\\
 A&\le A_{\rm out}+C(P_{\rm in}+V),\\
 \sum_i\beta_i(-F_i\cdot v_i+c|v_i|)
       &\le C P_{\rm in}+C(L^{-1}+T^{-1}) N
       \qquad(0\le\beta_i\le1,\ \beta_i=0\text{ 于 }u_i>4f_i).
 \end{aligned}                                                       \tag{6}
$$
只有首式的 $C'$ 允许随 $L,T,\lambda,B,\zeta,C_*$ 改变。

**证明。** 首式用 (4) 首行和固定重数。第二式用 [AnnularPairs §2](AnnularPairs.md) 的着色胞元证明，目标为 $A-A_{\rm out}$ 所涉点对。在该文 (5) 取截断
$$
             a(X)=\min((r(X)-10^4)_+,(4 C_2 f(X)-r(X))_+).
$$
其 Lipschitz 常数至多二，正支撑离墙有固定宏观余量，离孔大于 $9000$。目标两端 $r>2\cdot10^4$ 时 $a\ge c r$，因为一端 $r\le C_2 f$ 且 $B$ 充分大。其余用 $CV$。所有付费面所对点距至多 $1020$，在 $\mathcal I$ 中。各色数、面权差和邻点数的上界均与参数选择无关。

末式使用 [AnnularPairs §4](AnnularPairs.md) 的 $48$ 个方向、重心读数和该文 (8)。令 $n_i=n_{X_i}$，只用 $e\cdot n_i\ge .8$ 的方向。由 (2) 与 $\max f=o(m)$，这些方向的正锥包含 $B(F_i,c)$，所需系数和有统一上界。对每个满足 $r_i\le C_2 f_i$ 的起点，走首步 $100L$ 及随后长度 $L$ 的 $J_i$ 步，终点步数在
$$
                        T f_i/L\le J_i\le 2T f_i/L
$$
的整数中平均。支撑半平面保证第 $k$ 个中心 $z_{ik}=X_i+(100+k)L e$ 到孔距离至少 $.8(100+k)L$。它及半径 $30L$ 内的位置与起点的距离至多 $3T f_i$，处处有 $f\in[f_i/2,2f_i]$，远离墙。所用点对在 $\mathcal I$ 中。

为核对求和，对每个中心在半径十内取重心恰为该中心的凸组合，首起点直接读 $v_i$。串起沿 $e$ 读数的差来上界 $(-e\cdot v_i)_+$。每步的正项至多是两端对应点对的 $(D_{pq})_+$ 按乘积系数之和。对任意刚体速度 $U_0$，另付两端的 $|v_p-U_0(X_p)|$ 加权和乘 $C/L$，因为刚体部分由重心条件精确消去。首步取零刚体，费用至多 $CV/L$。此后每个 $k$ 按出发中心所在边长 $L$ 的块，用 AnnularPairs (3) 的同一刚体，扩大块重数有界。固定 $k$ 是同一平移，首末读数重数都有界。出现的点对满足 $r_{pq}\gtrsim (100+k)L$，故正项合计至多 $C P_{\rm in}$，拟合误差合计至多 $CA/L$。终步的随机选择只会减小这些非负项的使用次数。

若 $v_j$ 被读作终点，$f_i$ 与 $f_j$ 可比，且 $|X_j-X_i-(100+J_i)L e|\le10$。对两次终点读数 $J'>J$，由较早位置（步数 $J'$ 对应的起点）的外支撑法向得
$$
                   .8(J'-J)L\le 2 C_2 f_j+20 .
$$
故每个 $j$ 至多对应 $C f_j/L$ 个不同步数，每个步数有界次重叠，系数至多 $C L/(T f_j)$。终点费用合计至多 $CV/T$。有限方向求和即得。$\square$

## 4. 外部的刚体及墙迹

考虑墙标记 $w=(i,\Gamma)$，$X_i$ 距该墙至多 $1100$，每点每面墙至多一个标记，外法向为 $\nu_w$。给标记系数 $0\le q_w\le C m$，要求在左墙两个相距至少 $\ell/3$ 的固定比例小段和下墙一个固定比例小段上，按垂足计的系数和分别 $\ge c m^2$。写 $B_q=\sum_w q_w|\nu_w\cdot v_i|$。

**引理 4。** 若 $\lambda$ 足够小且 $B$ 足够大，则
$$
 \begin{gathered}
 V\le C\left(A_{\rm out}+B_q+\sum_{u_i\le3 f_i}|v_i|\right),\\
               m\sum_{\operatorname{dist}(X_i,\partial Q)\le1100}|v_i|
                                                \le C N .         \tag{7}
 \end{gathered}
$$
常数只依赖孔带、尺度比较与墙系数的上下界。这里不要求变带宽的内边界为凸曲线。

**证明。** 令 $\Omega=\{X\in Q:u(X)>11 f(X)/4\}$。对它使用 [WeightedKorn §3](WeightedKorn.md) 的共同刚体证明，右端用到原孔的距离。需核对从 $X\in\Omega$ 到外部圆盘群的线段全在 $\Omega$ 内。设最近孔点为 $p$。以箱中心半径 $.32\ell$ 的圆上有限个足够密的中心、半径 $.02\ell$ 取圆盘，沿 $n_X$ 选盘。盘内 $Y$ 均有 $(Y-p)\cdot n_X\ge .16\ell$。于是 $Z=(1-t)X+tY$ 满足
$$
 \operatorname{dist}(Z,K)\ge(1-t)\operatorname{dist}(X,K)+.16t\ell .
$$
若 $X$ 离孔至少固定的 $\delta\ell$，用 (2) 和 $\max f=o(m)$ 即可。取 $\delta$ 足够小，离孔更近时所有 $p_X\in\partial u(X)$ 均有 $p_X\cdot(Y-X)\ge c\ell$，由 (2) 和法向连续性的统一估计得到。故 $u(Z)\ge u(X)+ct\ell$，而 $f(Z)\le f(X)+\sqrt2\lambda t\ell$，这证明所需结论。双积分中 $t\le1/2$ 的部分仍只用 $t\le\operatorname{dist}(Z,K)/(.16\ell)$，所以对光滑场 $w$ 有
$$
             \inf_{U_0}\int_\Omega |w-U_0|
                     \le C\int_\Omega \operatorname{dist}(X,K)
                                                |\operatorname{sym}\nabla w|.
$$

取 WeightedKorn §4 的局部刚体加权场。$\Omega$ 中所需的所有局部点对都在 $A_{\rm out}$ 内，因为 $f\ge B$ 和 $u,f$ 的 Lipschitz 界留下固定缓冲。用 [WallCalibration §4 (8)–(10)](WallCalibration.md) 的小球及墙段估计，得一个刚体速度 $U_0$ 满足
$$
   \sum_{u_i\ge3f_i}|v_i-U_0(X_i)|
       +m\sum_{\operatorname{dist}(X_i,\partial Q)\le1100}
                         |v_i-U_0(X_i)|\le C A_{\rm out}.          \tag{8}
$$
对第二和说明固定宽度的处理。沿两方向从墙向内平均到 $.03\ell$ 至 $.05\ell$，积分对称梯度，给 $w-U_0$ 的墙迹 $L^1$ 界 $C A_{\rm out}/m$。对每个站点的垂足取长 $1/4$ 的墙段。在段附近用局部刚体估计，离墙较远的点沿长至多 $1100$ 的法线每三单位取一个中心，按半径二覆盖取站点，相邻距离至多七。逐次用 WeightedKorn (9) 比较刚体，允许固定倍数外推。刚体在一条固定长线段上的平均模控制在固定距离内的模。所有这些段、链及其固定邻域的重数均有固定上界，得 (8)。

由 $u_i\ge 3f_i$ 的外部含三个宏观圆盘，覆盖和分离给 $\sup_Q |U_0|\le C(V+A_{\rm out})/m^2$。代回 (8) 得 (7) 第二式。另在三个给定墙段各按 $q_w$ 平均一次，得到三个标记，其 $|\nu_w\cdot U_0(X_i)|$ 均至多 $C(A_{\rm out}+B_q)/m^2$。左墙两值控制水平平移与转速乘 $\ell$，下墙一值再控制竖直平移。故 $\sup_Q |U_0|\le C(A_{\rm out}+B_q)/m^2$，给 (7) 第一式。$\square$
