# 在同一个点数上保留得分，检出任一固定外部缺数

在 [WedgeTransfer](WedgeTransfer.md) 中，源孔周围留空，目标孔更大，因此需要改变点数。现在用 [CapTrace](CapTrace.md) 补回这圈格标号，用 [CollarScale](CollarScale.md) 控制积分，用 [ConeRepair](ConeRepair.md) 保持实际整排。整个离散问题只有一个点数。能量退让的代价可取 $m^{-\kappa}$，$0<\kappa<1/9$，适用于任意固定正错配紧带。

## 1. 单点数比较

固定 [WindowSum](WindowSum.md) 的充分小正孔面积紧带，允许先略微扩大。令
$$
   g=m-\alpha k,\qquad 0<c_0\le mg\le C_0,\qquad
   1.28\le E\le1.31,\qquad \sigma=E g^2/2,\qquad\ell=m-\sigma ,
$$
$\mathfrak l_n(E)=(F_n(1/m)-F_n(t_m(E)))/n$，上标 $+$ 为右迹。$S_\ell$ 计除以 $\ell$ 后的单位方形得分。

**定理 1**　设 $X\subset[0,\ell]^2$ 是任意 $n$ 点可行构型，分离至少一，$d\le D_0$。给定 $0<\kappa<1/9$。沿取出轴序、极限及有限个固定外部缺数组的子列，有
$$
 \boxed{\qquad
     \mathfrak l_n^+(E-m^{-\kappa})+\sum_D q_D L_*(z_D)
                \le \frac{F_n(1/m)-S_\ell(X)}n+o(1).
       \qquad}                                                     \tag{1}
$$
缺数组用 [MovingTest 定理 1](MovingTest.md) 的意义，可在墙和角。一般可行构型也在量词内。若第一项与右端实际亏损差为 $o(1)$，则任一固定孔外紧集有完整格匹配，物理误差 $O_{\rm loc}(1/m)$。

**严格方向。** 这里用较小的能量评价目标，比较的是其右迹。$m^{-\kappa}$ 可换为任意固定正倍的 $m^{-\kappa}$。该式并不比较同一间距处两个可行构型的优劣。

## 2. 取实际排到孔顶的固定邻域

选 $\kappa<\theta<1/9$，按 CollarScale 取 $\gamma_0,\gamma_1,\eta,\delta$，$m^{-\gamma_1}\le\delta\le m^{-\gamma_0}$，$\sqrt\delta=o(m^{-\theta})$。沿用该文所有坐标和 $a_*=D+\omega$。$\omega>0$ 固定充分小，最后才让它趋零。令
$$
  \lambda=m^{-\theta},\quad b=1-\lambda,\quad c=1-2\lambda,\quad
   \widehat\sigma=(1-3\lambda)\sigma,\quad
                    \widehat\ell=m-\widehat\sigma .
$$
每半用 $t=j/(2m)$ 从近墙向内计排时间，$T_0=1/(2\sqrt3)$。记归一化实际位移为 $(U,V)$，$V$ 向内，在上半为 $1-\sigma/g$ 减去向上位移分量。取下列排范围
$$
           \delta\le t\le T_0-a_*-(B+10)\delta ,                   \tag{2}
$$
其中 $B$ 是 CapTrace 读场平移常数。末排的卷积比较在相应半的 $|w'|=a_*+B\delta+O(1/m)$ 上进行。以下重查 [WedgeRows 引理 1](WedgeRows.md) 的前三项，不用该文的楔形高度上界或小错配常数。

在离孔有固定余量的 $|w|\ge D+\omega/3$ 带及所需镜像，取 [MovingSquares (1)](MovingSquares.md) 的固定小 $r$ 版及 $\eta$，有总半径 $O_\omega(m^\eta)$ 的盘，盘外 $|U|+|V|\le C_\omega$，投影负部和按 $g\sum|\Delta(U,V)|^2\le C_\omega$ 控制。镜像投影网和实际网均可用。记 $s_j=\max_i|U_{ij}|$。先填零，按 [RowIslands (6)–(7)](RowIslands.md) 得全带 $\sum s_j=O_\omega(m^{2\eta})$。长排在竖墙的符号正确，短排用两相邻长排。取 $b_0=\lceil m^{.26}\rceil$。触盘或 $s_j>m^{-.02}$ 的坏排及固定缓冲共 $O_\omega(m^{.023})$ 排，转点和端点用 $m^{-.22}$ 检验的坏排 $O_\omega(m^{.223})$，碰盘或负投影总损失超过 $m^{-.22}$ 的坏斜线也至多 $O_\omega(m^{.223})$。镜面附近定宽排可禁作转点。

按 WedgeRows 引理 1 的证明，删第一类坏排的 $30 b_0$ 邻域、时间带两头的 $30 b_0$ 排和不足 $30 b_0$ 的段，各端再内缩至多 $10 b_0$ 到通过端点检验、具有 $4 b_0$ 缓冲的长排。得 $O_\omega(m^{.024})$ 段，删 $O_\omega(m^{.284})=o(m\delta)$ 排。各段长度至少 $9 b_0$。两段接口列半步指标差至多二时，后一首排 $V$ 不低于前一末排 $V$ 减 $C_\omega m^{-.22}$。第一段首排有 $V\ge-C_\omega m^{-.22}$，用同水平镜像的比较。确实排距减横指标距至少 $10 b_0$，RowIslands §3 的四段路径各转点及两条中间线单值概率为 $O(1/b_0)$，上列三个计数足够。通过水平镜面时不在其定宽邻域转向，投影至竖墙不改变竖移。

这里还需一个不带 $m^{2\eta}$ 的估计：
$$
      \sum_{\rm retained}s_j\le C_\omega,\qquad
          \sum_{\rm retained\ horizontal}|\Delta V|^2\le C_\omega m.
                                                                    \tag{3}
$$
第二项由盘外平方界。对第一项，完整长排按水平负变差求和为 $O_\omega(1)$。对各段用 [EvenRoutes (5)–(6)](EvenRoutes.md) 的有符号短排估计。三个固定列 $0,1,m$ 的相邻长排高度增量，在段内相消，跨段用刚证的同列比较，合计各有上界 $O_\omega(1+m^{.024-.22})$。斜步及横步投影误差仍为 $O_\omega(1)$。这给 (3)。

对每一半原末排 $J$ 的每一列 $x$，若 $|x'-x|\le2/m$，$|w'|=a_*+B\delta+O(1/m)$，则
$$
              V_J(x)\le \overline V_0(x',w')+o(\lambda),           \tag{4}
$$
$\overline V_0$ 是 CollarScale 第 3 节的 $V_0$ 按源端向内约定改写。核中子网顶点向内时间多 $[8\delta,12\delta]$，横距至多 $2\delta$。用竖镜延拓，删转点检验坏排的 $5b_0$ 邻域及移动盘填零影响的排，余下用四段路径即可比较。插值中删掉的顶点值有界，总权重至多
$$
        C_\omega\frac{m^{.484}+m^\eta/\delta}{m\delta}
                   =o(\lambda)
$$
因为 $.484+\gamma_1+\theta<1$，$\eta+2\gamma_1+\theta<1$。这里先用固定余量的盘内填零，再额外填移动盘，卷积中读到的端点均使用相同的标号。这样得到 (4)。

## 3. 外带、前缀和两个接头

用 [ConeRepair 引理 2、3](ConeRepair.md)，$\epsilon=\lambda/10^5$，该文 (4) 的 $\gamma$ 取 $\theta$ 与 $1/9$ 之间的任意值，$p=.15$，$.52<q<.55$ 内留固定子区间作其 (11) 的选择。段数指数 $\zeta=.024$。式 (3)、各段长度、端点和接口误差和 $O_\omega(m^{.024-.22})=o(\epsilon)$ 正是输入。故再删 $O_\omega(m^{.70})=o(m\delta)$ 排后，在每一段可用其 (8)
$$
         (cgU+v_{ji},\ g[cV+\lambda P_{ji}]+s_j^*)
$$
作横移、向内竖移，段间只需一条新短排。$P$ 是本段向内祖先高度最大值，$0\le P-V\le C_\omega m^{-q}$。全部排平移增量与外接头预留量之和为 $o(\lambda g)$，接口允许外邻排的横移模至多 $\widehat\sigma$。新首排仍有 $V\ge-o(\lambda)$，新末排仍有 (4)，由该文 (6) 沿同列传递。两系数修正后的末排相对 $b g V+s_j^*$ 的竖移误差为 $o(\lambda g)$。

目标格奇偶性按 $F_n(1/m)$ 的一套闭值最优者选，轴序可先对齐。新末排选最靠近 $|w|=a_*$ 的目标长排。因为从首排到末排共占两倍保留长排数减一的排数，由 (2) 每半需补
$$
                 P_{\rm pre}=(2(B+11)+o(1))m\delta
$$
排的前缀，奇偶取整只花固定排。按 [RowRepair §4](RowRepair.md) 的二值前缀，用小参数 $\delta'=P_{\rm pre}/(30m)$，竖移上界 $100g\sqrt{\delta'}+2P_{\rm pre}\widehat\sigma=o(\lambda g)$，横移在 $[-\widehat\sigma,0]$。故可用 $o(\lambda g)$ 的非负首排平移接合。至末排含全部预留仍只需 $o(\lambda g)$。

在中带 $|w|<a_*+O(1/m)$ 两末排之间，取 [CapTrace](CapTrace.md) 的全部 $K^-$ 外标号，先施加向右、向上的位移
$$
                      b g W^c+(0,\lambda g/2).                    \tag{5}
$$
邻步投影非负。接头附近横移为零，读数为 $v(x,w+\operatorname{sgn}(w)B\delta)$。由 (4) 与 CollarScale (5)，下端接头用向上高度有 $\lambda g/2-o(\lambda g)$ 的余量。上端从新上墙向内比较，超过 $bg(1-\sigma/g-V_0)$ 的量至少为
$$
        g-\widehat\sigma-\lambda g/2-b(g-\sigma)-o(\lambda g)
                   =\lambda g/2-o(\lambda g).
$$
这两式都在扣除末排的 $o(\lambda g)$ 预留后仍有余量。

## 4. 中带扣宽

这里不能在改值区域直接用平滑场的邻差估计。我们在有横向缺口时直接把两侧各贴到一面墙，只在无缺口的可能区域用竖向阶梯扣宽。

写 $t_0=D-10\delta,\ L_2=D+2\omega,\ q_0=D-\omega$，$\xi=x-1/2$。取
$$
 \begin{aligned}
 J&=-\operatorname{sgn}(w)\,
         \mathbf1_{\{|w|\ge q_0,\ |\xi|\le L_2-|w|\}},\\
 A'&=\begin{cases}
        \mathbf1_{\{\xi\ge0\}},& |w|<t_0,\\
        \mathbf1_{\{\xi\ge-(L_2-|w|)\}},& |w|\ge t_0 ,
      \end{cases}\\
 N(w)&=\mathbf1_{\{w>-t_0\}}+\mathbf1_{\{w\ge t_0\}} .
 \end{aligned}
$$
给 (5) 再加
$$
                 \big(-\widehat\sigma A',\
                    10 g J+2\widehat\sigma N(w)\big).              \tag{6}
$$
$J$ 在所有向上斜步上不减。确实，上半的半宽以斜步速度收缩，下半以同速扩大。在 $|w|=q_0$ 换式处，半宽 $3\omega$ 的整段及其定宽格邻域在 $K^-$ 内，由顶弧高 $\ge D-O(\omega^2)$，先选小 $\omega$ 再令 $\delta\to0$。若两端均在 $|w|<t_0$，中线两侧有 $\gtrsim\sqrt\delta$ 的缺口，$A'$ 不变。两端均在 $|w|\ge t_0$ 时，半宽 $\ge\omega-O(1/m)$，斜步的 $A'$ 改变则 $J$ 增加。跨 $t_0$ 或 $-t_0$ 时由 $N$ 增加支付横向改变。故每个斜步投影非负。

横步上 $A'$ 不变时横距至少一。改变时必有 $|w|\ge t_0$、$|\Delta J|=1$，整行基准均读平移后的标量场，竖移的归一化邻差为 $O_\omega(1/(m\delta^3))=o(1)$。新横距至少 $1-\widehat\sigma$，竖距至少 $(10-o(1))g$，满足单位分离。中带两竖墙横移为零与 $-\widehat\sigma$，其余标号的格余量至少半格。式 (6) 在接头的 $10gJ$ 只增加向内余量，$2\widehat\sigma N$ 至多用掉 $o(\lambda g)$，横移符合预留条件。全网位移 $O_\omega(g\delta^{-2})=o(1)$，非邻步原距至少 $\sqrt3$，其他墙也都有余量。至此每对标号均已检查。

## 5. 回到真实得分

记全网以 $g$ 为单位的向右、向上位移为 $Z$。在 $|w|\ge a_*$，有 $\int |Z-\Phi|=o_\omega(1)$。理由同 WedgeRows 引理 2 末段，固定余量带用 [BulkComparison §2](BulkComparison.md) 的强 $L^1$ 紧性，盘内填零，边界小带用有界性。复制的基本胞只作 $O_\omega(\delta)$ 的单射竖平移，先用连续函数逼近即可。各次删排、缝合和前缀共 $O_\omega(m\delta)$ 排，ConeRepair (9) 的横修正除以 $g$ 为 $o(1)$，其余位移修正也为 $o(1)$。上半更换参照墙只差 $O(g)$ 的归一化位移。卷积沿同一子列有同一强极限。

中带用 CollarScale (2)，(5)–(6) 中除 $10gJ$ 外的修正与缩放只改动 $o_\omega(1)$ 的位移积分。$J$ 的支撑高、宽均为 $O(\omega)$，划格取整影响 $o_\omega(1)$。以 CollarScale 的 $K_\circ,K',L_\circ,L'$ 记目标孔及辅助孔，合并得
$$
 \left|\int_{Q\setminus K_\circ}\nabla L_\circ\cdot(W_0-Z)
       -\int_{Q\setminus K'}\nabla L'\cdot(W_0-\Phi)\right|
                             \le C\omega^2+o_\omega(1).
$$
$C$ 与 $\omega$ 无关，$W_0$ 有界且两孔及势差趋近。全网 $m^{-2}\sum|Z_P|=O_\omega(1)$，包含额外保留的孔内格位。在 $K_\circ$ 外及向内至少 $c m\delta$ 的物理厚度内有所有标号，因 $K^-$ 是按源孔侵蚀 $\delta$，$K_\circ$ 和源孔只差 $O(m^{-3})$，坐标改写只差 $O(m^{-2})$。故 [MovingTest 定理 2](MovingTest.md) 在目标点数 **$n$** 上适用，接回取自 $F_n(1/m)$ 的孔边部分。该定理的目标端证明不涉及另一个点数。新能量 $(1-3\lambda)E>E-m^{-\kappa}$，所以能比较严格右迹。再用 CollarScale (1)，得所求 (1) 加 $C'\omega^2+o_\omega(1)$。沿已固定缺数组的子列可为任意小的固定 $\omega$ 再取子列，故令 $\omega\downarrow0$ 得 (1)。

若实际亏损与 (1) 第一项趋近，则任何固定外部正缺数均不可能。由 [BoundedScore §§4、6](BoundedScore.md) 的零缺数组重排及 [NoBubbles](NoBubbles.md)，与 WedgeTransfer §3 末段相同，得完整匹配及物理 $O_{\rm loc}(1/m)$ 误差。$\square$

**边界检查。** 用 (1) 消去缺数时必须另有该能量偏移上的损失小的理由。若一单位损失已经挤在比 $m^{-\kappa}$ 窄得多的区间，单凭 (1) 不能在整段上消去缺数。$\theta>\kappa$ 用在严格右迹，$\gamma_0>2\theta$ 用在前缀，$4\gamma_1+\theta<1$ 用在卷积修正。没有一步把 $mg$ 限制到 $.51$。

[cap_trace.py](../certificates/cap_trace.py) 对不同奇偶性做倒推、斜步和阶梯的有限整格核对，另以有理数检验接近 $1/9$ 时的尺度。核对中确有 $A'$ 改变而 $J$ 不变的跨界斜步，所以这里保留 $N(w)$。这些检查不替代抽子列和几何估计。
