# 首层一个正孔区间内的上墙反力界

把 [EmptyColumns (4)](EmptyColumns.md) 的严格容量比较做完。这里没有小错配限制。在一个固定的正孔区间中，每个充分大的点数都有任意固定数量的第一层深窗，最初一段损失内，**每份**实际上墙力至多是体力常数加上水平反力除以网宽的常数倍。这排除了一个方向的反力失衡。所用的能量约 $1.32006$，与更早选用的 $1.29130$ 至 $1.29600$ 有区别。

## 1. 结论

用 [SeventhRadius (1)–(2)](SeventhRadius.md)。选一个固定非退化闭孔面积区间 $I$，要求
$$
           R_7\le R(b)\le R_7+10^{-10}\quad(b\in I).
$$
这由连续严格增加可行。取 $n,m,k$，$b_{mn}=1-\alpha n/m^2\in I$，$0<c_0\le mg\le C_0<\infty$。$\ell=m-Eg^2/2$，$t_m(E)=1/\ell$，$g=m-\alpha k$。对密墙水平的轴序，记实际归一化平衡体力为 $c_f\nabla_i S/n^2$，$c_f\ge0$，得分梯度在单位方形计。$B_x,B_y$ 分别取右墙、上墙合力。没有力偶。

**定理 1**　固定 $0<\nu<\xi<\kappa<1/9$。所有这些网格在 $n$ 充分大时各有一个开窗 $(s,t)$，
$$
 \begin{gathered}
 1.320<s<t<1.321,\quad t-s\asymp m^{-\xi},\\
 \mathfrak l(E)=\frac{F_n(1/m)-F_n(t_m(E))}{n},\qquad
 \mathfrak l(s)=\mathfrak l^+(s)=a\le C,\quad
                      \mathfrak l(t)>a+1 .
 \end{gathered}
$$
有固定 $0<z<1$ 使在 $s<E<t,\ \mathfrak l(E)\le a+z$ 上，**任一闭值全局最优者和任一上述平衡**都有
$$
          \boxed{\quad B_y\le C\left(c_f+\frac{B_x}m\right).\quad} \tag{1}
$$
包括 $c_f=0$ 的非负自应力。以 [AllClean 定理 2](AllClean.md) 方式取斜率支撑，$m^{r_0}\le q\le m^{r_1}$，$0<r_0<r_1<\kappa$，(1) 也在每个支撑点成立。若支撑处连续，则每个最优者有一份严格正的真实得分平衡满足
$$
                  B_x\asymp m q,\qquad B_y\le Cq .                \tag{2}
$$

**多窗推论。** 固定任意正整数 $r$，可先选 $c_0,C_0$ 使每个充分大的 $n$ 至少有 $r$ 个这样的网格，也可用 [NineGrids 定理 1](NineGrids.md) 的同范数序列及三元关系。不同网格的物理闭窗不交。记
$$
     \mathcal R_m=\{s<E<t:\ 0<\mathfrak l(E)-a<z,\ E\text{ 正则}\},
 \qquad Z(E)=\mathfrak l'(E)\quad(E\in\mathcal R_m).
$$
此处 $c_f=1$。$B_y^*$ 取全部最优者、允许轴序及真实得分平衡中 $B_y$ 的上确界。则对任意可测 $A_m\subset\mathcal R_m$，
$$
 \begin{split}
   \sum_m\int_{A_m} B_y^*\,dE
        &\le C \sum_m\left(|A_m|+\int_{A_m} Z\,dE\right),\\
   \sum_m\int_{\mathcal R_m\cap\{B_y^*>m^\nu\}}
                       \frac{B_y^*}{Z}\,Z\,dE
        &\le C\sum_m(z-H_{m,z}),\\
   \sum_m\int_{\mathcal R_m\cap\{B_x\le m^{1+\nu}
                       \ \text{对至少一份真实平衡}\}} Z\,dE
        &\le C n^{-(\xi-\nu)/2}.
 \end{split}                                                     \tag{3}
$$
$H_{m,z}$ 是各内跳的归一化损失区间与 $(0,z)$ 的交长之和，起始得分取左端严格右迹。若 $J(n)\le B$，则至少 $r-B$ 个窗在 $(0,z)$ 中除去总长度 $O(n^{-(\xi-\nu)/2})$ 的同一例外集后，各相对层同时由正则点取得，所有真实平衡有 $B_x>m^{1+\nu}$、$B_y\le C B_x/m$。这些结论不要求在 $n$ 上平均。

## 2. 原孔处的严格比较

写 $h=(7-\sqrt{13})/6,\ R=R(b),\ H=T-R,\ \rho(u)=(1+u^2)/(1-u+u^2)$。在所选带上 $A>.00255$。由 SeventhRadius §2 的方向差和径向导数上界
$$
    R-2D=\frac{B-A}{\alpha}
         \ge\frac{.072\cdot .00255^3}{1.8\cdot1.01\cdot\alpha}
         >7\cdot10^{-10}.
$$
实际上取斜向射线的径向增量，其最远端半径小于 $1.01 A$。因此有严格余量
$$
  \frac{1-2(R-2D)}{2H}
     <\rho(h-10^{-10})<\rho(h)=\frac74
     \le\frac1{2H}<\rho(h+10^{-8}).
$$
由 [SlitCapacity 定理 1、推论 2](SlitCapacity.md) 及单调性，
$$
 \boxed{\quad D_{\rm tab}\left(\frac{1-2(R-2D)}{2H}\right)
             < E_7-10^{-10}< E_7\le\Theta(R)<1.321 .\quad}         \tag{4}
$$
有理端点检验见 [seventh_radius.py](../certificates/seventh_radius.py)。这里严格性来自孔的四阶势差和整数表的已知精确点，两张一般表的极值形状均不需要知道。

## 3. 窗口和取极限的输入

为避免将未说明大小的“充分小”直接用于 $b_7$，列出所需输入的核对。可稍扩大 $I$，保持半径小于 $.0026$、$1.31<\Theta(R)<1.33$ 且 $2D<R<.0031$。以下能量范围统一取 $[1.30,1.34]$。只用同一点数，实际测量孔与 $b_{mn}$ 差 $O(m^{-3})$。

1. 用 SeventhRadius §4 的 [SlitTables](SlitTables.md) 及其带权表面界。用 $D_n(E)=(\mathcal B_n(m)-F_n(t_m(E)))/n$，令 $e$ 为 $D_n(E)\le m^{b_*}/2$ 的最大能量，$0<b_*<\min(1/4,(1-9\kappa)/2)$。与 [ThresholdMotion §2](ThresholdMotion.md) 相同，参照误差是 $O(1/m)$，门槛存在且 $e=\Theta(R(b_{mn}))+o(1)$，取闭值。能量区间都远离可行末端，因为 $b_{mn}$ 有固定正下界，一张稍大间距的三角网就足以取 $n$ 点。$F_n(1/m)$ 与参照差 $O(n)$。
2. [ConeRepair (2)](ConeRepair.md) 只用 [MovingSquares](MovingSquares.md)、[DeepRepair §§2–4](DeepRepair.md) 的实际整排输入和中带接头。按 ThresholdMotion §2 所列的外框，$.10$ 圆外操作和稍扩缓冲有充分空间，靠近孔使用凸性、固定紧带的法向导数下界及 $R>2D$ 的正余量。近墙反射行程至多 $2R+o(1)<.007$，$D<D_0<R/2$ 照取。近中心支撑点的法向角误差至多 $\arccos(.999/1.001)$，内接矩形仍可缩入。因而方块链、盘删除、整排比较与四段转向的输入不变。两系数修补中 $Q_l$ 下界只需 $E$ 正下界，$\widehat\sigma<g^2$，新能量 $(1-3\lambda)E>E-5\lambda$。前缀有 $100g\epsilon$ 的起伏及至少 $1/(200\epsilon^2)$ 次变化，接头扣宽小于 $g^2$，中带 $20g$ 的增量有余量。费用只用 $mg$ 有界和 $O(\epsilon^2)=o(\epsilon)$。**不使用** RowRepair 中含 $.51$ 的旧同系数缩放。
3. 对 [SameTransfer (1)](SameTransfer.md)，[MovingTest](MovingTest.md) 的移动半径比较把 $.00164$ 换为 $.00327$，仍有 $.85/\pi-2\cdot.00327>0$。该文的方块链、缺数比较、零缺数重排及 [NoBubbles](NoBubbles.md) 属于固定正外部余量的局部步骤。这里只用共同轴、权下界及投影中心与墙点的原比较，首项评分用 $1/m$ 参照网。对 [CollarScale](CollarScale.md) 仍取 $D+\omega<.03$，近顶弧有固定正曲率，两套齐次放缩、局部投影和卷积均在固定外框或近孔正法向余量区内。排接头只用 $\widehat\sigma\le g^2$，前缀及中带横步 $10g$ 竖差的严格余量仍在。其余缩放用 $4\gamma_1+\theta<1$ 和 $\theta>\kappa$，没有新的 $E$ 上界。故同点数、退让 $\Delta=m^{-\kappa}$ 的右迹比较有效。
4. 直接取 $W=5\cdot10^5m^{-\xi}$，$t=e+W$。第 2 项给 $\mathfrak l^+(e-W)\le C$。在 $[e-3W,e-2W]$ 取非跳点 $s$，使 $0\le\mathfrak l(s)-\mathfrak l^+(s-\Delta)\le C\Delta/W$，见 [AllClean (1)](AllClean.md)。若最优者有 $s\le E\le t,\ \mathfrak l(E)\le a+o(1)$，用第 3 项，任一固定孔外紧集有完整公共格标号，物理误差 $O_{\rm loc}(1/m)$，$d=O(1)$。支撑点用 AllClean §2，选择 $\kappa<\theta'<1/9,\ 2b_*<1-9\theta'$，第 2 项在 $e-5\cdot10^5m^{-\theta'}$ 的应用给有界上值，故也有相同的完整性。支撑均用物理得分，斜率与严格平衡公式只涉及沿边长的二阶接触择一。
5. 最后只用 [EmptyColumns §§2–4](EmptyColumns.md)，不使用其 §5 的小能量数值界。完整带竖功估计只用 $|w|>D$ 的固定余量、$\sigma=O(g^2)$ 及反例归一化。核对 [VerticalCone §§3–5](VerticalCone.md) 的局部极限时，当前 $d=O(1)$，故 [BoundaryStress §§2–6](../../paths/BoundaryStress.md) 直接适用其有界亏损论证，按中央紧子带作局部化。具体地，(6)–(8) 用的是带权表面界、负型及正法向导数，固定外部已经有完整标号。中央空缝来自这些计数及全局换点，截断水平位置测试使局部迹有界，不需全域 $B_x$ 一致有界。该文 (9) 的外环带覆盖使用同一余量处的剖分误差，(10)–(15) 的边界局部极限、有限换点及切向传播只需严格凸光滑边界、固定孔的正导数和共同晶向。六条开弧的中间方向均在 $|w|<D$，极限方向锥和逐截线的传播位置仅用 $q_{\rm tang}<D<R$。靠近两个水平孔尖的速度截断用 $g B_x=o(1)$，在反例序列上会有此条件。因此 EmptyColumns 的 (2)–(3) 仍成立。两张表只使用真实标号到完整带和固定正孔的 SlitTables 同侧比较。

## 4. 排除与求和

若 (1) 不能一致成立，可令 $z\downarrow0$，沿 $n\to\infty$ 取违例比值趋于无穷。支撑点情形同理。除以 $B_y>0$ 得 $B_y=1,\ c_f=o(1),\ B_x=o(m)$。取子列固定极限孔和 $mg$。由 §3 满足 EmptyColumns 的假设，故 $E_0\le D_{\rm tab}((1-2(R-2D))/(2H))$。但 $E_0=\Theta(R)$，与 (4) 矛盾。这给 (1)。精确斜率平衡有 $B_x+B_y=2m q/(ng^2)$，故 (2)。

对正则点，用
$$
   Z=\frac{ng^2}{2\ell}p,\qquad p=B_x+B_y-F_n(t_m(E))/n^2 .
$$
于是 $B_y^*\le C(1+Z)$，且在 $B_y^*>m^\nu$ 处 $B_y^*/Z\le C$。上确界有限且半代数，所有大于给定值的存在性检验均为有限维实闭域公式。若有一份 $B_x\le m^{1+\nu}$，则 $Z\le C m^\nu$。首 $z$ 单位的导数积分为 $z-H_{m,z}$，由单调半代数分解，右端闭值已过 $z$，左端用右迹。乘以窗宽及使用固定网格数上界即得 (3)。选网只用 [CommonLayers 引理 1](CommonLayers.md) 的算术部分，九窗变换中初始子带可取得任意窄，所需整数常数先固定。最后对无跳窗用换元和例外集并界得多窗推论。$\square$

**尚缺。** (1) 与 $B_x\asymp m B_y$ 相容，也允许水平反力更大。(3) 的右端仍可能由全体窗同时达到正量，不能用它推出哪一窗有跳。
