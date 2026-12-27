# 一阶经验测度和表面项的导数

本篇和 [FreeMass](FreeMass.md) 只要求有界亏损。固定正面积空洞是必要的使用条件之一。与 [BulkComparison](BulkComparison.md) 不同，不在这里令压缩参数趋零。我们求的是所有实际最优者共有的宏观势的一阶项。

## 1. 记号和结论

令 $m,k$ 为正整数，$\ell\to\infty$，$|m-\ell|+|\alpha k-\ell|=O(1/\ell)$，$s=\sqrt3,\ \alpha=s/2$，$a=\alpha n/\ell^2\to a_*\in(1-\delta,1)$，$\delta$ 充分小。给定 $t=1/\ell$ 处的闭约束或严格右迹全局最优者 $X$，假设 $d=O(1)$，参见 [UniformWindows](UniformWindows.md)。选定三角格轴，水平墙为密墙。物理位置记 $p$，单位位置记 $z=p/\ell$。写
$$
       \mu=\frac1n\sum_{z\in X}\delta_z,\qquad
       U=V_\mu,\qquad V_\nu(x)=\int |x-z|\,d\nu(z).
$$
$V_a=V_{\rho_a}$ 为连续最优势，$H_a=\{V_a>\tau_a\}\cap Q,\ \rho_a=\mathbf1_{H_a}/a$，$K_a=Q\setminus H_a$ 为闭孔。取 $Q=[0,1]^2$。$B_a$ 为任一边上的 $V_a-\tau_a$ 弧长积分。在极限孔边 $\Gamma=\partial K_{a_*}$ 写 $A=|\nabla V_{a_*}|>0$，$dS$ 为弧长。墙测度记作
$$
 D_W=\tfrac12( ds_{y=0}+ds_{y=1})
                 +\tfrac1{2s}(ds_{x=0}+ds_{x=1}).
$$

**定理 1**　对每个 $C^2$ 测试函数，且势在 $Q$ 上一致，有
$$
  \ell(\mu-\rho_a\,dz)\longrightarrow \nu,\qquad
  \ell(U-V_a)\longrightarrow b=V_\nu,                              \tag{1}
$$
其中总质量为零的极限满足
$$
       a_*\nu=\alpha D_W-h\,dS,\qquad
             h=\frac{\lambda-b}{A},\qquad
       \lambda=\frac{\alpha}{a_*}(1+1/s)
                            (B_{a_*}+a_* B'_{a_*}).                \tag{2}
$$
这个 $h$ 正是 [BoundaryStress (12)](../../paths/BoundaryStress.md) 的微观平衡阈值。式 (1) 第一项说的是光滑测试，未声称左边原子测度的总变差有界。对称操作可交换两种墙，$\lambda$ 不变。

## 2. 边界分布

沿子列用 BoundaryStress (6)–(8) 的带权缺陷估计及势的紧性，得到一致极限 $b$。再用该文第 4 节给联合局部律和一个共同的有限 $\lambda$，暂不知道它的值。局部原法向坐标 $x$ 是相对 $\ell\partial K_a$ 的物理有向距离，朝向高势为正。其有限窗口中，换成 $x-h$ 后满足 FreeMass 第 1 项。

说明 [RegisteredEdge](RegisteredEdge.md) 在此处的参数范围。只用该文第 1 节和第 2 节的截面选择。其输入是带权三角形、补点和内侧原点的 (1)，以及一个固定正深度比例处的同相位 $L^2$ 界。前者来自 BoundaryStress。后者由 [BandWork 第 6 节](../../paths/BandWork.md) 证明开头的框架比较，在任一固定外部紧集上得到。两周期改到 $2m,2\alpha k$ 时，长度误差是 $O(1/\ell)$，故无需 $m-\ell$ 的符号或更强精度。这里不引用 BandWork 第 1 节的压缩假设或该文的功结论。实际点与同一奇偶类参照格在外部紧集上，除有界点和标号外有总物理平方误差 $O(1)$ 的部分匹配。用同一剖分在内管上做相位比较，投影和反射只影响方形墙附近，离孔很远。因闭约束或右迹全局最大性，局部律均适用。

给定 $\Gamma$ 上几乎每个根，将物理法向坐标减去 $h$。有界平移仅需把 RegisteredEdge 引理 1 的窗口稍微加宽，或先把同阶的固定比例缓冲计入拟合链。可求和性、近切向计数及一阶矩皆对几乎每个条件律成立，因其整体积分有限。由 FreeMass 定理 1，
$$
   \lim_{T\to\infty}
     \left(\alpha\left\langle\sum_{\rm old}\chi(x/T)\right\rangle
                                      -\int_0^\infty\chi(x/T)dx\right)
                      =-h.                                        \tag{3}
$$
这里回到了原坐标。平移后的平直参考半平面从 $x=h$ 开始积分；对 $\chi((x+h)/T)$ 作同一胞积分，过渡带误差仍趋零。可在根参数上积分取极限，支配界是 FreeMass 第 2 节的固定深度以外的总面积缺陷加常数。

对 $\varphi\in C^2(Q)$ 考察
$$
 L_\ell(\varphi)=\ell^{-1}\left(\sum_X\varphi(z)
                           -\ell^2\alpha^{-1}\int_{H_a}\varphi\right).
$$
用 $1-\chi(x/(r\ell))$ 切出外部，$r$ 为固定小正数，剩余称为内侧测试。这个截断只在有统一 $C^2$ 界的单位坐标管内变化。

* 外部以完整格替换，费用 $o(1)$，因未配数有界而物理位移绝对和为 $O_r(\ell)$，在单位坐标中先除以 $\ell$，在 $L_\ell$ 中还要再除一次。以 $[0,m]\times[0,\alpha k]$ 为格矩形，逐排梯形求积。长排多出两个半端点，短排为中点公式，故左右墙各得 $1/(2s)$ 的线密度。再沿排高作梯形公式，底顶各得 $1/2$。各排求积余项 $O_r(1/\ell)$，总计 $O_r(1)$，边长 $O(1/\ell)$ 的物理差也只给 $O_r(1)$。故外部极限为 $D_W(\varphi)$。
* 内侧先换成 $\chi(x/T)$，固定 $T$ 后取极限。对 $x<-T$ 的旧点可付 $C/T$，由 RegisteredEdge (1)。在固定物理窗口内用均匀弧长根和联合局部律，$\varphi$ 取根值的误差为 $o(1)$。精确地，可对切向变量用一个积分为一的紧支撑连续窗，再沿根积分。管坐标的 Jacobian 为 $1+O_T(1/\ell)$，法向与切向的冻结误差为 $o(1)$。随后 $T\to\infty$，由 (3) 得 $-\alpha^{-1}\int_\Gamma h\varphi\,dS$。
* 核查两种内侧截断之差。此差支撑在 $T\le x\le2r\ell$。在物理平面用 [BulkComparison 第 3.1 节](BulkComparison.md) 的截断胞恒等式，面积超额与未覆盖部分合计至多 $C\ell/T+O_r(1)$，由带权缺陷界。一次项用胞矩估计。二阶导数在 $x\asymp T$ 处至多 $C/T^2$，在其余区域至多 $C_r/\ell^2$，对应站点数分别为 $O(T\ell)$ 和 $O(\ell^2)$。除以 $\ell$ 后差至多 $C_\varphi/T+o_r(1)$。

于是 $L_\ell\to D_W-h\,dS/\alpha$。乘 $\alpha/a$ 即得 (1) 的测度式以及 (2) 的前两式，取常数函数得 $\nu(Q)=0$。为把势极限认作 $V_\nu$，用任意光滑 $\psi$ 积分 $b$，交换次序后对 $V_{\psi\,dz}$ 使用刚证的测试收敛。这个势是 $C^2$ 的，因二阶核被局部可积的倒距离控制。两函数连续，故处处相等。

上述方程的解唯一。若取两解之差，用同样字母记差量，则 $a_*\nu=(b-\lambda)dS/A$，从而
$$
         0\ge\mathcal E(\nu)=\int b\,d\nu
                =\frac1{a_*}\int_\Gamma\frac{(b-\lambda)^2}A\,dS\ge0 .
$$
这里使用欧氏距离核在总质量为零的测度上的条件负定性。于是 $\nu=0,b=0,\lambda=0$。所以 (1) 并不依赖抽取的子列。

## 3. 连续问题的导数

本节暂以 $a$ 记固定极限参数。视 $H_a$ 的示性函数乘 Lebesgue 测度为 $R_a$，总质量为 $a$。由 [HoleWidth 第 2 节](../../paths/HoleWidth.md)，在指定内带上 $H_a$ 严格嵌套，孔边位置、$V_a$ 和 $\tau_a$ 局部 Lipschitz 依赖于 $a$。取差商子列，
$$
      R'_a=\psi\,dS,\qquad
      \dot V=\frac{V_{\psi\,dS}-V_a}{a},\qquad
      \psi=\frac{\dot V-\dot\tau}{A},\qquad \int_\Gamma\psi\,dS=1 .    \tag{4}
$$
给出可微性的细节。$R_a$ 的差商为概率测度，可取弱收敛子列，势差商因核连续而一致收敛。阈值差商也可取收敛子列。在原孔边的每条法线上，用水平集方程和 $|\nabla V_a|\ge c$，新边界的有向位移除以增量一致趋于 $(\dot\tau-\dot V)/A$。沿法向积分穿过边界的薄片就给 (4) 第一个和第三个等式。若有两解，令 $\zeta$ 为两 $\psi$ 密度之差。总质量为零，且在边界 $V_{\zeta\,dS}=a A\zeta+$ 常数。因此
$$
          0\ge\mathcal E(\zeta\,dS)=a\int A\zeta^2\,dS .
$$
故唯一，左右导数相同。用同一紧性和唯一性让 $a$ 变化，得到相应导数连续，边界密度按法向参数比较。特别地 $B'_a=\int_W(\dot V-\dot\tau)$，对任一边 $W$ 成立。

最后将 (2) 前两式与 (4) 交叉测试。由第二、三式，$V_{\psi\,dS}=V_a+a\dot V$，在孔边等于 $\tau_a+a\dot\tau+aA\psi$。于是
$$
 \begin{split}
     \lambda-\int A h\psi\,dS
       &=\int b\psi\,dS=\int V_{\psi\,dS}\,d\nu\\
       &=\frac\alpha a D_W(V_a-\tau_a+a(\dot V-\dot\tau))
                         -\int A h\psi\,dS ,
 \end{split}
$$
使用 $\int h=\alpha D_W(1)$。四边积分相同，得到 (2) 的最后一式。

**解释**　物理边长固定时把 $n$ 暂作实变量，令 $a=\alpha n/\ell^2$。由 (4) 及 $V_a=\tau_a$ 在孔边成立，
$$
  \frac{\partial}{\partial n}\mathcal B_n(\ell)
        =n\tau_a+\frac n\ell\lambda(a),\qquad
  \lambda(a)=\frac\alpha a(1+1/s)(B_a+aB'_a).
$$
这识别的是一个局部变点数的价格。把它用于整数得分需要 [Marginal](Marginal.md) 中的增删实现，不能仅对 $O(n)$ 的旧得分误差作形式微分。
