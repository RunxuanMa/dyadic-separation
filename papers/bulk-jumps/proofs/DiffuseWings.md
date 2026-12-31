# 任意错配和任意移动开口下，无原子截力不能支付正横功

## 1. 结论

采用 [ChordBalance §1](ChordBalance.md) 的输入。固定中央开带中任一 $|t|<D$ 和一翼，允许 $t=0$ 或斜切点高度，$x_t=1/2-R-|t|$。保留墙端，$L>x_t$ 如 [WingTraces](WingTraces.md)。只使用实际非负平衡，$B_y=1$，得分体力总模为 $o(1)$，包括为零。允许任意固定 $G=\lim mg\in(0,\infty)$。记 $\beta=G/\sqrt3$。本篇的 $J=V^+-V^-$ 是竖移两迹之差。

**定理 1。** 若本翼该高度的法向截力 $\Lambda$ 在 $[0,L]$ 无原子，则
$$
 \boxed{\qquad p=0,\qquad
     F=\frac{q}{\beta}U^-=\frac{q}{\beta}U^+,\qquad
     q_j\,|U_j-U^\pm|=0\quad\text{对每个所列实际排}.\qquad}         \tag{1}
$$
均按 $dx$ 几乎处处。尤其不要求 $\Lambda$ 有密度，不要求 [ClippedMoment (1)](ClippedMoment.md) 或任何移动开口限制。$F=\beta^{-1}\int z\,\nu_x(dz)$ 为实际横荷载的一阶矩，不是得分函数。所列实际排取 [ChordBalance](ChordBalance.md) 的名次表，也可以额外指定任意有限个排序列后再取子列。

还有
$$
       q\,D U^\pm=0,\qquad q(0+)U^\pm(0+)=0,\qquad
                        (J-|U^+-U^-|)\rho=0 .                     \tag{2}
$$
$D$ 在 $(0,L)$ 上按测度，$q$ 用连续代表，$\rho=d\Lambda_{\rm ac}/dx$。特别，在 $q>0$ 的每个开区间上，两迹的横移相同且为常数。

## 2. 从墙向孔，再从孔向墙

取 [ChordBalance (1)–(3)](ChordBalance.md) 的排表与插值矩 $A,\Psi_C$。所有 $a_j\le 2B$。若 $C\ge0$ 在 $(0,b_0)$ 上界住两端口横移迹，由 $\beta\Psi_C$ 中表排各项非负，得
$$
          \Psi_C'\le 4B\beta\,\Psi_C\,dx+\xi_N
                                    \quad\text{在 }(-\infty,b_0).
$$
在墙左从零开始，乘 $e^{-4B\beta x}$ 积分（误差只需在 $[0,b_0)$ 计），得
$$
                 0\le\Psi_C\le e^{4B\beta L}\epsilon_N .           \tag{3}
$$
取可列稠密的 $b_0\in(0,L)$ 和 $C=\max(U^-(b_0-),U^+(b_0-))$。由非减性，以上界适用。对几乎每个 $x$，令 $b_0$ 从右趋近 $x$，便在 (3) 点态得到用 $C(x)=\max(U^-(x),U^+(x))$ 计算的同一上界。此处不对含变阈值的 $\Psi$ 求导。

置 $Y=q C/\beta-F$。在 [ChordBalance (1)](ChordBalance.md) 的插值测度上对 $|z-C|=C-z+2(z-C)_+$ 求和，得到
$$
    \beta^{-1}\sum_{j\in\mathcal K_N}q_j|U_j-C|
             \le q C/\beta-A+2\Psi_C
             \le Y+(1+2 e^{4B\beta L})\epsilon_N .                \tag{4}
$$
只在 $F-A$ 处用有符号的误差。先保留任意有限个名次，再让 $N\to\infty$，最后增加名次数，有
$$
              Y\ge0,\qquad \sum_j q_j |U_j-C|\le\beta Y .        \tag{5}
$$
此步允许表外排有非零总荷载，亦不假设真实标记的正部受插值正部控制。

由 [UnequalCuts (3)](UnequalCuts.md)，在 $(0,L)$ 有
$$
     Y'\ge p\,dx-4\sum_j q_j a_j |U_j-C|\,dx
                            \ge (p-8B\beta Y)\,dx .
$$
该文只需任意正阈值以上的有限重排及其可列并，按最大横荷载排序正好满足；表外的横步质量消失来自 [CentralCut (6)](CentralCut.md)。用无原子条件，奇异连续的竖力已由两次不等厚截口处理。$Y$ 在 $(x_t,L)$ 为零，因为那里的横荷载为零。于是 $e^{8B\beta x}Y$ 非负非减且在末段为零，只能恒为零。再由导数下界得 $p=0$。由 (5) 得每个所列排 $q_j|U_j-C|=0$。若预先指定有限几排，则只要在选表时把这些排也放入初始排，费用多固定项除以 $b_N$，全部结论不变。

## 3. 两端横移迹

对 $C_0=U^-$ 或 $U^+$ 取 $F_{C_0}=F-q C_0/\beta$，由上一节 $F_{C_0}\ge0$。而 [UnequalCuts (2)](UnequalCuts.md) 给出其导数在包括墙的区间上非正，因为 $p=0,\ J\ge |U^+-U^-|$。墙左为零，故 $F_{C_0}=0$，同时 $(J-|U^+-U^-|)\rho=0$。由 $q_j\le q$ 完成 (1)。

核对 (2) 的测度项。取 [ChordBalance (11)](ChordBalance.md) 的 $h=1$（同一常值测试），得到内点的 $|Dq|\le2\beta\Lambda$。所以 $q$ 连续且有墙端右极限。重读 [UnequalCuts §4](UnequalCuts.md) 的光滑测试，$C_0$ 在墙左填零，再从左边做单侧卷积为 $C_1$，故 $C_1(0)=0$。原来用 Fatou 的 $q C_1'\,dx$ 现在对连续紧支测试收敛到
$$
                    q\,D C_0 + q(0+) C_0(0+)\,\delta_0 .
$$
这是由 $q$ 在闭半段上的连续性以及卷积只把墙原子移到右边得到的。两次截口取小不变，故 $F_{C_0}'=0$ 还上界于以上测度的 $-1/\beta$ 倍。得 (2)。$\square$

**范围。** 这是对一条宏观水平线及一个翼段的结论。若该线该翼有正横功，法向力在每个允许的 $[0,L]$ 上都要有原子。并未证明该原子与开口同点。也未排除斜向功、边界高度或完整排的连续下降，不能据此断言任何一个有限点数的全局真跳。
