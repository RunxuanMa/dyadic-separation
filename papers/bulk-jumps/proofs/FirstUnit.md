# 第一层急降的首单位损失需要多大的上墙力

本篇的结论只涉及固定正面积孔。结合 [ShiftWindow](ShiftWindow.md) 的点数平均，在整带平均下把有界亏损、有界上墙力部分的连续损失压到 $o(n)$，还允许上墙力按一定的幂次增长。仍未排除更大的上墙力。与只控制孔尖外弯曲功不同，这里把两尖的全部接触也计入。

## 1. 两个结论

取 [ShellPressure §1](ShellPressure.md) 的假设，特别是 $g\asymp m^{-1},\ \sigma\asymp m^{-2}$，固定充分小的正孔面积紧带、实际全局最优者，且 $d\le D_0$，$D_0$ 为任意固定常数。沿用该文的
$$
   X=B_x+F,\quad Y=B_y+F,\quad M=m^2\max_i |f_i|,\qquad
                  P_*=X/m^2 .
$$
密墙水平，采用真实非负平衡，不加等高力偶。

**定理 1（有限网格压力）**　任意固定 $\epsilon>0$，对
$$
                    3/32\le \lambda\le 11/96
$$
有
$$
   \boxed{\quad B_x\le C_{\epsilon,D_0}m^\epsilon
         \left(m^{3/2-3\lambda}M+
                       m^{1/2+11\lambda/2}Y\right).\quad}          \tag{1}
$$
可取闭值或右迹上的平衡。取 $\lambda=11/96$ 给 $M,Y$ 的指数分别为 $37/32,217/192$。特别地 $37/32<7/6$。对正则点，(1) 左边可取 $p=-t F'_n(t)/n^2$，右边取 $M=1,\ Y=1+B_y$，只改变常数，由 $p=B_x+B_y-F_n/n^2$ 及真实得分体力界得到。

说明此处正则点的选取。对每个固定 $n$，按活跃约束划分全局最优者的半代数图，再取以 $t$ 为首坐标的 $C^1$ 柱形胞腔分解，去掉投影为点的有限个 $t$ 及值函数的非正则点。每个剩余最优者都在一条局部 $C^1$ 的最优选择上，保持相同的活跃集。这样的选择由逐坐标取图或取两图之间过该点的固定比例得到。真实得分平衡存在，因满足固定间距线性化约束的每个方向都给实际可行短射线，使用线性择一即可。沿上述选择求导，单位方形的活跃距离导数为一，活跃墙坐标导数为零，所以**每个**非负得分平衡均有 $\sum l_e=-F'_n(t)/n^2$。配合坐标测试就有上式。去掉有限点不影响下文积分。

**定理 2（只计开窗内部）**　再取 $c_0\le mg\le .51$，令 $B_m$ 是 [ShiftWindow](ShiftWindow.md) 的整带点数，$|B_m|\asymp m^2$。固定 $0<\eta<1/18$。该文定理 1 的参数 $\gamma<1/6$ 可选得使某个 $c_\eta>0$ 满足
$$
 \boxed{\quad \frac{1}{|B_m|}\sum_{n\in B_m}
    \frac1n\int_{\substack{t\in I'_n\ {\rm regular}\\
                      d\le D_0,\ B_y\le m^{1/18-\eta}}}
                      -F'_n(t)\,dt
                         \le C_{\eta,D_0}m^{-c_\eta} .\quad}       \tag{2}
$$
取真实得分平衡的任意可测选择即可。也可计入所有存在这样一个低上墙力平衡的正则点，因为 (1) 给出不依赖选择的 $p$ 上界。

任给固定 $B>0$，除 $O_{\eta,B}(m^{-c_\eta/2}|B_m|)$ 个点数外，每个 $I'_n$ 都有以下二择一的结论。

* 窗内有真跳。
* 若没有真跳，则从左端右迹开始的前 $B$ 个归一化损失单位中，至少 $B-O_{\eta,B}(m^{-c_\eta/2})$ 由 $B_y>m^{1/18-\eta}$ 的正则部分承担。

两种壁力均按定向后的坐标。如在一个点有多个优化者可选轴，上述必需的大上墙力结论适用于所有这些选择。这里的例外集只按点数比例控制，未声称逐个点数成立。

**由定理 1 推出定理 2。** 取 $s=\eta/40,\ \lambda=1/9+s,\ \epsilon=s$，满足给定区间。$B_y\le m^{1/18-\eta}$ 时 (1) 给
$$
         p\le C_{\eta,D_0}m^{7/6-2s}.
$$
第一指数为 $7/6-3s+s$，第二指数为 $7/6+13s/2-\eta$。在 ShiftWindow 取 $\gamma=1/6-s$，再固定允许的 $\beta>0$。用 $ng^2/(2\ell)\le C/m$ 对开窗换元，(2) 取 $c_\eta=s$ 即得。Markov 给出所说的点数例外。若窗内无跳，左端用右迹、右端用闭值补成连续函数。由 ShiftWindow (1)–(2)，首 $B$ 单位都在一致的有界亏损范围内，且只算开窗中正则部分的积分就得到 $B$，见 [PowerWindow §2](PowerWindow.md)。这里先固定 $B$ 再取所需的 $D_0$。这就给出第二个选择。$\square$

## 2. 分组和最内层

以下证明定理 1。选择任意充分小的 $\zeta>0$，令 $\kappa=\zeta/10$。取
$$
           a_0=m^{-\lambda},\quad a_i=2^i a_0,\quad
                  a_J\le m^{-\zeta}<2a_J .
$$
用 [ShellPressure §§2–3](ShellPressure.md) 的 $\rho_i,\chi_i$ 和按高度分组的规则，$4\rho_i$ 为 $a_i^2$ 乘充分小的固定常数。$L=\log(2m),\ l=\log(2L)$。下文 $O_\zeta$ 的常数也可依赖 $D_0$ 和原几何参数带。所有需吸收项先固定 $\zeta$ 再令 $m$ 充分大。

和该文一样处理最外高度及最外横段 $1-\chi_J$，得 $O_\zeta(m^{-1+7\zeta}Y)+o(P_*)$。此处只要求 $a_J\asymp m^{-\zeta}$，不要求 $a_0$ 满足该文 (2) 的下限。各高度组的链上竖平衡采用 $V_P=y_P-\alpha j_P$。作一项改动，**所有**组的未丢弃好层均在全宽测试实际位移。由 ChainTransport (11) 及 ShellPressure §3 的基准还原，除体力外每层只付 $C\sigma Y$。好层上的实际位移仍为最近格误差，因标号从端链起算，偏差小于固定小常数。

对第 $i\ge1$ 组，开部和端链都在距孔 $c a_i^2$ 的外部，故好层开部及所有端链的体力按 [ChainBlocks (3)](ChainBlocks.md) 逐列计，只付 $C M L/m$ 每组。第一组按 ShellPressure (6) 的原论证，含 $O(H_* a_0^3 M)$ 项，$H_*=C m^{-4/7}L^{1/7}$。其证明只需 $m\rho_0\gg1$ 及 $a_0\gg\rho_0$。

余下按 [ChainTransport §§3–4](ChainTransport.md) 分为 $O(L)$ 个原先丢弃的层和未丢弃坏层。加上各组未配对口，前者总共只需付 $O(L)$ 个单口。后者满足
$$
                   \sum_{\rm bad}\sqrt{q-p}\le C\sqrt{mL},        \tag{3}
$$
因为 $N$ 有固定正下界，$q-p$ 是两链排号差，与该文的物理层距同阶，使用 [LayerSum (1)](LayerSum.md)。$p,q$ 在夹层下标中表示排号。

对第一组的 $\chi_0$ 部分，坏层用 [SignedPorts (2)](SignedPorts.md)，其他单口各付 $C H_* Z(a_0,\rho_0)$。其条件 $m H_*^2\le a_0$ 由 $\lambda\le11/96<1/7$ 保证。按 [ClampedCuts (2)](ClampedCuts.md)，
$$
        Z(a_0,\rho_0)\le C_\zeta (M a_0^3+L a_0^{-4}P_*+m^{-4}Y).
$$
用 $\sqrt{Ll/m}\,L a_0^{-4}=o(1)$ 及 $L H_*=o(\sqrt{Ll/m})$，上述各项合计，含体力和最外部分，至多
$$
       C_\zeta m^{8\zeta}
                 (m^{-1}Y+m^{-1/2-3\lambda}M)+o(P_*).             \tag{4}
$$
体力项 $M L^2/m$ 已含在其中。

## 3. 各中间层的矩形

对 $1\le i\le J$ 写 $a=a_i=m^{-z}$，用 $b=m^{-z-u}$ 作为横宽，在本篇不表示孔面积。取
$$
  u=\begin{cases}
     z/2,& \zeta\le z\le 1/16,\\
     3/32-z,&1/16\le z\le3/32,\\
     0,&3/32\le z\le\lambda .
     \end{cases}                                                  \tag{5}
$$
于是 $m^{-1/8}\le b\le a,\ a^2/b\le m^{-\zeta/2}$。同 ShellPressure §4 做两种切分，第 $i$ 组的余口乘 $\chi_i$，所有更内各组余口乘 $\chi_i-\chi_{i-1}$。每一种都在距孔至少 $c a^2$ 的区域内，前者由高度，后者由正曲率和 $|\xi|\ge a/2$。沿横向再用步长 $U/10$ 的非负折线帽作分割，$U=c_1 m b$，$c_1$ 固定充分小。每个支撑连同十格缓冲都可放进 [BrokenPorts §1](BrokenPorts.md) 的核心，取斜率 $C/U$，工作区横长 $8U$。竖向取覆盖所有待计排号的连续排带，计入固定缓冲。可取排数上界 $R=C m a^2\le U/10$。工作区横向有界重叠，块数 $O(a/b)=O(m^u)$。保持 $c'a^2$ 的离孔余量。注意工作排带的下边沿只需到孔尖以下 $O(1/m)$，不是到 $-\rho_i$。这是按链的孔内排除，$d$ 在这里有界。因此由 [SmallCuts (1)](SmallCuts.md)，每块实际截力加体力可用
$$
              \mathcal Z=C_\zeta (M b a^2+ L b^{-4}P_*+m^{-6}Y)  \tag{6}
$$
作上界。下尖用反射。每个端口水平线均可在排号外不到一格取到，仍在竖向缓冲内。

用 [MovingDisks (1),(3)](MovingDisks.md) 及 RowIslands (5) 的实际格步估计。对本尺度固定一份圆盘和匹配，令
$$
    A=C_\zeta m^{-1}a^{-4},\qquad B=C_\zeta m^\kappa a^{-2}.
$$
每块的 $B_i$ 在此临时指该块的圆盘半径和加一。因 $B=o(U)$，任一圆盘只遇有界多个工作区，且块数为 $O(a^{-1})$，故有
$$
  \sum B_i\le C B,\quad
  \sum Q_i\le C_\zeta L m^{-1}a^{-6},\quad
  \sum S_i\le C_\zeta L a^{-2},\quad
  \sum T_i\le C_\zeta m^\kappa m^{-1}a^{-6},\quad
  \sum D_i\le C_\zeta L a^{-2}.                                  \tag{7}
$$
这里 $Q_i,S_i$ 分别为各块实际盘外平方差和、一阶差和，$T_i=B_i A+Q_i,\ D_i=S_i+B_i^2 A$。最后一式用 $B^2 A=O_\zeta(m^{2\kappa-1}a^{-8})=o(a^{-2})$。前面三式只用工作区有界重叠。$\kappa>0$ 已固定，可吸收 $L$。

核对尺度条件。$A=o(1),\ UA\gtrsim1,\ \sigma B=O(A^2)$，$B^2=o(R)$，$Q_i=o(1)$，$(m Q_i)^{2/3}=o(U)$。最后两项来自 $6z<1$ 和 $5z+u<1$，均有固定幂次余量。$H_*^2=O(U\sigma)$ 因 $z+u\le11/96$。只在 $z\le1/16$ 时用 SlidingPorts 的 $A^2=O(U\sigma)$，该处 $9z+u<1$。较内各层使用 BrokenPorts，故不对 $z$ 接近 $11/96$ 的区域作后一假设。

## 4. 各层计费

每个单口按 [SlidingPorts (2)](SlidingPorts.md) 用 $C A\mathcal Z$ 计，故合计 $O(L m^u A\mathcal Z)$。以下给坏配对计费，将总费用写成
$$
                       C_\zeta\left(\mathcal D\mathcal Z+
                       \sqrt{\mathcal L Y\mathcal Z}
                             +\sqrt{\mathcal P Y P_*}\right).      \tag{8}
$$
三系数均可乘 $m^{3\kappa}$ 以含常数次对数和 (7) 的幂次余量，以下先列未乘的值。单口包括在第一项中。

当 $z\le1/16$ 时，用 SlidingPorts (1)。各块的根号相加用 Cauchy，总数 $O(m^u)$。可取
$$
    \mathcal D=m^{-1+6z},\qquad
    \mathcal L=m^{-2+7z},\qquad
    \mathcal P=m^{-2+7z+3u}.                                      \tag{9}
$$
第一式用 (7)，第二式为 $m^u\sigma R\,U A\sum T_i$ 去掉缓慢因子，第三式为 $m^{2u}\sigma R A^2 m^2/U$。$X=m^2P_*$ 的因子已经计入。

当 $z\ge1/16$ 时，使用 [BrokenPorts (1)](BrokenPorts.md) 和 [GapSquares (2)](GapSquares.md)。只需给 (3) 所计的夹层逐对支付高度比较误差 $e_{pq}$，允许有圆盘穿过其两端。对本层可取
$$
 \begin{aligned}
    \mathcal D={}&m^{-3/4+2z}+m^{-1+3z+u}
                    +m^{-1+3z}+m^{-2+12z}\\
                 &+m^{-5/6+8z/3+u}
                    +m^{-1-2z+u}+m^{-1+4z+u},\\
    \mathcal L={}&m^{-2+11z/2+u/2},\qquad
                   \mathcal P=m^{-2+7z+3u}.                       \tag{10}
 \end{aligned}
$$
为逐一检查，$\mathcal D$ 的前四项用 (7) 支付
$$
     m^{-3/4}\sum D_i,\quad U^{-1}\sum D_i,\quad
            B^{3/2}/m,\quad B^2 A^2.
$$
后三项分别来自 $m^u m^{-2/3} A^{2/3}\sqrt{mL}$、$m^u R\sigma$ 及 $O(Lm^u A+B^2/m)$。尤其是第一项中的 $\sum D_i$ 不乘块数，只有 (3) 可以在各块重复。$\mathcal L$ 和 (9) 的区别是这里使用 $(U A)^{1/2}$，$\mathcal P$ 不变。这是从全部水平功与开层水平分力分排求和两种界的一次 Cauchy 得到的。

## 5. 吸收及压力指数

为核对 (8)，列出四条幂次界，先不含 $m^{3\kappa}$ 和对数。
$$
 \begin{array}{ll}
       \mathcal D b a^2\le C m^{-27/32},&
          \mathcal D b^{-4}\le C m^{-1/20},\\
       \mathcal L b a^2\le C m^{-2+5\lambda/2},&
          \mathcal L b^{-4}+\mathcal P\le C m^{-2+19\lambda/2}.
 \end{array}                                                       \tag{11}
$$
各幂次在 (5) 的三段上均为仿射函数。具体地，(9) 中第一项乘 $b a^2$ 后指数为 $-1+3z-u$，在 $z=1/16$ 处为 $-27/32$。(10) 的首项给 $-3/4-z-u\le-27/32$，第五项给 $-5/6-z/3$，其余各项也小于 $-27/32$。乘 $b^{-4}$ 时，(9) 给 $-1+10z+4u$，(10) 中第一、四、五、末项分别给
$$
       -3/4+6z+4u,\quad -2+16z+4u,\quad
             -5/6+20z/3+5u,\quad -1+8z+5u ,
$$
在各段端点都至多 $-1/20$。对于第二行，(9) 的两个 $\mathcal L$ 指数为 $-2+4z-u$ 和 $-2+11z+4u$，(10) 对应为 $-2+5z/2-u/2$ 和 $-2+19z/2+9u/2$。在 $z\le3/32$ 时分别至多 $-2+(5/2)(3/32)$ 和 $-2+(19/2)(3/32)$，其余区间代 $u=0$ 即得。

合并 (4)、(6)、(8)–(11)，在全部层相加后吸收含 $P_*$ 的线性小项，对两个含 $Y P_*$ 的平方根用 Young 不等式，系数可选为 $P_*$ 需要吸收的任意固定小倍数。$m^{-6}Y$ 的误差至多 $O(Y/m)$。由 [IntegerPaths (1)](IntegerPaths.md) 补上未计入最短链最小流的 $O(Y/m)$，以 $\sigma\asymp m^{-2}$ 得到
$$
 \begin{aligned}
      P_*\le C_\zeta m^{10\zeta}
      \left[(m^{-1/2-3\lambda}+m^{-27/32})M
          +m^{-1+5\lambda/4}\sqrt{YM}
          +(m^{-1}+m^{-2+19\lambda/2})Y\right].
 \end{aligned}
$$
其中 $m^{-27/32}\le m^{-1/2-3\lambda}$。交叉项以第一项配方，增加的 $Y$ 项系数为 $m^{-3/2+11\lambda/2}$。在所取区间中 $\lambda\ge 3/32>1/11$ 且 $\lambda\le11/96<1/8$，故这个系数支配 $m^{-1}$ 和 $m^{-2+19\lambda/2}$。乘 $m^2$，选 $10\zeta<\epsilon$，证得 (1)。$\square$

**未解决部分。** 定理 2 只排除了以两孔尖弯曲集中且上墙反力不足的方式完成首单位连续损失。更大的上墙反力、其积分和无体力自应力的存在性是不同的问题。尤其不能从 (2) 推出整带有一个真跳。
