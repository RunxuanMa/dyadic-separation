# 固定孔尖邻域内最短链的实际弯曲功

[WallThreshold](WallThreshold.md) 在估计整个夹层时不截断好层。若要判断功究竟落在哪里，只截坏层不够。下面在每个好层的开部减去逐排的水平常量，把截断中大水平力所乘的误差化成**局部**水平功。配合 [FirstClean](FirstClean.md) 就可以在第一层深窗的起始段消除两个孔尖的贡献。

## 1. 结论

取 WallThreshold 定理 1 的条件。特别是固定充分小的正孔紧带，$g\asymp m^{-1}$，$\sigma\asymp m^{-2}$，$d\le D_0$，定向密墙水平。取真实全局最优者及非负平衡，不加力偶。仍令
$$
  F=\sum |f_i|,\quad M=m^2\max|f_i|,\quad X=B_x+F,\quad Y=B_y+F,
  \qquad 5/32<\nu<1/6,\qquad \eta=(\nu-5/32)/4.
$$
允许 $f=0$。$D$ 为当前孔在 $w=(y-1/2)/\sqrt3$ 方向的上端，$\xi=x-1/2$，这里 $(x,y)$ 是单位方形坐标。$\mathcal P$ 为所有恰用 $m$ 条单位接触步贯穿左右墙的链，包括有零荷载的步。$l_e$ 为接触荷载，$b_e$ 为单位步的竖分量，$\xi_e,w_e$ 取边中点的坐标。

**定理 1**　取充分小的固定 $a_*>0$。存在固定的 $h_*,\delta>0$。假设在距当前孔至少 $h_*$ 的地方有完整公共格标号，物理位移至多 $C_*/m$，含实墙和角。若
$$
                          M\le C_* m^{-\nu}Y ,
$$
则一致有
$$
 \boxed{\begin{aligned}
   \sum_{P\in\mathcal P}\ \
   \sum_{\substack{e\in P,\ |\xi_e|\le a_*/4\\
                      ||w_e|-D|\le\delta}} l_e b_e^2
                       &\le C m^{-1-\eta}Y ,\\
   \sum_{P\in\mathcal P}\sum_{e\in P}l_e b_e^2
                       &\le C Y/m,\qquad B_x\le C mY .
 \end{aligned}}                                                    \tag{1}
$$
$h_*,\delta$ 可依赖 $a_*$ 和固定几何参数带，$C$ 还可依赖 $\nu,D_0,C_*$。在 (1) 中 $a_*$ 和 $\delta$ 不随 $m$ 趋零。不要求孔边任意随 $m$ 缩小的带上有完整标号。

**推论 2**　对 FirstClean 定理 1 的每个 $n\in G_m$，从其 $a_n$ 起有固定 $z>0$，使开子窗内前 $z$ 单位的归一化损失，除至多 $O(m^{-(r-\nu)/2})$ 以外，全由以下两类承担。

* 子窗内部的真跳。其闭值最优者上的非零自应力满足 (1)。
* 正则点上的连续下降。其每个全局最优者及得分平衡满足 (1)，且 $B_y>m^\nu$，$p>m^{1+\nu}$。特别地
$$
                     p/B_y\le C m .
$$

在这两类中所需的平衡都可取 $Y>0$。第一类只计跳幅与该得分区间的交叠。第二类在这些区间的任意可测子集 $T$ 上有
$$
           \int_T -F'_n(t)\,dt/n\le C\int_{E(T)}B_y\,dE .        \tag{2}
$$
因此集中到两尖的最短链弯曲功不能给出同阶于 $Y/m$ 的贡献。此结论不排除其他地方的弯曲功、非最短路及很大的 $Y$。它与真跳和连续损失两种可能均相容。

**由定理推出推论。** 取 $z=z_{h_*}$，用 FirstClean (1)–(3) 及其推论。非零自应力的 $Y>0$ 由 [IntegerPaths (2),(4)](IntegerPaths.md) 及坐标测试得到。真实得分体力有 $M+F\le C$，故高反力段满足定理条件。用 $p=B_x+B_y-F_n/n^2$ 和 $ng^2/(2\ell)\le C/m$ 证明 (2)。两个端点都未计入。$\square$

## 2. 固定截断及过渡带

证明定理。$Y=0$ 时由 IntegerPaths 结论显然。其余除以 $Y$，以下 $Y=1$。令
$$
   \zeta=\eta/100,\qquad L=\log(2m),\quad \lambda=11/96,
       \qquad P_*=X/m^2 .
$$
由 WallThreshold (1)，$X=O(m^{1+\zeta})$，$P_*=O(m^{-1+\zeta})$。用 [ShellPressure §2](ShellPressure.md) 的设置，将原来的加倍延伸到固定的小半径
$$
 a_i=2^i m^{-\lambda},\quad a_J\le a_*<2a_J,\qquad
                4\rho_i=c a_i^2 .
$$
$c$ 固定充分小。$\chi_i=\cos^2\vartheta_i$ 在 $|\xi|\le a_i$ 为一，在 $|\xi|\ge2a_i$ 为零，中间 $\vartheta_i$ 线性。记 $a=a_J,\rho=\rho_J,\psi=\chi_J$。按实际位置取函数值，$\psi$ 的物理斜率至多 $C/m$。写 $w_P$ 为 [ChainTransport §2](ChainTransport.md) 的共同通道高度换成 $w$ 坐标的值。先只取 $|w_P-D|\le\rho$ 的所有链。下尖独立反射处理，参考格随之反射，竖向基准差 $O(g)$。

这里及下文所需的固定外部区域可以预先选好。由上尖正曲率，在 $|\xi|\ge a/2,\ |w-D|\le 2\rho$ 及小量缓冲处有固定离孔余量。$w\ge D+\rho/2$ 处也有。对下尖作同样选择，取 $h_*$ 足够小，使上述区域及下文在其中取的工作区全有完整标号。并取 $0<\delta<c a_*^2/64$。$\mathcal P$ 中的链满足 $|w_P|\ge D-O(1/m)$，见 ShellPressure §2，且链的物理高度摆幅 $o(1)$。故 (1) 首式所计的边都在相应组内且两端截断为一。

记 $Z_i$ 为 $|w-D|\le4\rho_i,\ |\xi|\le4a_i$ 各条水平截线上的局部竖力上确界加整个矩形的体力模和。以下先记录
$$
            Z_i\le C m^{-\nu}\qquad (a_i\ge m^{-\zeta}).           \tag{3}
$$
事实上在 [GrowingFace (1)](GrowingFace.md) 取横半径 $a_i$ 和高度 $4\rho_i$。$c$ 小，侧区有离孔余量 $c' a_i^2$。按 [MovingDisks (1)](MovingDisks.md) 取其指数 $\zeta$，可用 $A=C m^{-1+4\zeta},\,B=C m^{3\zeta}$，所以 $\Lambda\le C m^{4\zeta}\le m^{2/5}$。由 [StartingCuts (1)](StartingCuts.md)，起始项为 $O(M+m^{-4})$，因为 $\sqrt{d/(ma_i)}=o(a_i^2)$。体力为 $O(M)$，其余项至多 $C m^{8\zeta}P_*$。这证明 (3)，包括体力非零的情形。

在 $3a/4\le|\xi|\le 3a$、$|w-D|\le 3\rho/2$ 内及固定物理缓冲中，令 $\mathcal H_0$ 为全部水平格接触的 $\sum l_e b_e^2$。有
$$
                \mathcal H_0\le C(m^{-1} Z_J+m^{-3}X)
                                \le C m^{-1-\nu}.                 \tag{4}
$$
用有限个 [MarkedWork (1)](MarkedWork.md) 的内矩形覆盖，横尺度 $U$ 是 $m$ 的充分小固定倍数，工作区不出 (3) 的范围且保持离孔余量，纵向再分为固定多个排数不超过 $U/10$ 的块。在这些无例外矩形中，$A=C/m,\ B=1$，由 [BoundarySquares (1)](BoundarySquares.md) 有 $Q=O(m^{-1})$。这就给 (4)。本区全部横步荷载和至多 $C m X$，按竖截线积分。因此在 $\psi$ 改变处，对任意取自这些横步的集合，均有
$$
       \sum l_e |b_e|\,|\Delta_e\psi|\,O(1/m)
                    \le C m^{-2}\sqrt{m X\mathcal H_0}
                    =O(m^{-3/2+(\zeta-\nu)/2}).                    \tag{5}
$$

## 3. 链上测试及余口

用共同标号，物理位移为
$$
          (U,V)=X_{i,j}-(i/2,\alpha j),\qquad i+j\equiv e\bmod 2.
$$
此处 $X_{i,j}$ 为实际点位置。链上 $|U|\le\sigma$，$|V|\le C H_*$，$H_*=m^{-4/7}(dL)^{1/7}$，见 [ChainBlocks (6)](ChainBlocks.md)。在 $\psi$ 改变处还有 $|V|\le C/m$。按 ChainTransport (4) 在每条链上测试 $\psi V$，左边为
$$
       \sum_{e\in P} l_e\big(\bar\psi_e b_e^2+
                             \bar V_e b_e\Delta_e\psi\big),
$$
横线表示两端平均。第二项已由 (5) 支付。这里无上下墙。对上尖所选链，右边除体力外，是相邻夹层的
$$
     G_\psi(P,Q)=\int\psi V_P\,d\mu_P^+
                             -\int\psi V_Q\,d\mu_Q^-
$$
和两头单口。按 ShellPressure §2 以 $\rho_i$ 分组。组间拆成单口。组内按 ChainTransport §§3–5 分为丢弃层、好层和坏层，全部丢弃层拆成单口。单口数 $O(L)$。仅把组内未丢弃好层留给 §4。

链上体力与这些好层开部按实际位移收费的体力绝对值之和为
$$
               O\big(M(H_* a_0^3+ L^2/m)\big)
                          =O(m^{-1-2\eta}).                       \tag{6}
$$
这是 [ShellPressure (6)](ShellPressure.md) 以及 [FirstUnit §2](FirstUnit.md) 的逐列求和。第一组内区用 $h$ 级小段和 $\sum hN\le C m d$，其中 $h$ 为层距向上取整。其余组每组在离孔余量 $c'a_i^2$ 外，每列最多 $O(m a_i^2)$ 点，按 ChainBlocks (3) 的列和至多 $C L/a_i^2$。该估计也适用于半径已是固定小常数的组。截断绝对值至多一。

**余口估计。** 全部坏层和单口的 $\psi$ 项之和有上界 $C m^{-1-2\eta}$。以下逐段验证，以免把未截断的 $O(1/m)$ 计进来。

先计第一组 $\chi_0$ 项。[SignedPorts (2)](SignedPorts.md) 给未丢弃坏层上界，单口给 $C L H_* Z_0$。这里 $mH_*^2\le a_0$。由 [ClampedCuts (2)](ClampedCuts.md) 有
$$
         Z_0\le C(Ma_0^3+ L a_0^{-4}P_*+m^{-4}).
$$
合计至多 $C L^2 m^{-1/2}(Z_0+H_*+Ma_0^3)$，三项主要幂次为
$$
       -1/2-3\lambda-\nu=-1-4\eta,\quad
       -3/2+4\lambda+\zeta=-1-1/24+\zeta,\quad -1/2-4/7 .
$$
均留有所需余量。

对 $1\le i\le J$，计第 $i$ 组本身的 $\chi_i$ 及所有较早组的 $\chi_i-\chi_{i-1}$，仍只计坏层和单口。这样每口恰取到 $\psi$。当 $a_i\le m^{-\zeta}$ 时，用 FirstUnit §§3–4 及 WallThreshold §2 的矩形和改良平方根。具体地，记 $b$ 为该处所用的局部横宽，$\kappa=\zeta/10$，该级合计按 FirstUnit (8) 和 WallThreshold (5)–(6) 至多
$$
 C m^{4\zeta}\!\left[
     m^{-27/32} M+m^{-1/20}P_*
       +\sqrt{m^{-2+\lambda}M}+\sqrt{m^{-2+8\lambda}P_*}+m^{-3}
              \right].                                            \tag{7}
$$
这里 $Y=1$。线性项用 $\mathcal D b a_i^2,\mathcal D b^{-4}$，两个根号用 $\mathcal L b a_i^2,\mathcal L b^{-4}+\mathcal P$。截力中的 $m^{-6}$ 项在根号内外均足够小。已用 $m^{4\zeta}$ 包含 $m^{3\kappa}$ 和固定次对数。首项幂次（未加缓慢因子）为 $-1-4\eta$，其余至多 $-1-\min(1/20-\zeta,(\nu-\lambda)/2,(1-8\lambda-\zeta)/2)$。

最后 $a_i>m^{-\zeta}$ 时，按 ShellPressure §4 的两种支撑，用 $U=c_1 m a_i,\ R=C m a_i^2\le U/10$ 和固定个矩形。$c_1$ 固定充分小，取 $a_*$ 更小。上下缓冲均可取入 $|w-D|\le 4\rho_i$。第一种支撑用高度，第二种用横距取得 $c'a_i^2$ 离孔余量。用 (3) 和 MovingDisks (1),(3)，
$$
 A=Cm^{-1+4\zeta},\ B=Cm^{3\zeta},\ Q\le C L m^{-1+6\zeta},
            \qquad BA+Q\le C m^{-1+8\zeta}.
$$
$Q$ 取盘外实际格步，见 ShellPressure (4)。$B=o(U)$，$\sigma B\le C A^2\le C' U\sigma$。由 [SlidingPorts (1),(2)](SlidingPorts.md)，含 $O(L)$ 个单口，该级不超过
$$
 C\left[
     m^{-1+8\zeta} Z_i+
       \sqrt{m^{-1}\left(m^{-1+12\zeta}Z_i+
                                     m^{-2+10\zeta}\right)}
       \right].                                                   \tag{8}
$$
事实上 $A^2 X/U\le C m^{-2+10\zeta}$。单口用 $C A Z_i$，$B\gg L$。由 (3) 知 (8) 也有固定幂次余量。对 $O(L)$ 级相加即得所称的上界。


## 4. 好层两翼的横移

好层用 [ChainTransport 引理 2](ChainTransport.md) 及 ShellPressure §3 的还原。每一层的两个端排和开部在 $|\xi|\le 3a$ 内标号齐全，接触只能沿格邻。确实，$N\le\eta_1$ 可用在每个小段，$10h$ 不达竖墙，两端与公共标号相符，取小常数后整个标号为同一最近格标号。端排间距为正偶数个格排，没有直接接触。不同好层的开排号不交。

对开部每排 $j$，在 $5a/2\le\pm\xi\le 11a/4$ 各取横移平均 $c_j^\pm$，按标号取这两段。定义
$$
                   c_j=(c_j^+)_+ - (c_j^-)_- ,
       \qquad z_-=\max(-z,0).
$$
在端链取 $c_j=0$。关键是
$$
            \sum_{\rm open}\big((c_j^+)_++(c_j^-)_-\big)
                        \le C/m,\qquad \sum_j |c_j|\le C/m .       \tag{9}
$$
事实上可先对整个高度带的全部排求和，向外补两排。看右半边。自平均段至右墙在固定离孔余量以外，BoundarySquares (1) 在这一实际标号矩形给全部格邻平方差和 $O(1/m)$。每条长排的右端 $U\le-\sigma$，沿排 $\Delta U\ge-|\Delta(U,V)|^2/2$，故长排的正部总和有此界。对短排则用 [LocalEnvelope (3)](LocalEnvelope.md) 的两斜向投影平均，相邻排横移平均的变差和为 $O(1/m)$。这一步只需平均段长度与 $m$ 同阶且有相邻排缓冲。每条短排借相邻长排，重复至多两次。左半边同理，用左端 $U\ge0$。这就得到 (9)，未假设短排端点贴墙。

在每排两平均段最外端之间，记水平接触流为 $q_e=l_e d_{e,x}$（向右），无接触的格邻步取 $q_e=0$。逐排有
$$
                   |q_e-q_f|\le C Z_J .                           \tag{10}
$$
沿中间诸点相加水平平衡，开部排只有相邻两排的斜接触和体力需要支付，两侧斜边各自过共同水平截线且竖分量的模有正下界。无实墙。由完整标号和 (3) 即得。若该段有缺步，所有 $q_e\le C Z_J$。

令 $Q_j$ 为两翼 $3a/4\le|\xi|\le 3a$ 内本排横步的 $|\Delta(U,V)|^2$ 总和。$\sum Q_j\le C/m$ 由 BoundarySquares (1)。任一右过渡步两端有 $U\le c_j^+ + Q_j$，左过渡步两端有 $U\ge c_j^- - Q_j$，沿各自一翼的分离不等式即可。证明
$$
 \sum_{\rm open\ horiz.} q_e
             \big[-\Delta_e\psi\,(\bar U_e-c_j)\big]_+
                          \le C (Z_J/m+\mathcal H_0).             \tag{11}
$$
有缺步的排直接用 (10)、上述单侧界和 (9)，每排 $\sum|\Delta_e\psi|\le2$，故这部分至多 $C Z_J/m$。

若没有缺步，横移从左至右非增，所以 $c_j^+\le c_j^-$，此时 $c_j$ 正好是零到 $[c_j^+,c_j^-]$ 的投影。因左侧 $\Delta\psi\ge0$、右侧 $\Delta\psi\le0$，两边不利部分中的横移误差均至多 $Q_j$。此处可把 $Q_j$ 缩到两外端之间，只计从各过渡步到相应平均段所用的横步的并（保留所有过渡步）。它们都是接触，故 $|\Delta(U,V)|^2=2(1-d_x)\le 2 b^2$。对同排任一过渡步 $e$，用 (10) 得
$$
           q_e Q_j\le C Z_J Q_j+
                       2\sum_{f\ {\rm in}\ Q_j}l_f b_f^2 .
$$
最后用每排的截断总变差求和，第二项由 (4) 支付，得 (11)。这里只把**两翼**的实际平方功代回，不使用尚待证明的孔尖内功。

## 5. 好层测试及合并

在每个好层的开部测试向量
$$
                         W=\psi(U-c_j,V).
$$
计算时把这公式也赋给两端链，但端链不参加开部平衡。开部连向端链的边按从内点 $i$ 到链点 $p$ 定向。开部平衡相加，有
$$
  0=\sum_{i\ {\rm open}} f_i\cdot W_i+
        \sum_{e} l_e d_e\cdot\Delta_e W
                   -\sum_{i\to p}l_e d_e\cdot W_p .
$$
中间和取内部及穿出接触，不含链上边。墙在支撑之外。末项包括前面的负号，恰为 $G_\psi$ 加上水平端口误差。因端链 $|U|\le\sigma$、$c=0$，此误差合计至多 $C m\sigma Z_J$。体力部分除 (6) 外只增 $C F/m$，$F\le C M$。

中间和逐边用
$$
 d_e\cdot\Delta_e W
   =\tfrac12\bar\psi_e |\Delta_e(U,V)|^2
    -\bar\psi_e d_{e,x}\Delta_e c
    +\Delta_e\psi\,\big[d_{e,x}(\bar U_e-\bar c_e)
                                      + b_e\bar V_e\big] .         \tag{12}
$$
第一项非负，用实际和参考步均长一。第二项只有斜边，按排间求和，由 (9) 及公共横截线，费用至多 $C Z_J/m$。最后一项在斜边上只涉及两翼的过渡段，$|\Delta\psi|\le C/m$，$|U|+|V|+|c_j|\le C/m$，总计 $O(m)$ 个排间，各付至多 $C Z_J/m^2$。在横边上用 (11) 及 (5)。因此所有好层合计有
$$
            \sum_{\rm good} G_\psi\le C m^{-1-2\eta} .
$$
与 §3 一起使用，实际上得到 (1) 首式右端可取 $C m^{-1-2\eta}$。反射下尖时也可保持原标号直接测试，反射后的参考墙与实际墙的共同竖移为 $O(g)$，实际端口及开部使用同一个基准即可，(12) 完全不变。

对 (1) 余下部分，按 §§2–3 的分组，选中高度的链未由 $\bar\psi$ 计入的部分在 $|\xi|\ge a-O(1/m)$，其余链整条有 $|w|\ge D+\rho/2$。这些部分均在固定外部紧集，按 [LocalEnvelope (1), §5](LocalEnvelope.md) 用有限个边长与 $m$ 同阶的矩形覆盖，含墙处使用墙版本。可给每个工作区留出固定正的离孔余量。各区中链必沿一条局部满接触排，合计付
$$
                    C/m+C(X+1)/m^3=O(1/m) .
$$
由 ChainTransport (4) 和 IntegerPaths (1)，$2\sigma\sum r_P\le C/m$，$B_x\le \sum r_P+F+\ell Y\le C m$。恢复 $Y$ 即证。$\square$
