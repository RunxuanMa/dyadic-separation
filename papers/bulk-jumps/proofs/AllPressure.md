# 将上墙力的系数降到任意接近一次

[MiddlePower](MiddlePower.md) 使用的中间层比较，实际允许 $Y$ 比该文的假设大。向外的环带只需对水平平方功再用一次端链控制，就可以把端口估计推广到 $Y$ 与 $mP_*$ 同阶。保留最外侧的收费后得到全局压力估计。

## 1. 结论

用 MiddlePower 定理 1 的全部几何条件、平衡和记号。任意固定 $\epsilon>0$ 下有
$$
          \boxed{\displaystyle
          X\le C_\epsilon(m^{1.111}M+m^{1+\epsilon}Y).}            \tag{1}
$$
事实上体力指数还可用 $1.1109$。此处无外部完整假设，也不筛掉例外点数。

为在固定半径做局部测试，另记录一条中间结论。令
$$
           P=\max\{X/m^2,\ M/m^{.889},\ Y/m\},\qquad
              \zeta=10^{-5},\quad \eta=10^{-4}.
$$
按 [ShellPressure §2](ShellPressure.md) 及 [InsideCuts](InsideCuts.md) 的截断，横半径从 $b\asymp m^{-.136}$ 逐次加倍，到 $a_J\le m^{-\zeta}<2a_J$，包括 $a_0=m^{-.127}$。两侧分开，高度半径 $4\rho_i=c_*a_i^2$。按共同通道高度分组。记 $\mathcal B_J$ 为第 $J$ 个半径内各高度组的保留坏相邻带的任意子族，不包括不同组跨界对。另取组内或组端 $O(L)$ 个任意单口，位置高度都在相应截断范围内，记相应的 $\chi_J V_P$ 单口项为 $D_\lambda$，可取任意符号。则
$$
        \boxed{\displaystyle
        \sum_{\mathcal B_J}G_{\chi_J}^V+\sum_\lambda D_\lambda
                              \le C m^{-\eta}P .}                 \tag{2}
$$
单口支撑均在第 $J$ 组截断内，但要按链本身的高度组向内展开。组的数目随 $m$ 增长，(2) 是总和界。这里不计好带和链上体力。

## 2. 同一矩形中所有开排的位移

以下先处理 (2) 的外圈。用 [InnerGate §§2–4](InnerGate.md) 的高组 $\chi_i$ 及低组 $\chi_i-\chi_{i-1}$ 分割。记 $a=m^{-z}$，$\zeta\le z\le .136$，工作矩形横宽 $8U$，$U\asymp m^{1-w}$，排数上限 $R=C m^{1-2z}$，块数 $O(m^u)$，$u=w-z$。$z\le.127$ 时 $w$ 用该文 (6)，$.127\le z\le.136$ 时 $w=z$。每块均留有 $c m^{1-2z}$ 的物理孔外余量及稍宽缓冲。局部截力加体力界为 $Z'=C L m^k P$，其中
$$
       k=.889-2z-w\quad(z\le.127),\qquad
                         k=.508\quad(z\ge.127).
$$
这是 [SinglePort (3)](SinglePort.md) 及 [WiderStart (1)](WiderStart.md)，上界中的 $m^{-6}Y$ 可用 $Y\le mP$ 吸收。第二段用 [InsideCuts (2)](InsideCuts.md) 的大矩形。

取所有要比较的带的最下和最上两条端链，连同中间**全部**排。若无带，只用单口界。在 [InnerGate (8)](InnerGate.md) 的盘外位移上界 $A=C m^{-1+4z}$ 之外，可同时要求在这段排内
$$
         |u_{\rm phys}|\le C L^{1/7}m^j,\qquad
                   j=\min(-1+4z,-4/7).                            \tag{3}
$$
各块计入的盘半径和仍总共 $O(m^{2z+\kappa})$，$\kappa=\zeta/10$。原来的邻差绝对值和、平方和界都可保留。

只需证明 $z>3/28$。用 [MovingDisks (1),(3)](MovingDisks.md) 以小于 $\kappa/10$ 的任意固定指数取初盘和初始标号，所有块用同批盘，工作区稍作扩大。此时 $2z\le .272$，初始位移 $o(1)$，绝对邻差全域和 $O(L m^{2z})$。做 [AnchoredDisks §3](AnchoredDisks.md) 的两项检验和穿出树，这次**只对一个整段做一次**，两端取上述两条真实链，故无需该文 §2 的逐带顶级拟合。取检验参数 $\kappa'$ 充分小，使 $3\kappa'+(\lceil2/\kappa'\rceil+1)(\kappa')^2/10<\kappa/2$。对所有块可用同一误差测度和同一批盘进行各轮检验。若两侧分离，分开检验也只多固定次数。$R/U=O(m^{w-2z})=o(1)$，故每棵树均有足够活动余量。各盘半径 $o(U)$，按实际遇到的块计入重数有界。若只需较小 $z$，原来的 $A$ 已给 (3)。可同时并上原平方估计的盘。这证明断言。

本步只改善水平功及链位移所用的幅度。按 (3) 在完整的连续干净段应用 [MarkedWork (1)](MarkedWork.md)，与 MiddlePower §2.1 一样，在最上、最下各留有界行按 $2H Z'$ 的积分法计费，$H=C L^{1/7}m^j$。以 $B_l\ge1$ 表示各块的新盘费，$Q_l$ 是盘外格邻平方和，则
$$
  \mathcal H_l\le C(T_l Z'+H^2 X/U),\qquad T_l=B_l H+Q_l,\qquad
                    \sum_l T_l\le C L^2 m^{2z+\kappa+j}.          \tag{4}
$$
对 $Q_l$ 用 (3) 的两倍乘原实际绝对邻差和。所有用 (4) 的开排都在所取两链之间。对其他几何比较可继续用较大的 $A$，与新增删盘相交的层按遇盘层处理。若只取单口，在链上用 [SlidingPorts (2)](SlidingPorts.md) 的横移出盘法及 ChainBlocks 本身的界，仍有 $C H$。

## 3. 外圈指数

将各条功界除以 $P$。原 [InnerGate (9)](InnerGate.md) 的三项依次可用
$$
                j+u+k,\qquad j+u+k,\qquad 1+2j-z+3u.              \tag{5}
$$
后两项按平方后计。实际第一根号是对各块的 $\sqrt{\sigma R Y T_l Z'}$ 求和。用 $Y\le mP$ 和 (4) 给 $-2+(1-2z)+1+u+2z+j+k$，省略 $\kappa$ 和对数。第二根号是 $\sqrt{\sigma R Y H^2 X/U}$ 乘块数，给上述第三项。只替换水平功这一个因子，未小估分排荷载。

对 $z\le.127$，该文 (10)–(15) 仍用原几何界，(11) 的最后一项去掉 $-\beta$。具体地，直接段用新盘和旧幅度，高组其余用 SparseGaps，低组仍按先 SignedShort、再 DoubleTurns 或 SparseGaps 的顺序，门槛 $t=.105,\gamma=.51$。体力按 [ReverseHeights (1)](ReverseHeights.md) 直接计 $O(M/m)$。该文 (4),(5) 的层数仅用带权几何费用。$B_l^2=o(R)$，$Q_l=o(1)$，原 (8) 所有条件不变。$k$ 不变，故其余项不涉及上墙力的放宽。按分界 $\zeta,.02,.055,(.14+\zeta/2)/2,.071,3/28,.114,.127$ 取仿射端点，[有理检查](../certificates/all_pressure.py) 给所有这些指数及 (5) 至多 $-1/2000$。

对 $.127\le z\le.136$，用 InsideCuts §3 的分法，$u=0,t=.081$。同样改 (5) 及短层的平方项 $-2+9z+(1+t)/2$，其余不改。三项 (5) 和这一项都严格小于 $-.003$，未改项见 [原证书](../certificates/inside_cuts.py)。扇区及高度分界的固定倍数变化不影响幂次。保留至多 $3\kappa$ 的删盘余量及固定次对数，合计所有外圈正项、分界单口和指定单口，仍为 $O(m^{-\eta}P)$。这里 $-.0005$ 若为平方后的幂，先开方再扣余量。

## 4. 最内矩形和整合

高度 $\le\rho(b)$ 的首组内，使用 $\chi_b$。$Z'=C L m^{.508}P$。不用原来的 ShallowPower 上端限制，直接把 [MiddlePower §§2–3](MiddlePower.md) 的区间加长到
$$
                       .272\le v\le.444 .
$$
原上端 $O(m^{.700})$ 改为 $O(m^{.728})$。逐条检查如下。

* [AnchoredDisks](AnchoredDisks.md) 的小带求和需 $.432-v<v$，$R=o(U)$，初始大带需 $2v<1$。均成立。$X$ 和 $Y$ 不参与。$H=C m^{-4/7}L^{1/7}$。
* [AnchoredGaps (3)](AnchoredGaps.md) 需 $.432-v<.864-4/7$。其余幂次检验不变，$\sum e_i=O(m^{-.511})$。每组保留坏层数 $O(Lm^v)$。局部体力 $O(Mm^{-.136-v})=O(m^{.481}P)$。
* [MiddlePower (5)](MiddlePower.md) 的根号项除以 $P$ 再平方，指数为
$$
 -2+\max(2-v,\,2(v+\zeta)+.508)
            +\max(v+\zeta-4/7+.508,\,2-8/7-.864)<-.06 .
$$
非根号项仍至多 $-.003$。两端点检查足够，因为该式是仿射函数的最大值。按 $O(L)$ 个高度组求和。
* 高度 $\le C m^{.556}$ 的带用 [TieredRefill](TieredRefill.md) 和 [LowPower §§2–3](LowPower.md) 的**截断正功估计**，不调用其配给结论。$H Y\le C L^{1/7}m^{1-4/7}P=o(m^{.508}P)$。此时在 SignedPorts (1) 可取 $(a,\rho)=(b,\rho(b))$，体力 $O(M b^3)=O(m^{.481}P)$，乘 $H$ 仍有余量。$O(L)$ 个分界和指定单口仍由 $C H Z'$ 控制。

各自只需几何、实际平衡、给出的 $X,Y,M$ 上界，未使用 (1) 或先假设反力很小。所得首组费用也是 $O(m^{-\eta}P)$。每对的较外截断部分已在 §3 逐环计过。得 (2)。

最后在 [FirstUnit §2](FirstUnit.md) 的整宽竖平衡中，以 (2) 计坏层和余口。链和好层的体力用 [ReverseHeights (1)](ReverseHeights.md) 与最近格唯一性，总计 $O(M/m)$。好层其余付 $O(Y/m)$。最外高度、横段仍用 [ShellPressure (5)](ShellPressure.md)，$O(m^{-1+7\zeta}Y+m^{-1+16\zeta}X/m^2)$。用 $B_x\le\sum r_P+F+\ell Y$ 及端链弯曲功至少 $2\sigma r_P$，得
$$
          X/m^2\le C[m^{-1+7\zeta}Y+m^{-\eta}P] .
$$
吸收右端的 $m^{-\eta}X/m^2$ 即给 $X\le C(m^{1.1109}M+m^{1+7\zeta}Y)$。

若 $\epsilon<7\zeta$，仅需把上面**最外**界面再延至半径 $\asymp m^{-\zeta'}$，$0<7\zeta'<\epsilon$，并补上两界面之间的环。可保持 $b$ 和其余分界不变。在这些环用 [ShellPressure §4](ShellPressure.md) 的同尺度固定个矩形，$U\asymp ma,\ R\asymp ma^2$，离孔 $\ge c a^2$，$a\gtrsim m^{-\zeta}$。为同时处理延伸至固定小半径的情况，用 [GrowingFace (1)](GrowingFace.md) 和 [StartingCuts (1)](StartingCuts.md) 得局部截力加体力 $\le C L m^{.889}P$。取横半径 $a$、高度 $4\rho$，侧块余量 $\gtrsim a^2$，该文 $\Lambda\le C m^{4\zeta}$，末项至多 $C m^{8\zeta} P$。$A\le C m^{-1+4\zeta}, B\le C m^{3\zeta}, Q\le C L m^{-1+6\zeta}$。用 [SlidingPorts (1)](SlidingPorts.md) 的直接界，非根号项除 $P$ 至多 $C L^2 m^{-1+8\zeta+.889}$，根号平方项至多 $C L^2(m^{-1+12\zeta+.889}+m^{-1+9\zeta})$，这里用了 $Y\le mP,\ X\le m^2P$。这些新环及其余口合计仍为 $O(m^{-\eta}P)$。外部用 $\zeta'$ 的原界即可。这也说明 (2) 可以延至任何充分小的固定半径，只要截断和高度按同一倍增规则，常数允许依赖该半径。$\square$
