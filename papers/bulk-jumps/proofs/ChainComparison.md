# 三窗消元后的孔尖错位与真实链功

以下把用户九窗口札记第 4 节的拼排检验做到底。即使整数排数有完全相同的加权和，承受几乎全部横压力的排也不能按这些权重对齐。真实接触的三窗导数在保留横力的高度信息后有下界。只看值函数可观察到的标量导数仍允许抵消。

## 1. 选取相隔确定比例的孔带

**定理 1**　任意充分小但固定的 $\tau>0$，取 $I=[\tau/2,2\tau]$。对任意固定 $r,Q\ge1$，可按 [NineGrids 定理 1](NineGrids.md) 取 $9r$ 个网格，再按下标模 $r$ 分成 $r$ 组。记 $m$ 为其中最小网格，$m\asymp\sqrt n$。对每一组的任意三个下标 $i<j<k$，用该文 (1) 的 $\lambda,\mu$。对各自在 [AllClean (1)](AllClean.md) 中任一正则红色高压位置，取任一实现红色的平衡、密墙水平的定向，在 [OrderedPower](OrderedPower.md) 的两尖第一组内各任取一条最短链，格排号记 $J_a$。令 $k_a$ 为所在网格的竖向整数参数。则
$$
 \begin{split}
 U_a&=\alpha|J_a-k_a/2|,\qquad
 U_j-\lambda U_i-\mu U_k\ge c m\sqrt\tau ,\\
             &|J_j-\lambda J_i-\mu J_k|\ge c m\sqrt\tau .          \tag{1}
 \end{split}
$$
两式都允许独立反射 $J_a\mapsto k_a-J_a$。还可以将 $U_a$ 换成任一链点的实际物理纵坐标到中心横线的距离，或该窗**右墙全体反力的加权平均距离**，其中每窗除以自己的右墙总力。

**证明。** 采用 NineGrids 的 $b,A$。可取 $A\asymp br/\tau$ 使
$$
                       \tau/100\le r\log\rho\le\tau/80 .
$$
为避免在 $\tau$ 后任取 $Q$ 带来的步长问题，可把 $b$ 再乘正整数，再取 $A$。事实上可令 $A$ 在一个给定剩余类中趋于无穷，$b$ 为允许的固定倍数，取到最邻近 $A\tau/(360\sqrt3 r)$，即有 $r\log\rho\to\tau/90$。在该构造 $L=9r$ 中，
$$
   \log(w_j/D)=\left(j-\tfrac{L-1}2\right)\log\rho+
                      \tfrac{b(L-1)}2\log(1-12/A^2).
$$
后项可取绝对值小于 $\tau/1000$。种子孔面积取在 $\tau$ 的小邻域，像区间都严格落在 $I$ 内，仍取两两分离。因种子实际误差为 $O_{A,b,L}(n^{-1})$，组内不同网格满足
$$
       c\tau m\le|m_i-m_k|\le C\tau m.
$$
所有常数可独立于 $r,Q$，充分大点数的门槛可依赖于它们及 $\tau$。用双曲正弦或其级数展开，$\lambda,\mu\ge c>0$，$\lambda+\mu=1+O(\tau^2)$。

记 $f_a=\sqrt{m_a^2-\alpha n}$。$f_a\asymp m\sqrt\tau$ 且 $f_k-f_i=(m_k^2-m_i^2)/(f_k+f_i)\ge c m\sqrt\tau$。用 $\lambda m_i+\mu m_k=m_j$ 得
$$
 \begin{split}
 f_j^2-(\lambda f_i+\mu f_k)^2
    &=\lambda\mu\big[(f_i-f_k)^2-(m_i-m_k)^2\big]\\
    &\qquad +\alpha n\big[(\lambda+\mu)^2-1\big]
             \ \ge\ c' m^2\tau .
 \end{split}                                                       \tag{2}
$$
最后两笔可能的负项只有 $O(m^2\tau^2)$。除以两项的和得一次量的下界。

由 [SlitTables 引理 2 证明](SlitTables.md)，当前孔的单位轴向半径是 $\sqrt{(1-\alpha n/\ell_a^2)/\pi}+O(\tau^{3/2})$。这是极径波动 $O(\tau^{3/2})$ 的结论。$m_a-\ell_a=O(m^{-2})$，$\ell_a-\alpha k_a=O(m^{-1})$。由第一组的高度范围及 [ChainBlocks (6)](ChainBlocks.md)，
$$
               U_a=f_a/\sqrt\pi+O(m\tau^{3/2})+o_\tau(m).
$$
这里最后一项含 $O(m^{1-.254})$。同式对链点实际距离成立。由 OrderedPower (2) 及 $r_P$ 的墙端定义，各窗右墙总力中 $1-O(m^{-\eta})$ 由这些链的右端承担，$\eta=1/10000$。其余高度有 $O(m)$ 界，故右墙平均也满足此式。先定充分小的 $\tau$ 再增大 $n$，(2) 给 (1) 首式。因 $k_j=\lambda k_i+\mu k_k$，先减去各自的 $k_a/2$，再用三角不等式即得第二式。$\square$

**后果。** 假设试图将两侧窗的受力排与中窗的受力排按整数份数匹配，允许把右墙反力分别归一、再任意耦合三个概率分布。每个边际只有 $O(m^{-\eta})$ 的质量在第一组以外，故联合分布中除 $O(m^{-\eta})$ 外都至少错开 $cm\sqrt\tau$ 排。若位置按实际墙端高度计，结论相同。此项禁止按全局排号作小误差的拼接。没有排除把每窗孔尖先独立平移后比较局部接触的办法。

## 2. 真正接触的三窗导数

在定理 1 的三窗内假设内部无跳，取 [NineGrids §3](NineGrids.md) 的共同得分变量 $0<y<z$。令 $S$ 为任一三个窗均是红色正则高压的可测子集。记
$$
 \beta_i=\lambda,\quad\beta_j=-1,\quad\beta_k=\mu,\qquad
 C_a=\sum_P r_P,\qquad K_a=\sum_d s_d ,
$$
$K_a$ 用 OrderedPower (1) 的障碍配给，$d$ 是链序号。取可测的红色见证。下述纯反力公式可以先取半代数选择，用含 $K_a$ 的式子时也可逐点用一致误差。若须对 $K_a$ 积分，可在固定 $n$ 下逐个试取所有可能的链段、保留的相邻带及当前格标号。对给定的这些有限数据，配给只用有限和、比较及截断，$T,A$ 由有限图确定。选择使 (1) 配给界及障碍要求成立的首份数据即可。此处配给界指 OrderedPower (1)，取足够大的统一常数。

在任一实际最短链 $P$ 上用单位接触步 $(a_e,b_e)$。$a_e>0$，闭约束和活跃集在所取正则选择上固定。以物理长度写，有
$$
 \begin{split}
       \sigma_a&=\sum_{e\in P}(1-\sqrt{1-b_e^2}),\\
       \sum_{e\in P}\frac{b_e}{a_e}\frac{d b_e}{dy}
                &=\frac{\ell_a}{n p_a}
                    \qquad\text{几乎处处}.                       \tag{3}
 \end{split}
$$
事实上每个保持活跃集的局部 $C^1$ 最优选择都满足第一行，因为步数为 $m_a$，横投影相加精确等于 $\ell_a$。微分再用 [NineGrids (2)](NineGrids.md) 得第二行。选择存在性同 [FirstUnit §1](FirstUnit.md)。不需要对给定的任意可测选择直接微分。没有使用非接触的整排。

以 $D_a$ 暂指 $C_a$ 或 $K_a$。有一致积分估计
$$
 \int_S\left|\mathcal R_{ijk}'-
    \frac{2}{n g_j^2}\sum_{a=i,j,k}\beta_a\frac{\ell_a}{D_a}\right|dy
             \le C m^{-\xi-\gamma},\qquad
 \gamma=\begin{cases}\nu-\omega&D_a=C_a,\\
                        \eta&D_a=K_a .
        \end{cases}                                               \tag{4}
$$
由 OrderedPower (2)，各项更换的误差至多为原项模乘 $C m^{-\gamma}$。去掉系数后，$\ell_a/(ng_j^2p_a)=(g_a^2/(2g_j^2))\,dE_a/dy$，其绝对积分由各自窗宽控制。因而 (4) 桥接的是**倒数**，不以压力积分代替倒数积分。

## 3. 保留高度后没有抵消

记 $\pi_a(y)$ 为真实右墙反力除以 $B_{x,a}$ 后按 $\theta=|Y/\ell_a-1/2|$ 分布的概率测度。令
$$
          \Lambda_y=\frac{2}{n g_j^2}
           \sum_{a=i,j,k}\beta_a\frac{\ell_a}{p_a}\,\pi_a(y).
$$
$\Lambda_y$ 的总质量即 $\mathcal R_{ijk}'(y)$。存在一个**与 $n,y$ 无关**的连续分段线性函数 $\psi$，$|\psi|\le1$，使得在 $S$ 上
$$
 \boxed{\quad
  \int\psi\,d\Lambda_y
      \ge (1-Cm^{-\eta})\frac{2}{ng_j^2}
                    \sum_{a=i,j,k}|\beta_a|\frac{\ell_a}{p_a}
                   \ge c_\epsilon m^{-1/8-\epsilon}
       \quad}                                                     \tag{5}
$$
对每个固定 $\epsilon>0$ 成立。特别地，$S$ 上的同一积分还有下界 $c_\epsilon |S|m^{-1/8-\epsilon}$，上界 $C m^{-\xi}$。

**证明。** 构造定理 1 网格时再缩小种子的 $I_0$。组内三个像区间有间距 $\ge c\tau$，因相应 $\log w$ 相差至少 $\tau/100$。通过 $b\mapsto\sqrt{b/\pi}$ 后相隔 $\ge c'\sqrt\tau$。由第 1 节第一组各自的实际 $\theta$ 与这些区间的距离为 $O(\tau^{3/2})+o_\tau(1)$，故可取固定不交的扩大闭区间。在左右窗的区间取 $\psi=1$，中窗取 $-1$，间隙线性相接。三个测度各自落入本区间的质量至少 $1-Cm^{-\eta}$，得第一个不等式。由 [EighthCut (2)](EighthCut.md)，$B_y\le m_a^\omega$ 时 $p_a\le C_\epsilon m^{9/8+\epsilon}$，且 $ng_j^2\asymp1$，得第二个不等式。上界仍由各窗宽度。$\square$

**边界。** 函数 $\psi$ 非常数。没有证明 $\int\psi\,d\Lambda_y$ 是无权残差的导数。即便 (5) 的下界成立于整个正长度集合，$1/8>\xi$，也没有与窗宽矛盾。只靠排数关系、链的存在和墙端分布，不能把空间积分的下界自动转回 $|\mathcal R'|$。还需要限制重心各自平移后的实际传功、整体压力的大小，或利用全局目标函数的其他限制。

## 4. 只检查真实水平链仍不够

以下模型只实现全部水平链及链上的竖向外载。它没有实现开带内的接触、体力或真实得分最优性。它比札记中的标量模型多要求准确的单位接触、上限 $p\lesssim m^{9/8}$、每个受力排的位置和单口截力的幂次。

取任一上面网格族，选 $1/9<d<.119$。设 $P=m^{1+d}$ 对全部网格相同。对 $0\le y\le z$，取各自的起始物理长度 $\ell_a^0$，令
$$
       \ell_a(y)=\ell_a^0-\frac{m_a}{nP}y,\qquad
       p_a(y)=P\ell_a(y)/m_a .
$$
由 (2) 中用过的整数关系，所有三元组同时有 $\mathcal R'\equiv0$。各窗 $E_a$ 的增量 $O(m^{-d})$ 严格小于可用窗宽，$p_a\asymp m^{1+d}$。这里人为规定标量分数下降 $ny$。

每窗取 $N=\lfloor\sqrt{m_a}\rfloor$ 条链，取最接近**起始**上尖的上方长排，往上每隔四个格排放置一条。各链从左墙开始，除了中间两步，均用 $(1,0)$，中间两步依次为
$$
         (a_*,b_*),\ (a_*,-b_*),\qquad
         a_*=1-\sigma_a/2,\quad b_*=\sqrt{1-a_*^2}.
$$
$\sigma_a=m_a-\ell_a(y)$，全程 $a_*>0$，$b_*\asymp m^{-1}$。因此每步长一，终点正好在右墙，链间及链内非邻点距离严格大于一。相对起始尖高的偏离为 $O(m^{-1/2})$（单位方形）。若以当前连续孔为准，半径的改变量也是小量。具体地 [HoleWidth](../../paths/HoleWidth.md) 的势比较给固定正孔紧带内轴向半径关于孔面积的局部 Lipschitz 界，而当前孔面积变化为 $O(m^{-3-d})$。也可逐个 $y$ 重选一批排号，这时对 (3) 只需每个位置的局部选择。

每条链取常横流 $r=p_a/N$，墙力均取 $r$，边荷载为 $r/a_e$。在折起尖点施竖直向下载荷 $2r b_*/a_*$，左右两个邻点各施向上载荷 $r b_*/a_*$。各点精确平衡，单侧外载总量为
$$
          2r b_*/a_*\asymp m^{-1/2+d}.
$$
此量与 InnerGate (2) 的幂次区间相容，因 $P_*\asymp m^{-1+d}$。竖功为 $2r b_*^2/a_*=(2+O(\sigma_a))\sigma_a r$。同一开带两边的外载总量相等，竖功可以逐带为正。起伏高度和它的导数在每条链上精确满足 (3)。

此例没有将一条链的外载通过开带传给下一条。恰好这个缺口涉及非晶格顶点、真实传力和最优性。不能用它声称有一份可行的方形平衡，更不能声称多个无跳窗口真实存在。故不继续只按两轴整数数目和完整链长度拼排。
