# 每个点数都必须由上墙大反力或真跳承担第一段损失

本篇消去 [TipBalance](TipBalance.md) 所需的密度一筛选。采用 [AllClean](AllClean.md) 的同点数开窗，$mg$ 只要求在任意固定正紧带内。上墙指按密墙定向之后的上侧。

## 1. 固定外部完整时的逐点估计

用 [AllPressure](AllPressure.md) 的几何、实际平衡及记号，特别是
$$
  X=B_x+F,\quad Y=B_y+F,\quad
      P=\max\{X/m^2,\ M/m^{.889},\ Y/m\},\qquad \eta=1/10000.
$$
取充分小的固定 $a_*>0$，令 $\mathcal P$ 为全部最短左右贯穿链（包括含零荷载边的链）。令 $D$ 表示孔在 $w$ 坐标中的半高。$b_e$ 是接触的物理竖向分量。

**定理 1**　存在固定 $h_*,\delta>0$，使得在距当前孔至少 $h_*$ 处有完整格匹配及 $O(1/m)$ 物理误差（包括墙角）时，
$$
 \boxed{\begin{aligned}
 \sum_{P'\in\mathcal P}\ \
  \sum_{\substack{e\in P'\\|\xi_e|\le a_*/4\\||w_e|-D|\le\delta}}
      l_e b_e^2 &\le C m^{-\eta}P,\\
 \sum_{P'\in\mathcal P}\sum_{e\in P'} l_e b_e^2
                          &\le C(Y/m+m^{-\eta}P),\\
 X&\le C(mY+m^{1.1109}M).
 \end{aligned}}                                                   \tag{1}
$$
常数允许依赖固定几何和完整性常数。尤其当 $M\le C m^{-.111}Y$ 时，第一行右侧至多 $C m^{-1-\eta}Y$，并有 $X\le C mY$。

**证明。** 按 TipBalance §2 把横半径加倍到 $a_*/2<a\le a_*$，高度半径 $4\rho=c_*a^2$，水平截断 $\psi$，两尖分别处理。$h_*,\delta$ 用该文选择，确保所有固定翼段、向墙延拓及稍大工作区的完整性。用 [AllPressure (2) 及末段](AllPressure.md) 的固定半径版本计入所有坏带和单口，费用至多 $C m^{-\eta} P$。链上和未丢弃好带开部的实际位移体力项合计 $O(M/m)$，因所用是共同最近格标号，[ReverseHeights (1)](ReverseHeights.md) 可用在全体点。

为核查好层，保留 $P$，不先假设 $X=O(mY)$。固定半径下 [GrowingFace (1)](GrowingFace.md) 和 [StartingCuts (1)](StartingCuts.md) 给两尖的局部竖力加体力
$$
        Z_J\le C(M+X/m^2+m^{-4}Y)\le C m^{.889} P .
$$
侧区可用 $A=C/m,\ B=1,\ \Lambda=O(1)$。按 [MarkedWork (1)](MarkedWork.md) 在两翼有限个内矩形，$Q\le C/m$，故两翼水平平方功及水平截断交叉项分别至多
$$
       \mathcal H_0\le C(Z_J/m+X/m^3)\le C m^{-.111}P,\qquad
       C m^{-2}\sqrt{mX\mathcal H_0}\le C m^{-.555}P .           \tag{2}
$$
每条相关的水平步都允许在 (2) 使用，不须整排带力。

沿用 TipBalance §§4–5 的两翼横移平均 $c_j^\pm$ 和逐排校正 $c_j$。短排用相邻长排及斜步均值比较，长排沿翼走到实墙，得该文 (9) 的 $\sum |c_j|\le C/m$。缺接触排的横流至多 $C Z_J$，满接触排横移单调，故 (11) 仍只费 $C(Z_J/m+\mathcal H_0)$。这一步需实际两翼，不能从只知中央有序直接推出。以 $\psi(U-c_j,V)$ 测试开部时，端口的横向误差 $O(m\sigma Z_J)$，斜边校正费 $O(Z_J/m)$，体力多付 $O(F/m)$，横截断费用用 (2)。$F\le C M$，以上全为 $O(m^{-.111}P)$。在各链测试 $\psi V$ 合并好层、坏带和余口，得第一行。

未由这两个截断计入的链段都有固定孔外余量。按 [LocalEnvelope (1)](LocalEnvelope.md) 包括墙版用有限个 $r\asymp m$ 的矩形覆盖，总费用 $O(Y/m+(X+Y)/m^3)$，故得第二行。最后 $2\sigma\sum r_{P'}$ 不超过此全链功，$B_x\le\sum r_{P'}+F+\ell Y$。在 $X/m^2\le C(Y/m+m^{-\eta}P)$ 中吸收含 $X$ 的项即得最后一行。$\square$

## 2. 同一 $n$ 的多窗积分

取 $.111<\nu<\xi<\kappa<1/9$。用 [AllClean 定理 1](AllClean.md) 的 $\mathcal M_n$、内部开子窗 $(s_m,t_m)$ 与各自的起始损失 $a_m$。此处 $s_m,t_m$ 是能量。令 $z=z_{h_*}>0$，对每个窗只看相对损失 $0<y=\mathfrak l_m(E)-a_m<z$，以 $\mu_m$ 计该范围内在开窗正则点的归一化连续下降。约定真跳只计开窗内部且只计被跳过的损失区间与 $(0,z)$ 的交长，合计为 $J_m^{\rm mass}$。则
$$
                    z=\mu_m((s_m,t_m))+J_m^{\rm mass}.           \tag{3}
$$
这使用 $s_m$ 处闭值及右迹相同，$t_m$ 处已超过首单位，见 [CommonLayers](CommonLayers.md)。端点跳幅未计入。

**定理 2**　在所有选出窗口之和上，至多 $C n^{-(\xi-\nu)/2}$ 的连续损失之外，每个正则层的每个全局最优者和每份真实得分平衡都有
$$
  \boxed{\quad p>m^{1+\nu},\qquad
          B_y\ge c_*p/m\ge c_*m^\nu,\qquad
      \sum_{{\rm tip\ chain\ edges}}l_e b_e^2
                     \le C m^{-1-\eta} B_y .\quad}                \tag{4}
$$
求和如 (1) 第一行。$c_*>0$ 为固定常数。若要无前置常数的 $B_y>m^\nu$，把高压门槛换成任意略大的指数再应用即可。各窗中每一跳的闭值最优者若位于该得分段（含起点），其每一份非零自应力也有 (1)，此时 $M=F=0$。

在正则层上令 $\underline B_y(E)$ 为这些平衡与最优者、合格轴序上 $B_y$ 的下确界。只在所取范围中定义，积分时其余处置零。对各窗任意可测能量集 $A_m$，
$$
 \sum_m\mu_m(A_m)\le C n^{-(\xi-\nu)/2}
                        +C\sum_m\int_{A_m}\underline B_y(E)\,dE.   \tag{5}
$$
同样，上墙反力小于 $c_*m^\nu$ 的可选正则层的总损失至多 $C n^{-(\xi-\nu)/2}$。

**证明。** 全部正则层有完整性，故定理 1 适用。由 AllClean (2) 只需看 $p>m^{1+\nu}$。$M+F\le C$，用 $p=B_x+B_y-F_n/n^2$ 和 (1) 末行得 $p\le C(m^{1.1109}+m B_y)$，首项可吸收。于是在这些平衡中 $M\le C m^{-.111}Y,\ Y\le C B_y$，代入 (1) 首行。压力换元为
$$
            \frac{d\mu_m}{dE}=\frac{n g^2}{2(m-Eg^2/2)}p
                                  \le C p/m ,
$$
仅在所取正则层上书写。得 (5)。所用下确界为可测值，因为固定 $m,n$ 后可对半代数实际最优图和非负平衡用投影。这里无需用随 $E$ 变化的孔来判定轴序。完整外框保证密墙距墙 $.1$ 物理单位内有 $m+O(1)$ 个原点，疏墙只有 $m/\sqrt3+O(1)$ 个。可用 $3m/4$ 作固定阈值。$\square$

**对九窗口。** 在有界跳数的反设下，[NineGrids](NineGrids.md) 给定任意多组无跳的九个同范数窗口。由 (3)–(5) 及 [CommonLayers (5)](CommonLayers.md)，除去总长 $O(n^{-(\xi-\nu)/2})$ 的共同相对得分层例外后，可对每一组的九窗同时要求 (4)，包括任意等差三元组。这是全体点数的必要条件。上墙积分在不同构型间还没有总上界，(5) 不能单独推出其中必有真跳。
