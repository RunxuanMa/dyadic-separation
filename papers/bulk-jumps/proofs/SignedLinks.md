# 含四个负步的有限格定位与严格增距的必要条件

在参数 47 的 $(-1,4)$ 轨道少一点。用 [SignedFour](SignedFour.md)、[SignedSimplex](SignedSimplex.md) 的间距 $t_4$、常数和相位。以下是对 [TwoAtoms §5](../../paths/TwoAtoms.md)、[StrictLinks](https://github.com/RunxuanMa/dyadic-separation/blob/1a5131f/papers/paths/StrictLinks.md) 的有符号推广。我们要保留趋于零的参数，尤其当严格增距比 $k$ 的任意给定负幂还小时。

## 1. 结论

设 $Y$ 为一列单空位匹配构型，间距至少 $t_4$，分数 $R_0+G+o(1)$。按 SignedFour 定理 2 和 SignedSimplex 定理 1 取方形对称和子列。现在空位是最近方心标号，反射后的四个标号组成 $\mathcal S$，极限位置 $S=\{\pm a,\pm b\}$。正位置集合为 $\mathcal P=\{\pm x,\pm y,\pm Y_0,\pm X\}$，用 $Y_0$ 表示 SignedSimplex 的 $Y$ 位置，以免和构型混淆。

用 [FourOrbits §2](../../paths/FourOrbits.md) 含墙切向项的离散原函数 $P_m$，单位两周期环面上的物理位置记为 $\pi(m)$。$A=K+O(1/N)$ 是 SignedFour (4) 的实际步重，$u=\ell t_4$。

**定理 1**　可以选八个正步中心
$$
             m_x,\ m_y,\ m_{Y_0},\ m_X,\quad
                -1-m_x,\ -1-m_y,\ -1-m_{Y_0},\ -1-m_X
$$
组成 $\mathcal M$，其相位分别趋于所标位置，物理极限全在 $\Phi$ 的极小点集内。记
$$
  x_k=(m_x+1/2)/N,\quad y_k=(m_y+1/2)/N,\quad
  Y_k=(m_{Y_0}+1/2)/N,\quad X_k=(m_X+1/2)/N
$$
并在 $(0,1/2)$ 取代表。则
$$
 \begin{gathered}
                 y_k-a\gg1/k,\qquad b-Y_k\gg1/k,\\
   d_1=T-N(x_k+y_k),\quad d_2=T-N(1-X_k-Y_k),\quad
                   d_0=T-N(X_k-x_k),\\
                    d_0,d_1,d_2\ge-O(1).                           \tag{1}
 \end{gathered}
$$
若间距每次都严格大于 $t_4$，有
$$
                       \min_{i=0,1,2}|d_i|=O(1).                  \tag{2}
$$
所以在 SignedSimplex (3) 的三个面外，连趋于对应常数项的严格序列都不存在。即使在这些面上，(2) 也比极限相位的等号强。

令 $C_j\in\{j-1,j\}$ 对 $j\in\mathcal S$ 任意选取。得分有上界
$$
      S(Y)\le R_0-\frac{nBA}{4\ell}
            \left(\sum_{m\in\mathcal M} P_m
                              -\sum_{j\in\mathcal S}P_{C_j}\right)
                               +o(1/k).                            \tag{3}
$$
$\gg$ 在这里表示正的常数倍下界。以下证明中的常数允许依赖于抽出的极限相位组。

## 2. 有符号的有限误差

按 [FourTangent §2](FourTangent.md) 恢复墙法向为零，用 SignedFour (4) 的精确基底 $J,\bar J$ 表示位移为 $B(J f_i+\bar J f_{Ti})$。在四个空标号令 $f_j=(f_{j-1}+f_{j+1})/2$，仍为奇函数。记
$$
 \begin{gathered}
       x_i=f_{i+1}-f_i+4A/N,\qquad \mathcal E=\bigcup_{j\in\mathcal S}\{j-1,j\},\\
       H_i=\sum_{h=0}^{T-1}x_{i+h}-A,\qquad Y'_i=H_i+x_{i+T},
       \qquad g(v)=v(A-v),\\
       \Delta=N(\operatorname {sep}_{\rm phys}(Y)^2-u^2)/(2B)\ge0 .
 \end{gathered}
$$
此处带指标的 $x_i$ 是格步质量。$\sum x_i=4A,\ x_{-1-i}=x_i$。由 [AllLevels §4](../../paths/AllLevels.md)、TwoAtoms (6) 的精确边长展开，
$$
 \begin{split}
         N d'_i x_i&\ge\Delta+\theta'_k g(H_{Ti})
                              \qquad(i\notin\mathcal E),\\
      Y'_i+Y'_{Ti}&\ge-O(1/N)((Y'_i)^2+(Y'_{Ti})^2)
                              \qquad(i\text{ 为普通水平起点}).
 \end{split}                                                       \tag{4}
$$
$d'_i=1+O(1/N),\ \theta'_k\to\theta$。第二式只用于完全在开反射块内且两端保留的横步。在任一固定步数的连续串内，充分大时至多略去有界个，界与固定步数无关。

由 SignedFour 等号条件和 SignedSimplex，$\Delta\to0$，$\sum|x_i|=O(1)$，且
$$
 \sum_i x_i\delta_{i/N}\ \rightharpoonup\
    K\left(\sum_{p\in\mathcal P}\delta_p-\sum_{s\in S}\delta_s\right).
$$
这里从投影换到精确基底只改变有界原函数 $O(B)$，空标号处的补定义只改动四处。故分布极限不变，常数项 $4A/N$ 在极限中给出同一个 $r_4\,dt$。总变差也可直接用 (4) 的单步下界和四对例外步得到。

记 $\mathcal A=\mathcal P\cup S,\ \mathcal B=\mathcal A\cup(\mathcal A-z)$，即使同相抵消也保留相应位置。$\mathcal B$ 外的低、高段分别为极限窗值零、$K$ 的集合，记作 $\mathcal L,\mathcal H$，$|\mathcal H|=1/K$。在各段内部的紧集上 $H_i,Y'_i$ 一致收敛至所说极限。确实，避开 $\mathcal A$ 的端点可略作移动，用非例外步 $x_i\ge-C/N$ 和弱收敛夹逼。特别地 $\sum |g(H_i)|=o(N)$。

给 $\mathcal A$ 的**不同**位置 $p$ 取半径固定且足够小、闭包两两不交的开弧 $I_p$，并集 $I$ 长度小于 $1/4$。令 $b_p=\mathbf1_{\mathcal P}(p)-\mathbf1_S(p)$，
$$
 \mathcal D=\Delta+\frac1N\sum g(H_i)^-
       +\sum_{i/N\notin I}|x_i|
       +\sum_{p\in\mathcal A}\left|\sum_{i/N\in I_p}x_i-b_p A\right| .
                                                                    \tag{5}
$$
$\mathcal D\to0$，由 (4) 得
$$
 \sum_{i\notin\mathcal E} x_i^-=O(\mathcal D),\qquad
        \sum_{Ti/N\bmod1\notin I}|g(H_i)|=O(N\mathcal D).          \tag{6}
$$
推导第二式的正部只需 $T^2=1\bmod N$，以及 $\mathcal E$ 均落入 $I$。

### 把任意远离位置的区间传到外部

对任一紧集 $C$ 避开 $\mathcal A$，都有
$$
                    \sum_{i/N\in C}|x_i|=O_C(\mathcal D).          \tag{7}
$$
对 $t\in C$ 取固定正整数 $p'$ 使 $t+p'z$ 在 $\overline I$ 外。取足够小的邻域 $J$ 避开 $\mathcal A$，且 $J+p'z$ 避开 $\overline I$。在 $J$ 内 $t$ 两侧各取一段小开区间，让它们经过 $h z,\ 0\le h\le p'$ 的平移后均避开 $\mathcal B$。两侧分别选指标 $l,r$，使所有 $l+hT,r+hT$ 处的 $|g(H)|=O_J(\mathcal D)$。其存在性由 (6) 及 $(i/N,Ti/N)$ 联合均匀性给出，因为 $T(i+hT)=Ti+h$，可先要求 $Ti/N$ 在加倍邻域外，再由求和界去掉少数坏点。此处乃至下文，联合均匀性直接由非零固定频率的几何和和 $T/N\to z$ 无理得到。

在所选端点，$H$ 与对应的低、高值 $0,A$ 相差 $O_J(\mathcal D)$。两端所夹区间的质量在同时平移 $T$ 时改变 $H_r-H_l$，极限整数模型乘 $A$ 后的质量也改变对应的高低值之差。这里的整数模型是把质量 $b_p$ 放在每个 $p$，对平移后的区间用极限步长 $z$ 计数。端点留有固定距离，计数稳定。迭代到第 $p'$ 步，实区间在 $I$ 外，模型质量也为零。因此起始区间的实质量是 $O_J(\mathcal D)$，因起始区间无例外步，由 (6) 也有相同的绝对质量界。两侧选择留出 $t$ 的一个固定邻域，有限覆盖证明 (7)。

故在任一避开 $\mathcal B$ 的紧集上，$H_i,Y'_i$ 相对 $0,A$ 的误差一致为 $O_C(\mathcal D)$。只需在 (5) 的整弧质量上用 (7) 处理两端。

### 窗的下界和超过 $A$ 的部分

对所有起点都有固定 $J_0$ 使
$$
        H_i^-\le C\mathcal D+
                  C\sum_{j=0}^{J_0}(|x_{i+j}|+|x_{i+T+j}|).       \tag{8}
$$
这是 TwoAtoms (12) 的同一采样。向前走有界步到一个普通水平起点 $l$，令 $Tl/N$ 落在固定正长度低段的内部紧区间。步数一致有界，因为极限转动无理且略去的例外起点数有界。由 (4) 第二式和 $Y'_{Tl}=O(\mathcal D)$ 得 $Y'_l\ge-O(\mathcal D)$，有界负侧的二次误差可吸收。比较 $Y'_l$ 和 $H_i$ 即可。

本问题还需另一侧。令 $L=1-3z$。在长 $N-T$ 的补弧中放两条不交的长 $T$ 窗，余下的长 $N-3T$ 的段可放在前、中、后三处。总有一处余段避开 $\mathcal E$。事实上三个候选段间两两圆距至少趋于 $z-L$ 或更大，而 $S$ 分为 $\{a,b\},\{-a,-b\}$ 两组，组内距离 $b-a<z-L$。这里 $2L<z$，三个圆周间距的下限也可直接由 $\|z\|,\|2z\|$ 检查。因此由 (6)
$$
       (H_i-A)^+\le C\mathcal D+
                            \sum_{h\in\{-2,-1,1,2\}}H_{i+hT}^- .   \tag{9}
$$
确实，选好余段后，另外两窗的起点分别在右边四种平移之中。用全圈总质量 $4A$ 相减即可。

## 3. 负误差必须在切口附近集中

**引理 2**　在 $\mathcal D>0$ 的子列上，不可能有
$$
  \lim_{\epsilon\downarrow0}\limsup_k
    \frac1{N\mathcal D}\sum_{\operatorname{dist}(i/N,\mathcal B)<\epsilon}
                                      g(H_i)^-=0 .                \tag{10}
$$

**证明。** 假设 (10)。在各 $p\in\mathcal A$ 最近的指标处减去质量 $A b_p$，所得总质量为零。除以 $\mathcal D$，从固定的弧外点开始逐步累积，取每步以前的值。按 (5)、(7)，累积函数在 $\mathcal A$ 外局部有界且局部变差有界，抽取子列使之局部 $L^1$ 收敛到 $f$。记
$$
        \sigma=df\quad\text{在 }\mathbb T\setminus\mathcal A,
              \qquad U(t)=f(t+z)-f(t)\quad(t\notin\mathcal B).
$$
对 $H_i,Y'_i$ 扣掉低、高值 $0,A$ 再除以 $\mathcal D$，在 $\mathcal B$ 外局部有界且局部 $L^1$ 收敛到 $U$。这只用累积函数的端点差，移动端点用局部变差界，网格函数按阶梯函数看待。相应地，
$$
       g(H_i)/\mathcal D\ \longrightarrow\
                   K(\mathbf1_{\mathcal L}-\mathbf1_{\mathcal H})U
                       \qquad\text{局部 }L^1 .
$$
按 (6) 限制到 $Ti/N$ 在 $I$ 外的样本，对绝对值取极限积分只多出因子 $1-|I|$。这是由联合均匀性先对连续近似取极限，两坐标本身都是完整均匀网格。再穷尽切口外的紧区间，得 $U$ 可积。把 $f$ 截断到 $[-P,P]$，其平移差有零均值且绝对值不超过 $|U|$，故 $\int U=0$。

在两因子都属于低段的紧区间乘积上，对 (4) 第二式除以 $\mathcal D$。右端误差为 $O(\mathcal D/N)$，略去的水平起点占比趋零。由同一乘积极限，$U(t)+U(t')\ge0$ 几乎处处于低段的乘积，故 $U\ge0$ 几乎处处于 $\mathcal L$。令
$$
     Q=\int_{\mathcal L}U,\qquad
     \gamma=\lim\Delta/\mathcal D,\qquad
     \beta=\gamma+2\theta K Q .
$$
取进一步子列使极限存在。对 (4) 第一式除以 $\mathcal D$，乘以支撑避开 $\mathcal A$ 的非负连续测试函数，按格点均值求和。$d_i'$ 的误差由 (7) 控制。共轭坐标在 $\mathcal B$ 的固定邻域外用乘积极限，邻域内丢弃正部，负部用 (10)，最后缩小邻域。这给出
$$
                             \sigma\ge\beta\,dt .                  \tag{11}
$$
特别注意，负部的集中假设只用于非例外步。这里即使 $\gamma=0$ 也保留了 $2\theta KQ$ 项。

对于几乎所有高段上的 $t$，在补弧中按 (9) 证明的办法留一个长 $L$ 的空段，避开 $S$，另有两个长 $z$ 的窗。对极限整数模型计算，原窗质量二，另两窗各至少一，空段无负项而全圈共四。故另两窗均在低段，空段也不含正位置，即避开整个 $\mathcal A$。取普通端点，望远镜相加另两窗和空段的 $f$ 增量，由 (11) 得
$$
                          U(t)\le-L\beta\qquad(t\in\mathcal H).
$$
故 $Q=-\int_{\mathcal H}U\ge L\beta/K\ge2\theta L Q$。由 $2\theta L>1$ 得 $Q=\beta=\gamma=0$，且 $U=0$ 几乎处处。无理转动使 $f$ 几乎处处为常数，可先截断后使用此结论。

由 (10) 和局部收敛，$\sum g(H_i)^-=o(N\mathcal D)$。故 (4) 给出非例外步负部总和 $o(\mathcal D)$，结合 $\sigma=0$ 得到 (7) 在任一紧集上改进为 $o(\mathcal D)$。在 $I_p$ 两端附近，累积函数收敛到同一常数且振荡趋零，故该弧质量是 $A b_p+o(\mathcal D)$。这与 (5) 矛盾。$\square$

**推论 3**　$N\mathcal D=O(1)$，且 $\sum_i |g(H_i)|=O(1)$。

若 $N\mathcal D\to\infty$，则对任意起点集 $E$，(8) 给出
$\sum_{i\in E}H_i^-\le C|E|\mathcal D+O(1)$。在 (9) 中也可用此式。两者合计即得 (10)，矛盾。由 (6) 在共轭坐标离开 $I$ 时的绝对和界，以及这些样本沿指标圆有界间隔，得全圆绝对和有界。最后一步用 $H$ 的总变差至多 $2\sum |x_i|$，每个格点与附近样本比较，单个差分只会用有界次。$\square$

## 4. 在有限格取回正质量

仅知 (5) 控制的是每个位置的净质量。若 $p\in\mathcal P\cap S$，此净质量趋于零，须在有限步内把负的一份取出。下面保留 $\mathcal D$ 因子，不加 $1/N$。

**引理 4**　存在固定正整数 $J_1$，令 $B_j=[j-J_1,j+J_1)$ 为整指标段，$j\in\mathcal S$，则
$$
                       \sum_{i\in B_j}x_i\ge-A-O(\mathcal D).       \tag{12}
$$

**证明。** 先在 $j$ 左侧有界步处选 $l$，使普通水平窗 $Y'_l\ge-O(\mathcal D)$，与 (8) 的采样完全相同。再在右侧有界步处选 $r$ 使 $H_r\le A+O(\mathcal D)$。以下给出第二个选择的细节。

在 $[r+T,r+N)$ 中放两个长度 $Z=T+1$ 的水平窗。长 $N-T-2Z$ 的余段可放在第一窗之前或两窗之间，并使余段到全部空位有正的相位距离。事实上对极限 $s_0=\lim j/N$，若 $s_0=a,1-b$ 就留 $[s_0+z,s_0+z+L]$，若 $s_0=b,1-a$ 就留 $[s_0+2z,s_0+2z+L]$。四个区间到 $S$ 距离都大于 $.01$，见 [signed_simplex.py](../certificates/signed_simplex.py)。

两个水平窗的起点形如 $r+hT+h'$，其中 $h,h'$ 为固定整数。其共轭相位为 $Tr/N+h/N+h'T/N$。可使这两者同时在低段的内部紧区间中，因为高段长度仅为 $1/K<1/2$，去掉全部切口仍有一个正长开区间可用。让 $r$ 从 $j+2$ 起在固定有限步内变化，由无理转动有足够多的命中，能同时避开两窗的非普通起点。因此两个 $Y'$ 都至少为 $-O(\mathcal D)$，余段由 (6) 给出相同的质量下界。用全圈总质量相减即得所需 $H_r$ 上界。整个选择不要求 $r$ 对应的横步本身可用。

此时
$$
             \sum_{i=l}^{r-1}x_i
                   =Y'_l-H_r+\sum_{i=l+T+1}^{r+T-1}x_i
                   \ge-A-O(\mathcal D),
$$
最后一段在任何缺口之外。令 $J_1$ 足够大，一致包含上述区间，增加的步也不属于 $\mathcal E$。由 (6) 得 (12)。$\square$

在每个 $B_j$ 内清零，把该段的原总和加 $A$ 全放到 $C_j$，其余位置保持不变，得 $\widetilde x$。四个 $C_j$ 暂取使反射对称的选择。由 (6)、(12)，$\sum \widetilde x_i^-=O(\mathcal D)$，每个 $I_p$ 内总质量为 $A\mathbf1_{\mathcal P}(p)+O(\mathcal D)$。故有非负阵列 $b_i$，只在八个正位置的弧内有质量，各弧质量 $A$，并满足
$$
                         \sum_i |b_i-\widetilde x_i|=O(\mathcal D).
                                                                    \tag{13}
$$
可取正部后分弧正比例缩放，保留反射。

## 5. 中心、一阶矩和有限得分

在每个正弧选 $b_i$ 的中位指标 $m$，反射成对选择。则
$$
                \sum_m\sum_{i/N\in I_{p(m)}}
                          (|i-m|_N-J_2)^+ b_i\le C N\mathcal D     \tag{14}
$$
对某个固定 $J_2$ 成立，$p(m)\in\mathcal P$ 为相应极限位置，$|\cdot|_N$ 为圆周指标距离。

给出 [TwoAtoms (13)](../../paths/TwoAtoms.md) 的取样在有压缩段时的修改。令 $F(i)$ 为正弧内第 $i$ 步之前 $b_i$ 的累积，弧外为零。则
$$
       \operatorname{dist}(F(i+T)-F(i)-H_i,A\mathbb Z)=O(\mathcal D)
$$
只要 $i,i+T$ 不在四个 $B_j$ 内。确实 (13) 的代价为 $O(\mathcal D)$，每个完全经过的压缩段只改变整数倍 $A$。起初取 $I_p$ 半径足够小，使 $i+hT,\ 0\le h\le8$ 中至少有一个落在八个正弧之外，利用 $0,z,\ldots,8z$ 的最小间隔即可。

取共轭相位 $Ti/N$ 离开加倍的 $I$，还要避开 $S+v z,\ |v|\le J_1$ 的充分小的固定邻域，使剩下的样本相位集仍含开区间。若 $i+hT\in B_j$，则 $Ti+h=Tj+vT$，$|v|\le J_1$，恰是已避开的情形。故对每个样本可以连续用上式到第一次离开正弧为止。用
$\operatorname{dist}(H_i,A\mathbb Z)\le2|g(H_i)|/A$ 和 (6)，得到
$$
             \sum_{i\ {\rm 样本}} \operatorname{dist}(F(i),A\mathbb Z)
                              =O(N\mathcal D).
$$
样本沿指标圆间距有固定上界。中位指标左边的累积可用右边最近样本控制，右边的尾和用左边最近样本控制，离中位指标有界步以内的部分略去。每个样本使用有界次。求和即得 (14)。中位指标趋于相应极限位置由 (13) 和弱收敛得到。

由推论 3 和 (14)，将 $x_i$ 换为中心处质量 $A$、四个 $C_j$ 处质量 $-A$ 的阵列后，$H$ 的变化绝对值之和为 $O(1)$。因为 (13) 的代价为 $O(N\mathcal D)$，一步移动只影响两个窗，四段压缩代价有界。记替换后的短窗为 $H^0$，则
$$
                    \#\{i:H_i^0\notin\{0,A\}\}=O(1),               \tag{15}
$$
由推论 3、$g$ 在有界集上的 Lipschitz 界及 $H_i^0/A$ 为整数即知。

**物理位置。** 按 [FourTransfer (5)](FourTransfer.md) 的泰勒展开和精细删除计算，
$$
                 S(Y)\le R_0-\frac{nB}{4\ell}\sum_iP_i x_i
                                                          +o(1/k).
$$
相应的主项等式有误差 $o(1)$，用零法向恢复总量 $O(B)$ 即可。这里 $\pi$ 的联合均匀性证明适用于当前的互素、异奇偶轨道。由 $P_i-P_{i-1}=O(1)$，上述压缩、(13) 和 (14) 只改变原函数加权和 $O(1)$。由 $P_i/\ell\to\Phi(\pi(i))$ 一致收敛、$\pi(C_j)$ 模一趋于方心，已知总得分常数 $R_0+G$ 迫使所有中心在物理上趋于 $\Phi$ 的极小点集。这些点远离墙，且由 [CenterWeight](CenterWeight.md) 远离方心。中心与任何空位标号的圆周指标距离因而至少为 $c_0 k$，$c_0>0$。

**得分误差。** 现在原函数加权和的上面比较可在所需方向上改为 $o(1)$。在四个压缩段上，原函数的每步差为 $o(1)$，由方心处的对称梯度为零及 [InfiniteJumps §2](../../square/InfiniteJumps.md) 的内部差分公式。故压缩并扣回四个负项只产生 $o(1)$，$C_j$ 改用另一相邻步也一样。(13) 的误差乘 $O(k)$ 后仍为 $o(1)$。对 $b_i$ 在离中位至多 $\epsilon k$ 步的范围内，每步差为 $o(1)+O(\omega(\epsilon))$，$\omega(\epsilon)\to0$，由极小点处的同一公式。用 (14) 求和。更远的质量仅为 $O(1/(\epsilon k))$，而 $P_i-P_m\ge-o(k)$ 一致成立。先令 $k$ 增大，再让 $\epsilon$ 趋零，得 (3)。

## 6. 五个间隔的方向

空位的四个实际指标相位与 $S$ 中相应位置相差 $O(1/N)$，由 SignedFour (6) 的计算和 $T/N=z+O(N^{-2})$。故 $|y_k-a|,|Y_k-b|\gg1/k$。若 $y_k<a$ 且 $y_k\to a$，对 $y_k$ 到 $a$ 之间的短窗起点，略去两端有界步，替换后窗内恰有 $Y_k,X_k$ 两份正质量和 $a,b$ 两份负质量。于是 $H_i^0=-A$，违反 (15)。若极限不等于 $a$，则由 SignedSimplex (2) 已有正确方向。对 $Y_k$ 作半周平移及反射，得到 (1) 第一行。

若 $d_1\to-\infty$，在接近 $-x_k$ 处取起点略大于 $-x_k$，且右端在 $(a,y_k)$ 的短窗。这样的起点数至少为
$$
                 \min(-d_1,N(y_k-a))-O(1)\to\infty .
$$
这里 $d_1/N\to0$ 由极限单纯形已知。窗中只有 $x_k$ 和负位置 $a$，与 (15) 矛盾。$d_2$ 同理由半周平移得到。最后若 $d_0\to-\infty$，严格在 $x_k,X_k$ 之间的短窗有 $-d_0-O(1)$ 个，都含 $y_k,Y_k$ 两正和 $a,b$ 两负，仍违反 (15)。这证明 (1)。

## 7. 即使增距任意小，也必须有一个有界间隔

假设三个 $d_i$ 都趋于正无穷。把八个 $m$ 和四个 $C_j$ 及它们的 $-T$ 平移视为二十四个标记。由 (1) 及 SignedSimplex (6) 的有序表，相邻标记的最小循环间隔 $d$ 以指标步计趋于无穷。事实上表中可能趋于零的长度只有 $u_1,u_2,w_i-u_i,\delta_*-w_1-w_2$，对应 $N(y_k-a),N(b-Y_k)$ 和三个 $d_i$，误差为 $O(1)$。替换后 $H^0$ 恰只取零和 $A$，各标记单独改变一次窗值。

若 $\mathcal D>0$，以下将导出不可能的 (10)。记
$$
                         E=\mathcal D+N\mathcal D/d .
$$
由 (14)，每个正弧离其中位指标至少 $d/3$ 的总质量为 $O(E)$。尤其对每个 $B_j$，由 (13) 及标记间隔，
$$
                        \sum_{i\in B_j} x_i=-A+O(E).               \tag{16}
$$
尚不能断言这一负质量全部落在 $j-1,j$ 两步上。

考察 $Y'_{j-1}$ 和 $Y'_{j-T}$ 两条长窗。前者从空位的一个斜邻点到另一个，后者也一样。因此它们对应的横向约束全部实际存在。第一条窗内包含 $j-1,j$，只遗漏 $B_j$ 内 $j-1$ 左边的步。第二条也含这两步，只遗漏 $j$ 右边的步。若完全包含 $B_j$，在其余位置用中位和缺口负步代替后，两窗质量都是 $A$。对第一条，起点在空位负步离开前，紧邻其左边为低值。对第二条，末端刚包括负步，相当于从高值降为低值。这两项由表中负步的符号或 (6) 的排序直接读出。与 $B_j$ 无关的另一端距其他标记至少 $d-O(1)$，故 (13)、(14) 给出
$$
 \begin{split}
         Y'_{j-1}&=-\sum_{i\in B_j,\ i<j-1} x_i+O(E),\\
         Y'_{j-T}&=-\sum_{i\in B_j,\ i>j} x_i+O(E).
 \end{split}                                                       \tag{17}
$$
段内不等号取局部整数提升。右边两和中均无例外步，负部总和 $O(\mathcal D)$。因 $T(j-1)=Tj-T$，对所有第一式的横向约束使用 (4)，恰好把第一、二式一一配对。每个 $Y'$ 至多 $O(E)$，二次项中有界的负侧可吸收，故各自也至少 $-O(E)$。于是
$$
   \sum_{i\in B_j\setminus\{j-1,j\}}|x_i|=O(E),\qquad
                     x_{j-1}=x_j=-A/2+O(E).                       \tag{18}
$$
最后一步用空位的平均补定义。这个估计没有 $O(1/N)$ 的独立余项。

在距某个标记不超过 $\sqrt d$ 的起点上，至多一个窗端点在越过某个中心或某个负步，其他中心到两个端点均至少 $d-O(\sqrt d)$。其他中心或全计或全不计，误差 $O(E)$。具体地，把 $x$ 写成 $b$，减去每个空位的两份 $A/2$，再加 (13) 的总误差 $O(\mathcal D)$ 及 (18) 在各压缩段内的 $O(E)$。经过正中心时，部分和在 $[0,A]$ 内。经过负步时，两份 $A/2$ 同号。因为替换后相邻值为 $0,A$，所以
$$
        \operatorname{dist}(H_i,[0,A])=O(E)
              \quad\text{在这些短串上}.
$$
总贡献为 $O(\sqrt d\,E)=o(N\mathcal D)$。

在短串外对 (8) 求和。其中的 $x$ 都离开全部中心和压缩段至少 $\sqrt d-O(1)$ 步。由 (13)、(14)，非恒定项的总代价至多 $O(\mathcal D+N\mathcal D/\sqrt d)$。结合短串内的估计，任意指标集 $B'$ 都有
$$
                \sum_{i\in B'} H_i^-
                   \le C |B'|\mathcal D+o(N\mathcal D).
$$
对 (9) 中四种平移也能使用这条估计，因此超过 $A$ 的部分有同样的上界。取 $B'$ 为 $\mathcal B$ 的 $\epsilon$ 邻域内的指标，就得到 (10)，矛盾。

所以在假设三个间隔都发散的子列上，最终必须有 $\mathcal D=0$。特别地 $\Delta=0$。对严格者这不可能，再用 (1) 排除向负无穷发散，证明了 (2)。$\square$

**所用条件的范围。** (7) 的区间平移及 (12) 的有界压缩分别控制远离原子和接近负步的质量。把负步直接抹去再套用无缺口的定位结论，会失去 (17) 的四条真实横边，也无法保证趋零增距仍满足 (2)。本篇没有对单空位匹配类以外的缺陷给出上界。
