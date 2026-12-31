
# 用长平弦把传播阈值降到任一侧的读数

[LocalChords](LocalChords.md) 中的正部只看超过两侧最大值的标记。在两侧宏观横移不同时，两值之间的一批压力可能也很大。本篇连这些压力也计入。关键是在原有排表旁边增加一条很长、插值横移不变的弦，利用它校正首段的平均号。只用实际非负平衡。保留全部法向截力原子，不要求 $\lim mg$ 小。

## 1. 定理

用 [StarBudget](StarBudget.md) 的内区条件。在任一晶向线上，取局部非减的阈值 $C(x)$，满足
$$
              c_0=\min(U^-,U^+)\le C\le C_0=\max(U^-,U^+).
$$
特别可取 $U^-$、$U^+$、二者的均值、最大或最小值。记
$$
 \begin{split}
        X_C &=s\int(z-C)_+\,d\gamma_x,\qquad
        Y_C=s\int(C-z)_+\,d\gamma_x,\qquad K_C=X_C-Y_C,\\
        p_>&=\sum_{U_j>C}p_j,\qquad p_<=\sum_{U_j<C}p_j,
                    \qquad b_j=q_j a_j .
 \end{split}
$$
这里 $s=\sqrt3,\ \gamma_x=\nu_x/G$，$q_j,U_j,p_j,a_j$ 如 [LocalChords §1](LocalChords.md)，$\beta=G/s$。求和用按最大力所列的排。$X_C,Y_C$ 由 [StarMarks (2)](StarMarks.md) 和 $C$ 非减有局部 BV 代表。对测度用下标 $\rm na$ 表示去掉所有原子，**保留奇异连续部分**。

**定理 1。** 有 $p_>+p_<=p$ 几乎处处，且
$$
 \boxed{
 \begin{split}
        (D X_C)_{\rm na}+p_>\,dx
                      &\le 2\sum_j b_j(U_j-C)_+\,dx,\\
       -(D Y_C)_{\rm na}+p_<\,dx
                      &\le 2\sum_j b_j(C-U_j)_+\,dx .
 \end{split}}                                                      \tag{1}
$$
首式只要求 $C\ge c_0$，次式只要求 $C\le C_0$，阈值在工作内段有界。各式右边分别不超过 $4B\beta X_C\,dx,\ 4B\beta Y_C\,dx$。

在任一内点写
$$
          I_C=X_C(0+)-X_C(0-),\quad J_C=Y_C(0-)-Y_C(0+).
$$
沿用 StarBudget (1) 的 $a,b,S_e^{\,\pm e}$。注意 $a,b$ 仍只用**越过两迹范围**的外出量 $X_{C_0}(0+),Y_{c_0}(0-)$。则
$$
   \boxed{\quad
        (I_C+a)_++(J_C)_+\le S_e^{\,e},\qquad
              (I_C)_++(J_C+b)_+\le S_e^{\,-e}. \quad}             \tag{2}
$$
所以 StarBudget (3) 仍成立，允许逐轴独立选择 $C$。特别
$$
   (D K_C)_{\rm na}\le
       \left(-p+2\sum_j b_j|U_j-C|\right)dx .                      \tag{3}
$$
没有把标记的一阶矩取绝对值来代替绝对值的一阶矩。

## 2. 长平弦

先证 (1) 首式。令 $h(x,z)=(z-C(x))_+,\ k(x,z)=z-h(x,z)$。先在 $h(x,U^+)=0$ 的部分作估计，这时允许 $h(x,U^-)>0$。从 LocalChords 的两口及排表出发，原两口距线均为 $r_m$ 量级。在下侧再加一个距线为 $R_m$ 量级的口，取
$$
        R_m\to0,\qquad r_m/R_m\to0,\qquad mr_m\to\infty .
$$
两尺度均取慢缩的对角序列，例如在固定尺度 $R$ 及 $r=R^2$ 先取 $m$ 极限，再使 $R\downarrow0$。按 [UnequalCuts §2](UnequalCuts.md) 可同时保证以下各项。

* 原窄带和新宽带的横荷载、真实标记及横功都取到本线限制。在新旧下口之间，额外的 $g\sum l_f$ 和横功都趋零。额外部分经过横步的路径质量也趋零，因为 $\sum g l_f|\Delta v|$ 由这两项的平方根乘积乘常数控制。
* 新旧两下口的横移都强收敛到 $U^-$。上口仍取 $U^+$。路径在距本线最近的排隙配到 $\Lambda$，保留者的横坐标与标签差至多 $O(R_m)$。两端的有号边缘弱收敛到 $M_-,M_+$。上下口改用内段即可，竖口的做法用 [LocalChords §2](LocalChords.md)。
* 令 $\eta_-$ 为每条路径在新旧两下口之间斜号的算术平均。则以 $\eta_-$ 为权的标签测度也弱收敛到 $M_-$。确实每路在这些排隙各过一次，按隙平均，距线不足 $\delta R_m$ 者先付 $O(\delta)$，其余用 UnequalCuts (4) 的同侧收敛，最后令 $\delta\downarrow0$。只计算新旧口之间的整隙，端部差一个隙的误差为 $o(1)$。有号边缘全受 $\Lambda$ 控制，因此对固定的有界 Borel 标签函数亦可传极限。

初始表全在窄带，新下口只另列为一个表排。两下口之间只用一条弦，它两端的极限横移同为 $U^-$，所以各插值横移都等于 $U^-$。该弦在 [LocalChords (8)](LocalChords.md) 不付负导数，因为 $U^-$ 非减。未列排的额外横荷载积分趋零，故仍有 [LoadQuantiles (3)](LoadQuantiles.md) 的逼近。对弦内各排平均振幅仍按 [ChordBalance §3](ChordBalance.md) 控制，这次一律在 $x+O(R_m)$ 上作夹逼。这一选法不要求上口在 $O(R_m)$ 邻域内竖移一致。

## 3. 用斜号平均校正一个端点

与 [LocalChords (7)–(9)](LocalChords.md) 同样相减。去掉标签原子后，每一条路按标签读 $z$ 的表值，以 $\varepsilon_-,\varepsilon_+$ 表进出号。右方的路径差变成
$$
 \begin{split}
       &L_h-S+\varepsilon_- h(x,U^-)-\varepsilon_+ h(x,U^+),\\
       &S=v_o-v_i-H+L_{\rm id},\qquad
         L_h=\sum_{\rm 斜}\varepsilon\,\Delta h(x,z).
 \end{split}                                                       \tag{4}
$$
实际上横端读数换成 $U^\pm$ 的误差在无原子标签下趋零，不要求替换两端的 $v$。左边可保留已列表排的 $p_>$，理由为 LocalChords (8)。全部尚未处理的原子项有界且受 $\Lambda_a$ 控制，取极限不会在非原子部分增加正项。

舍去有横步落在表外排的路径，以及在新旧下口之间或新下口排走过横步的路径，费用如 ChordBalance (9)–(10) 和第 2 节，先取 $m$ 极限再令 $N\to\infty$ 为零。对余路，在第一段纯斜路上用 [ChordSigns (3)](ChordSigns.md)。这段从新下口起，至少走完长平弦，止于首个横步排或上口。重排所用比例
$$
       r_i=\frac{\Delta h(x,z)}{\Delta z}
$$
在 $\Delta z=0$ 时**可自由取为一**。该文证明只用 $0\le r_i\le1$ 和 $r_i\Delta z=\Delta h$。在长平弦上全取一。于是
$$
           \gamma=\frac{\sum r_i\varepsilon_i}{\sum r_i}
                   =\eta_-+O(r_m/R_m)
$$
一致成立。不能无此步骤就把重排里的加权平均号换成整段算术平均号。

把第一段的起点项 $-\gamma h(x,U^-)$ 留下，其他段用绝对值估计。因 $h\ge0$ 且在本节的标签集 $h(x,U^+)=0$，有
$$
       L_h-S\le
           -\eta_- h(x,U^-)+2\sum_{j\in\mathcal E_{\rm 路}}h(x,U_j)
                     +o(1),                                      \tag{5}
$$
其中 $\mathcal E_{\rm 路}$ 为走过横步的表排集，每排最多计两次。误差对固定表在无原子标签部分的积分趋零，由 ChordBalance §3 的共同连续点夹逼及 [ChordSigns (2)](ChordSigns.md)，与横步数无关。无横步的好路也用同一式。按第 2 节，(5) 第一项和 (4) 的入号项积分抵消。恢复被删路径时该项有界，不要求条件于走横步事件后的两种有号边缘相同。

按每排的首横步及 [ChordBalance (10)](ChordBalance.md) 计费，由此在 $h(x,U^+)=0$ 处有首式。这里可先对全部无原子标签保留额外项 $2 h(x,U^+)\,d\Lambda$，最后再限制到所用集合。对 $h(x,U^-)=0$ 处在上侧加长弦，保留最后一段的 $+\eta_+ h(x,U^+)$，同样抵消出口号的负项。这两个集合覆盖整个内段。两次比较的左边都由同一真实标记极限给出。所列功排可固定在原窄带的同一张名次表上，扩带只多出零总功和零总横荷载。两上界可按测度分别限制到两个集合。没有用到两端竖移在两次选口时取相同的点值。

反转横轴，用阈值 $-C$ 得次式。两式的末级界由 $a_j\le2B$ 和 $\sum q_j\delta_{U_j}\le\nu_x$。最后，$p_j>0$ 要求 $q_j>0$。在几乎每个这样的 $x$，$U_j'=-\beta E_j/2<0$。说明如下。在 $\Lambda$ 非原子点且 $q_j$ 连续、$q_j(x)>0$ 时，该排在一个小邻域内最终处处有正力。事实上相邻两排隙的横穿斜力对该邻域的质量上极限可任意小，逐点水平平衡控制本排力的区间振幅，另有 $o(1)$ 的体力。用强 $L^1$ 收敛即得所言，和 [ChordBalance (5)](ChordBalance.md) 证明相同。故邻域内分离逐步取等，$p_j=q_j E_j/2$。在 $U_j=C$ 的集合上几乎处处两者导数相同，而 $C$ 非减，故此处 $p_j=0$。可数相加得到断言和 (3)。

## 4. 原子处的单侧阈值

在 StarBudget §3 取
$$
               k(x,z)=z-i(z-C)_++j(C-z)_+,\qquad i,j\in\{0,1\}.
$$
仍然对 $z$ 非减、$1$-Lipschitz，对 $x$ 非减。StarBudget (6) 换为 $[F_k]_P=s Z_e-i I_C-j J_C$。在该文 (8) 右边端口项要读 $k(x,U^\pm)$。记一侧表上的 $h_l=(U_l-C)_+,\ l_l=(C-U_l)_+$，分别记两口读数为 $h_\pm,l_\pm$。对正部这部分，截断使总变差至少减少
$$
                       i(2\max_l h_l-h_+-h_-).
$$
口项中相应变化的绝对值至多 $\lambda i(h_++h_-)$。两项相抵仍留至少 $2\lambda i(\max_l h_l-h_+-h_-)$，而 $C\ge c_0$ 时括号恰为 $\max_l(U_l-C_0)_+$。负部同理使用 $C\le C_0$。所以 StarBudget §4 的 $a,b$ 完整保留，余证照旧，得到 (2)。$\square$

**与普通一阶矩的区别。** (1) 单独控制两种方向。没有把 $K_C$ 的净值当成 $X_C$ 或 $Y_C$ 的上界。应用时各阈值可分别使用，不能将对同一笔功所取的多次上界再次相加当作额外收入。
