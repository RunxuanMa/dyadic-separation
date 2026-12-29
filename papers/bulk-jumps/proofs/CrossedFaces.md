# 两组受力图在同一面上的配对与脱开

[FaceWork](FaceWork.md) 只用右侧保持的行。[ReleaseLayers](ReleaseLayers.md) 只用起点的全部行。现在叠画两组图。两组图各自算出的分面首项功**一一相等**。尤其每个发生首项运动的面都必须在本面出现一条定阶脱开的约束。这里不用假设右侧构型的乘子收敛到起点的最小墙力平衡。

## 1. 正向问题也有一列非负乘子

先用 [RightTiers](RightTiers.md) 的假设、物理坐标和方向，保留 $p_i=2^{-i}$，并把 $u$ 的 $h^1$ 系数记作 $v_0$。在**所有**起点接触和贴墙行上，作 [ReleaseLayers §1](ReleaseLayers.md) 的正向删除，得 $E_j,W_j,H_j,C_j$。本篇用 $\mathcal A$ 防止与右支保留行上的 $T_i$ 混淆。置
$$
 \mathcal A_0=\varnothing,\qquad
 \mathcal A_i=H_{k-i}\sqcup W_{k-i+1}\quad(1\le i\le k),\qquad
 \mathcal A_{k+1}=E_0\sqcup W_0.
$$
各 $\mathcal A_i$ 递增。$1\le i\le k$ 时它们各有一份同时在全部所列行上严格正的非负自应力，即非负行依赖。其接触图连通并接四墙，因为 $\ell_0$ 非整数，见 RightTiers §2。

**引理 1**　下列正向问题的最小值为 $A$，由实际支的系数组达到。
$$
 \begin{array}{ll}
 \text{最小化}&-f\cdot v_k,\\[1mm]
 &R_a v_k\ge0\qquad(a\in\mathcal A_{k+1}),\\
 &R_a v_{i-1}+Q_a(v_i)\ge\mathbf1_{i=1} b_a
                              \qquad(a\in\mathcal A_i,\ 1\le i\le k).
 \end{array}                                                       \tag{1}
$$
每个最优组都存在非负系数 $M_i$，支撑于 $\mathcal A_i$ 中 (1) 取等的行，使对所有速度 $z$，
$$
 \begin{split}
   \sum M_{1,a}R_a z&=0,\\
   \sum M_{i+1,a}R_a z+\sum_e M_{i,e}D_ev_i\cdot D_ez
                        &=-\mathbf1_{i=k} f\cdot z
                                        \qquad(1\le i\le k).       \tag{2}
 \end{split}
$$
这里 $M_i$ 是起点的有限系数。不是对 $L_a(h)$ 逐项取极限。

**核对坐标和对偶。** 在单位方形取 $t_0=1/\ell_0$，间距增量 $\tau=(\ell_0-h)^{-1}-1/\ell_0\sim h/\ell_0^2$。论文 II 的速度系数记作 $\widetilde v_j$，幂次 $p_i$ 对应 $j=k-i$。在 $1\le i\le k$ 时作变换
$$
         v_i=\ell_0^{1-2p_i}\widetilde v_{k-i},\qquad
         v_0=\ell_0^{-1}\widetilde v_k-X/\ell_0 .
$$
这正是换物理坐标所得的系数，非整数幂低阶项在参数变化下增加的幂次至少一。以实际 Puiseux 系数读论文 II 的约束有效，见 ReleaseLayers (2)–(3)。在 $i>1$ 时，线性项和二次项由单位坐标同时乘 $\ell_0^{1-2p_{i-1}}$，因为原二次项为 $\ell_0|D_e\widetilde v_{k-i}|^2/2$。在 $i=1$ 时，$-X/\ell_0$ 给接触行减去 $1/\ell_0$，恰好消去单位间距增量，给贴墙行增加 $b_a$。目标按 $-\nabla S\cdot\widetilde v_0$ 乘 $\ell_0^{1-2\beta}/n^2$，这也正是 (1) 的物理损失首项系数的换算。

(1) 与论文 II 的未投影问题等价。确实递推有 $v_i\in C_{k-i}$ 对 $1\le i\le k$ 成立，从 $i=k$ 向下证明，因 $E_{k-i+1}$ 上 $D_ev_i=0$，可在这些接触上合并二次项。于是
$$
             R_a v_i=0\quad(a\in\mathcal A_i),\qquad
          v_i=0\quad\text{在 }\mathcal A_{i-1}\text{ 的顶点上}.  \tag{3}
$$
第二个结论用连通性、$H_{k-i+1}\subset E_{k-i+1}$ 和两个独立贴墙法向。论文 II 的系数定理给最小值。

在最优组处，对所有取等的行写出线性化不等式，方向取非负。每个满足这些不等式的方向都有真正可行的短正射线，因为约束左端均凸，未取等的有限多行仍有余量。于是目标的导数在此锥上非负。由有限维线性择一得到 (2)，不需要严格可行方向，也没有对非凸可行域直接使用凸规划对偶。$\square$

## 2. 叠图与逐面相等

从现在起取真实支的系数组。$T_i,S_i,V_i,N_i$ 仍按 RightTiers 取。把 $S_i$ 和 $\mathcal A_i$ 的接触画在一起，加入方形边界和相应细分点，$0\le i\le k$。顶点集 $U_i$ 只计两图接触站点，不自动加入四角，面集记 $\mathcal B_i$。各面是前述两种凸面交出的凸面，图只增加。若一条接触在墙上，与墙只画一次。沿用 FaceWork 的归属、速度限制和 $\mathcal L$，将其中 $V_r$ 换成 $U_r$。因此对 $P\in\mathcal B_r,\ i>r$，有
$$
     v_i|_{U_r}=0,\qquad \mathcal L(P)=-f\cdot v_k^P .
$$
$\mathcal L$ 同样非负可加，且严格正恰当 $v_k^P\ne0$。称这样的面为活动面。记 $a\prec P$ 表示在这张叠图中归属此面。

**定理 2**　对每份 (2) 的解、每份 [FaceWork (3)](FaceWork.md) 的子列极限 $W$ 及每个 $P\in\mathcal B_r,\ r<i\le k$，
$$
 \boxed{\quad
     \sum_{\substack{e\in\mathcal A_i\\ e\prec P}}
                        M_{i,e} Q_e(v_i)
       =2^{\,i-k-1}\mathcal L(P)
       =\sum_{\substack{e\in N_i\\e\prec P}}
                        W_{i,e} Q_e(v_i).
       \quad}                                                      \tag{4}
$$
在第零层有 $\sum_a M_{1,a} b_a=\beta A$。对 $1\le i<k$，每个 $Q\in\mathcal B_i$ 也有两种入射和
$$
   2^{\,i-k}\mathcal L(Q)=
      \sum_{\substack{xy\prec Q\\x\in U_i,\, y\notin U_i}}
                M_{i+1,xy}\ d_{xy}\cdot v_i(x)
     =\sum_{\substack{xy\prec Q\\x\in U_i,\, y\notin U_i}}
                W_{i+1,xy}\ d_{xy}\cdot v_i(x),                    \tag{5}
$$
两组系数均在未列出的边上补零。两组入射边不要求相同。$d_{xy}=X_y-X_x$。

**证明。** 重做 FaceWork §3 的测试。它只需 $v_i=0$ 在 $U_r$，以及所有起始接触不穿过面边，因此右侧份额不变。左侧直接用 $v_i^P$ 代入 (2)。二次项给两倍的本层份额。$i<k$ 时由 $M_{i+1}$ 的取等行，线性项为下一层份额的负值。$i=k$ 时 $M_{k+1}$ 在 $R_a v_k=0$ 的行上，限制后仍为零，右侧为 $\mathcal L(P)$。向上递推得 (4)。第一行用 $v_0$ 测试，按 $\mathcal A_1$ 的取等式得 $\sum M_{1,a} b_a=\sum M_{1,e} Q_e(v_1)=2^{-k}A$。

对 (5)，两种第 $i+1$ 层的系数都在 $U_i$ 以外逐点平衡。$W$ 用 FaceWork (7) 后的论证，$M$ 用 (2) 及 $M_i$ 的支撑。故从各自下一层的功换算为 $-R_a v_i$ 后，都只留下边界反力。旧点之间的接触不在和中。$\square$

## 3. 每个活动面强迫一次定阶脱开

对 $i=1,\ldots,k$，记 $b_{i-1}^*$ 为 $\mathcal B_{i-1}$ 中活动面的数目。取任一活动面 $P\in\mathcal B_{i-1}$。则

**定理 3**　在 $P$ 内有一行
$$
    a\prec P,\qquad a\in \mathcal A_{i+1}\setminus\mathcal A_i,
                 \qquad R_a v_i>0 .                               \tag{6}
$$
当 $i<k$ 时这条行可以在**无体力**非负自应力的正支持内选到。当 $i=k$ 时，对起点任一**有体力**实际平衡 $L^0$，有
$$
      \mathcal L(P)=\sum_{a\prec P} L^0_a R_a v_k
                   =\sum_{\substack{a\prec P\\ a\notin G}} L^0_a R_a v_k .
                                                                    \tag{7}
$$
起点间隙 $R_a u+Q_a(u)-h b_a$ 在 (6) 的行上有严格正的 $h^{p_i}$ 阶首项，故实支至少脱开
$$
                              \sum_{i=1}^k b_{i-1}^*                \tag{8}
$$
条互异约束，且要按指定的层和面分配。

**证明。** $i<k$ 时在 (4) 取该面的第 $i+1$ 层。必有 $M_{i+1,e}Q_e(v_{i+1})>0$，从而在 $P$ 内 $R_e v_i=-Q_e(v_{i+1})<0$。在 $\mathcal A_{i+1}$ 上取任一对此边严格正的非负自应力。用 $v_i^P$ 测试，迫使同一面内另有一个正系数行满足 $R_a v_i>0$。由 (3) 该行不属 $\mathcal A_i$。$i=k$ 时直接用实际体力平衡和 $v_k^P$，并用 $G$ 上 $R_a v_k=0$，得 (7)。各项非负，和严格正，故也有 (6)。第二种平衡在尖锐起点由锥对偶存在。

由 ReleaseLayers (3) 和第 1 节换算，在 $i<k$ 的 $\mathcal A_{i+1}$ 上，间隙除以 $h^{p_i}$ 趋于 $R_a v_i+Q_a(v_{i+1})$。这就是 (6) 的接触行首项系数，贴墙行和 $i=k$ 时首项系数均为 $R_a v_i$。各情况都严格正。异面因归属互斥而不同，异层因 (6) 的集合互斥而不同，得 (8)。$\square$

**单独核对存在性。** 当 $i<k$ 时，不用 (2)，把 $P$ 内 $v_{i+1},\ldots,v_k$ 依次乘 $c^{2^{k-i-1}},\ldots,c$，$c<1$。这些速度在 $U_{i-1}$ 都为零。更高编号的不等式或齐次缩放或不变，$i+1$ 那一组若没有本面二次项正且取等的行，也会在 $c$ 充分靠近一时保持。目标减少 $(1-c)\mathcal L(P)$，矛盾。因此第 3 节用到的负行也能直接从原始最优性得到。

这里的计数是**一次**右侧开启必须释放的行数。即使多张图都满足检验，也不表示有多个下折或真跳。固定正孔的用途见 [DeepFaces](DeepFaces.md)。
