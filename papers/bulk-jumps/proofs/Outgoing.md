# 中央缺口的净投影与得分。穿过宏观区域的斜线

## 1. 公式

沿用 [LogUpper](LogUpper.md) 的固定负错配轨道、固定减少点数 $p\ge1$。记 $H_k=\log k$。设 $Y$ 有 $n-p$ 点，物理间距至少 $1+\mu B/N$，并且
$$
            \mu\ge-C_0,\qquad S(Y)\ge S(X)-U_p-C_1 H_k^2.          \tag{1}
$$
$\mu$ 不必取实际间距对应的参数。由 LogUpper 及 [ExteriorMax](ExteriorMax.md)，$\mu=O(H_k^2)$，所有缺口组都在物理方心 $O(H_k)$ 内。记各组净删点数为 $d_i\ge1$，距方心的物理距离为 $a_i$（任取该组一个标号）。记
$$
     G=S(Y)-S(X)+U_p,\qquad
     Q=\tfrac12\lambda\sum_i d_i a_i^2,\quad
     \lambda=4\log(1+\sqrt2)/\sqrt3,\qquad c_D=D\sqrt3/128 .
$$

取反射偶环面，在 $(\pm M/2,\pm k/2)$ 四个中心以 $H$ 范数作闭盘，半径 $R=C_2 H_k$，常数取足够大。取 [ExteriorMax §2](ExteriorMax.md) 的截断场 $w=(U,V)$，即盘内置零、盘外恢复墙法向。置
$$
          f=(vU+hV)/B,\qquad b_I=f(I+P)-f(I),\quad P=(1,1).
$$
内外均按顶点划分。记 $\mathcal E$ 为两端都在盘外的 $P$ 步起点集，$\mathcal Z$ 为第一步刚走出闭盘的**外部终点**集，即 $J\notin\text{盘},\,J-P\in\text{盘}$。定义
$$
           M_0=\sum_{I\in\mathcal E} b_I=-2\sum_{J\in\mathcal Z} f(J).
                                                                    \tag{2}
$$
第二式因全环面总和为零且 $f(-J)=-f(J)$。$M_0$ 测量从中央缺口向外的投影缩短量，含全部反射份数。

取 $P_*=-\min\Phi$，$\Phi_c=\Phi(1/2,1/2)$，$\pi(I)=(i/M,l/k)$，$\Phi$ 同 [CycleGrids (9)](../../paths/CycleGrids.md)。$\Phi$ 为连续的一周期函数，均值零。
令
$$
   \beta_I=(b_I-\mu/N)^+\qquad(I\in\mathcal E).
$$

**定理 1**　一致有
$$
 \begin{gathered}
  |M_0|+\sum_{I\in\mathcal E}\beta_I=O(H_k^2),\qquad
     \sum_{I\in\mathcal E}\beta_I=M_0-g\mu+O(H_k),\\
  \boxed{\displaystyle
       \frac{G+Q}{c_D}
       =(P_*+\Phi_c)M_0-gP_*\mu
        -\sum_{I\in\mathcal E}\big(P_*+\Phi(\pi(I))\big)\beta_I
        +o(H_k^2).}                                                \tag{3}
 \end{gathered}
$$
这里 $g=\gcd(M,k)$。右侧与 $\beta$ 配对的权非负。系数 $P_*+\Phi_c$ 严格为正，见 [TwoOpen §8](TwoOpen.md) 的沿线核验。若沿子列有不同匹配，可在每一子列上用 LogUpper 所给的匹配及相应固定 $C_2$。

**证明。** 由 ExteriorMax (1)、(3)、(11)，
$$
       \|f\|_\infty=O(H_k),\quad \sum |b_I|=O(H_k^2),\quad
       E=O(BH_k),\quad W_0=O(BH_k^2).
$$
这里所有盘都已包含原组的充分大对数半径邻域，故其截断估计可用。由该文 (4) 的平方长度证明，在右边保留 $\mu B/N$ 作为真实下界的一阶项，得
$$
                    \sum_{I\in\mathcal E}(\mu/N-b_I)^+\le C E/B
                                   =O(H_k).                        \tag{4}
$$
因 $\#\mathcal E=gN-O(H_k^2)$，已得第一行。

在 LogUpper (9) 中，盘内位移的一阶项是 $O(1+H_k)$，由该文 (8) 即得。增删点价格按 [LocalLoad (4)](LocalLoad.md) 对原格沿线积分，换到各组中心的费用 $O(1+H_k)$。故增删点合计为 $-U_p-Q+O(1+H_k)$。墙法向改动的得分费用为 $O(kW_0)=o(1)$。

余下的截断一阶项，按 [TwoOpen (9)](TwoOpen.md) 对 $f/H_k^2$ 作同一分部求和，得
$$
                 G+Q=-c_D\sum_I\Phi(\pi(I)) b_I+o(H_k^2).
$$
这里原格确为偶类，所用数组均值为零且各层总变差有界，$nB/4=c_D+o(1)$。跨界步上 $\Phi=\Phi_c+o(1)$，$b_I$ 的和为 $-M_0$。盘外用 (4) 改为 $\beta_I+\mu/N$，这项常数的贡献为 $o(H_k^2)$，由全环面黎曼和及去掉的点数即知。于是得 $\Phi_c M_0-\sum\Phi\beta_I$，加减 $P_*\sum\beta_I$ 即证 (3)。$\square$


## 2. 从中央向外的斜段

**定理 2**　设 (1) 成立，且对某个固定 $\delta>0$，
$$
                     G+Q+c_D gP_*\mu\ge\delta H_k^2 .              \tag{5}
$$
存在常数 $\rho,\gamma>0$，以及 $\mathcal Z'\subset\mathcal Z$，使
$$
         \#\mathcal Z'\ge\gamma H_k,\qquad
         f(J+lP)\le-\gamma H_k
     \quad(J\in\mathcal Z',\ 0\le l\le\lfloor\rho k\rfloor).        \tag{6}
$$
这批斜段在反射环面上互不相交。折回后可保留至少固定正比例的互异斜段，在一个固定斜向上，全部都由方心附近向外走，且沿走向的真实物理位移投影始终向内至少 $\gamma B H_k$。例如固定 $p\ge2$ 时，(6) 对原点数所有有界参数处的少点全局闭最优者和右迹最优者都成立。

**证明。** 取充分小而固定的 $\rho>0$，写 $m=\lfloor\rho k\rfloor$。每个出盘终点开始的 $m$ 个 $P$ 步都在盘外。来自同一中心的段分别在不同的平行线上，因为闭盘凸且每条线只有一个正向出口。不同中心的邻域不交，也未到反射墙。相应的入盘前 $m$ 步是这些段在 $I\mapsto-I-P$ 下的步反像，两批步互不重复，且 $b_{-I-P}=b_I$。记它们的起点并集为 $\mathcal L$。于是
$$
 M_m:=-2\sum_{J\in\mathcal Z} f(J+mP)
       = M_0-\sum_{I\in\mathcal L} b_I
       = M_0-\sum_{I\in\mathcal L}\beta_I+O(H_k).
$$
末式用 (4) 及 $\#\mathcal L=O(k H_k)$。由连续性，给定 $\epsilon>0$，可先选 $\rho$ 使 $\mathcal L$ 上 $|\Phi-\Phi_c|<\epsilon$。将 (3) 中 $\mathcal L$ 以外的非正费用舍去，得到
$$
         \frac{G+Q}{c_D}+gP_*\mu
             \le(P_*+\Phi_c)M_m+C\epsilon H_k^2+o(H_k^2).
$$
取小 $\epsilon$ 结合 (5) 即得 $M_m\gg H_k^2$。$\#\mathcal Z=O(H_k)$，$\|f\|_\infty=O(H_k)$，所以至少 $\gamma H_k$ 条段的末值不大于 $-2\gamma H_k$。段上每步的负增量至多 $C(1/N+BH_k^2)$，由真实分离度及位移上界得到。乘以 $m$ 为 $o(1)$，故整段满足 (6)。取同一反射块中的段再折回即可。

最后的最优者断言用 [LogUpper (2)](LogUpper.md) 及 $Q\ge0$。这里不要求把某个具体的跳点传下去。$\square$

**两个直接推论。**

1. 在离方心固定正比例距离的某一环带内，真实位移的模达到 $\gamma B H_k$ 的点数至少为 $c k H_k$，相应平方和至少 $c k B^2 H_k^3$。只取各段后半即可。因而先做一个有界参数的完整网格构型，再只在方心 $o(k)$ 的物理邻域内任意修改，达不到 (5) 中的正得分量级。
2. 在 (5) 下，若另有 $\mu=O(1)$，则对某些固定 $\eta,c>0$，
   $$
           \sum_{\substack{I\in\mathcal E\\
                     \Phi(\pi(I))\le\Phi_c-\eta}}\beta_I
                         \ge c H_k^2 .
   $$
   确实由 (3) 第一行消去 $M_0$，得 $(G+Q)/c_D=\sum(\Phi_c-\Phi)\beta_I+o(H_k^2)$。总量有界于 $C H_k^2$，故不能全靠 $\Phi_c$ 附近的增量支付。这里指大量投影增量，不断言每个增量都对应实际边长的严格余量，恢复墙法向也可能影响它。
