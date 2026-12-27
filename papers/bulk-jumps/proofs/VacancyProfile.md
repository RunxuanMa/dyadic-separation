# 整网附近的得分和人口二次项

取 $s=\sqrt3,\ \alpha=s/2,\ c=(1/2,1/2)$，$U(z)=\int_Q|z-w|\,dw$ 是单位方形 $Q$ 的均匀概率距离势。用 $N=\lceil(2m+1)(k+1)/2\rceil$ 记较大奇偶类的点数。设
$$
       0<g=m-\alpha k\le m^{-\epsilon},\qquad
       \ell=m-\sigma,\qquad E_m=2\sigma/g^2\to E\ge0,\quad\sigma\ge0
$$
且 $m\to\infty$，其中 $\epsilon>0$ 固定。由 $4m^2-3k^2$ 为正整数有 $mg\gg1$。令 $u=N-n\ge0$，$u\le C m$，$C$ 为任意固定常数。允许 $n>\ell^2/\alpha$，此时不使用面积超过一的连续问题。$F^\diamond$ 表示闭最优值或严格右迹。$C_1$ 如 [BoundedScore](BoundedScore.md)。

在 $i+j$ 为偶的完整标号网中，将 $(i/2,\alpha j)$ 的 $j>k/2$ 各排上移 $g$，除以 $m$，得单位方形中的 $R_N$。令
$$
 D_m=\sum_{z\in R_N}|z-c|,\qquad
 \kappa=\frac{\log(1+\sqrt2)}{2\pi}.
$$
保留 $u$ 个距 $c$ 最近点的补集，记作 $R_n$，同距任选。

**定理 1**　若 $0\le E\le1$，则
$$
  F_n^\diamond(1/\ell)=
       S(R_N)-uD_m-\kappa u^2
                 -\frac{nmg}{\alpha}C_1\sqrt E+o(nmg).            \tag{1}
$$
特别地，在 $mg\asymp1$ 的网格上，误差为 $o(n)$，因此保留了 $u\asymp m$ 时的人口二次项。此时所有达到 (1) 精度的可行构型在避开 $c$ 的每个紧集上都有 [BoundedScore 定理 1](BoundedScore.md) 的完整匹配、奇偶性和前沿结论。这里的匹配包括角与墙。这个结论不把中心的缺陷假定成可补为三角网。

**推论。** 在整个 $0\le E_m\le1,\ 0\le u\le Cm$ 上，单次真跳幅一致为 $o(nmg)$。每个固定网格上都允许不同的点数、跳点和右迹最优者。$E_m=1$ 也在内。$u=o(m)$ 且 $mg\asymp1$ 时，最大值与整网值之差在 $o(n)$ 误差下只有线性项 $-uD_m$。不能用这个误差逐点相减来确定一个点的边际得分。

## 1. 中心删点

先证与全局优化无关的式子
$$
            S(R_n)=S(R_N)-uD_m-\kappa u^2+o(n).                   \tag{2}
$$
$R_N$ 的经验势 $P_N$ 满足 $\operatorname{Lip}(P_N-U)=O(1/m)$，见 [BoundedScore 第 2 节](BoundedScore.md) 的基本胞论证。整网的基本胞并与 $Q$ 的对称差面积为 $O(1/m)$，每胞中质量移到站点的位移为 $O(1/m)$。距离核的一阶梯度在半径 $O(1/m)$ 外用倒距离计误差。由旋转对称和距离核二阶导数的局部可积性，
$$
 \nabla U(c)=0,\qquad
 D^2 U(c)=H I,\qquad H=\tfrac12\int_Q|z-c|^{-1}\,dz
                      =2\log(1+\sqrt2).
$$
最后一步把正方形分成八个以中心为顶点的扇区，积分 $\sec\theta$。$D^2 U$ 在中心连续。

在物理坐标中距中心 $r$ 以内的标号数为 $\pi r^2/\alpha+O(1+r)$，对 $r\le C'\sqrt m$ 成立，由边界胞计数，上半微移也包括在内。故第 $i$ 个最近点的物理距离平方是 $\alpha i/\pi+O(1+\sqrt i)$。被删集合 $L$ 在单位坐标中满足
$$
 \max_{z\in L}|z-c|=O(m^{-1/2}),\qquad
 \sum_{z\in L}|z-c|^2=\frac{\alpha u^2}{2\pi m^2}+O(m^{-1/2}) .
$$
空集时略去最大值。把 $P_N(z)-P_N(c)$ 换成 $U(z)-U(c)$ 的总误差为 $O(m^{-1/2})$，再用二阶展开，得到
$$
      N\sum_{z\in L}P_N(z)=uD_m+\frac H{4\pi}u^2+o(n).
$$
删点内部的距离和 $O(u^2/\sqrt m)=o(n)$ 需加回一次，证得 (2)。

## 2. 低于体容量的公共子集

以下各步也适用于任意固定有限 $E>1$，可供更深窗口的变分比较使用。$Y$ 表示单位方形的任意 $n$ 点可行者。固定 $C_2>C+3$，取
$$
                   p=\lfloor m^2/\alpha-C_2 m\rfloor .
$$
有 $p\le n,\ p\le\ell^2/\alpha$，且 $n-p=O(m)$。从 $Y$ 取出 $p$ 点子集 $X$，只删距中心 $O(1/\sqrt m)$ 以内的点，数量充足由 [VacancyWindow 引理 2](VacancyWindow.md) 证明中的圆盘外部截断胞计数得到。记 $R'_p$ 为 BoundedScore 的 $p$ 点参考网，用 $V_{\alpha p/m^2}$ 在原始标号上选点。它和 $R_n$ 都只从 $R_N$ 删去 $O(m)$ 个距中心 $O(1/\sqrt m)$ 的点。

对 $Y,X,R_N,R_n,R'_p$，任一经验势与 $U$ 的一致差为 $O(1/m)$。对一般可行者，把每点质量摊到截断胞内面积 $\alpha/\ell^2$ 的子集上，位移 $O(1/m)$，所得密度为 $1+O(1/m)$ 乘一个与 $Q$ 对称差 $O(1/m)$ 的集合的示性函数。参考网可用同样论证取边长 $m$。中心邻域内 $U(z)=U(c)+O(1/m)$。故
$$
 S(Y)-S(X)=p(n-p)U(c)+O(n),\qquad
 S(R_n)-S(R'_p)=p(n-p)U(c)+O(n).                                  \tag{3}
$$
第二式可先各自与整网比较。这里允许 $O(m^2)$ 对删点内部配对，误差不超过 $O(n)$。

按 [BendingScore 第 6 节](../../paths/BendingScore.md) 的梯形求积和势的二次余项，
$$
       \mathcal B_p(\ell)-S(R'_p)=O(nmg).
$$
若 $mg\to\infty$，更有
$$
 \frac{\alpha}{pmg}\big(\mathcal B_p(\ell)-S(R'_p)\big)\to C_0,
 \qquad C_0=\int_0^1 (U(x,1/2)-U(c))\,dx .                        \tag{4}
$$
确实在边长 $m$ 处，上半平移给出该文原始高度场 $\mathbf1_{y>1/2}$。选点在平移前进行。按平移后的势重选时，两个选择只在中心半径 $O(1/\sqrt m)$ 内的 $O(m)$ 个标号上不同，前述经验势及中心估计使得分差为 $O(n)$。从 $m$ 到 $\ell$ 的体项和表面项误差分别为 $O(nmg^2)$ 和 $O(n(\sqrt m g+g^2))$，见该文 (3) 前后。故 (4) 成立。

所以只要 $S(Y)\ge S(R_n)-O(nmg)$，$X$ 在边长 $\ell$ 上满足亏损 $d=O(mg)$。可以在 $X$ 上使用 [RowClocks 第 2 节](../../paths/RowClocks.md) 的表归约和 BendingScore 第 2 节的外部极限，取较小的固定幂指数。删点区域在任何固定外部紧集之外，$Y$ 在该处与 $X$ 相同。若 $mg\to\infty$，(3) 的误差可忽略。因此对任一此类极限高度 $v$，用原始向上方向表示，有
$$
 \liminf\frac{\alpha(S(R_n)-S(Y))}{nmg}
       \ge {\cal C}(v):=\int_Q U_y(x,y)(\mathbf1_{y>1/2}-v(x,y))\,dx\,dy . \tag{5}
$$
这是 [BendingScore (10)](../../paths/BendingScore.md) 减去 (4)，再用 $p/n\to1$。在 $mg$ 有界时，(3) 只用于得到外部匹配，下面重新计算得分。

## 3. 有界 $mg$ 时的比较

对 $mg\asymp1$，用 $R_n$ 的经验势 $P$。由第 1 节及删去 $O(m)$ 个点有 $\operatorname{Lip}(P-U)=O(1/m)$。取
$$
       \lambda=P(c)+\frac{H\alpha u}{2\pi m^2},\qquad
       f=(P-\lambda)_+ .
$$
在 $|z-c|\le C_3/\sqrt m$ 上一致有
$$
 P(z)-\lambda=\frac H2\left(|z-c|^2-\frac{\alpha u}{\pi m^2}\right)+o(1/m)
$$
对每一固定 $C_3$ 成立。在此盘外，$C_3$ 充分大时有 $P-\lambda\ge c_1|z-c|^2$，由 $U$ 的强凸性即得。第 1 节的最近点估计说明，$R_N$ 中删留方向与 $P-\lambda$ 相反的标号总代价为 $o(1)$，因为每一项为 $o(1/m)$，只有 $O(m)$ 项。因此由距离核的条件负定性
$$
       \frac{S(Y)-S(R_n)}n\le\sum_Y f-\sum_{R_n}f+o(1).             \tag{6}
$$

中心截断照 [BoundedScore 第 3 节](BoundedScore.md)，$G=\chi f$，$\chi$ 在半径 $r$ 内为一、在 $2r$ 外为零。其 (6) 的两式分别适用于 $Y$ 和 $R_n$，误差 $O(r^2)+o(1)$。说明这里没有下界假设 $u\gg m$ 的原因。在 $C_3/\sqrt m$ 盘及其物理直径有界的邻域，$G$ 的单胞振幅是 $O(m^{-3/2})$，$O(m)$ 个单元或饱和剖分的三角形一共付 $o(1)$。角权与面积平均比较时，非负的面积超额可直接丢弃。参考格删点的 $G$ 总和为 $o(1)$，如上所证。在外面，$P-\lambda\gg |z-c|^2$，用 $U$ 的斜率和 $\operatorname{Lip}(P-U)$ 可在单元上作 $O(m^{-2})$ 的一次近似，常数可取与 $r$ 无关，因过渡区 $|P-\lambda|\le C r^2$。该文 (7) 此时直接由平方配方得出。有特殊三角形向邻片收费时，把中央小盘边缘再加宽固定物理距离即可。因而该节的吸收及参考胞求积给所需估计。

外部 $(1-\chi)f$ 的比较逐项用 BoundedScore 第 4–5 节。其匹配、平方和与分组只要求缓冲中有 $d=O(1)$ 的几何估计，来自第 2 节的 $X$。混合二阶导数收敛及边导数估计由参考势 $P$ 得到，外部的极限测试函数仍为 $(1-\chi)(U-U(c))$。每个正缺数组损失 $q_D(1-\chi(z_D))(U(z_D)-U(c))$，$k$ 偶而取了较小奇偶类时还损失 $U(0,0)-U(c)$，两者在 (6) 的势和尺度计。令 $r\downarrow0$，得到 (5)，在任一固定外部紧集有正缺额或选错奇偶性时存在严格正的附加损失。若 (5) 取等，按 BoundedScore 第 6 节重排和 [NoBubbles](NoBubbles.md)，得完整外部匹配和 $O(1/m)$ 物理位移。

## 4. 达到上界

所得 (5) 的极限满足 [BendingScore 第 2 节](../../paths/BendingScore.md) 的锥序、截短变差及逐排能量下界。由该文第 4–5 节，$\mathcal C(v)\ge C_1\sqrt E$，等号剖面如 BoundedScore 定理 1。另一方面保留 $R_n$ 所用的标号，按 BendingScore 第 6 节的单前沿构造，$E_m\to1$ 时必要时使用 [SecondBend 第 5 节](../../paths/SecondBend.md)。允许增加 $o(g^2)$ 的正压缩量以保证严格可行。任一此类构造与 $R_n$ 的单位坐标位移为 $O(g/m)$，水平项及分母修正为 $O(g^2/m)$。沿线段得分梯度除以 $n$ 一致逼近 $\nabla U$，因分离性保留常数倍，经验测度弱收敛到均匀概率，截断单位方向核即可。积分一阶变分给出
$$
      \frac{\alpha(S(R_n)-S(\text{构造}))}{nmg}
                        \longrightarrow \mathcal C(v)=C_1\sqrt E .
$$
这一步同样适用于任何固定表格的提升，右端换为相应剖面的 $\mathcal C$。结合 (2)、(5) 即证 (1)。一致断言由抽取违例子列得到。$\square$

