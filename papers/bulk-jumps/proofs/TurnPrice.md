# 从端点高度冲突推出整数费用

这里把 [FoldPrice](FoldPrice.md) 的逐排缩短前提换成两个端点的高度条件。弯折位置、每排缩短多少、哪些格步接触都不指定。转向时允许借用水平排的横移。其作用能由水平排自身的得分代价完全吸收。

## 1. 单端和双端的价格

沿用 [MovableRays](MovableRays.md) 的端点假设，$Q=\alpha(p^-+p^+-1)_+$。令
$$
 \begin{split}
      P_\nu(a,d)&=\min_{N\in\mathbb N,\ N\ge1}
         \left(\sqrt N\int_a^d\omega_\nu+
                     \frac{1}{\sqrt N}\int_0^a\omega_\nu\right),\\
      P_\nu^0(a,d)&=\alpha c_\nu\min_{N\ge1,\ N\ {\rm integer}}
         \left(\frac{d^2-a^2}{2}\sqrt N+\frac{a^2}{2\sqrt N}\right).
 \end{split}                                                       \tag{1}
$$
$0\le a<d$。有 $P_\nu^0\le P_\nu\le(1+O_b(d))P_\nu^0$。以下 $C$ 为实际构型的 $\lim \mathcal C_m$，见 [SlipCost (1)](SlipCost.md)。$C_\nu$ 为 [RayBudget (2)](RayBudget.md) 的相应方向预算。端点所属的左右侧别固定。

**定理 1**　固定 $\rho$ 如 [EndPaths](EndPaths.md)。存在 $d_*>0$ 只依赖 $b,\rho$。按 MovableRays 定理 1 选择要移动的端和不移动的端，不移动的端必须满足 $Z_\tau>2D$。每个移动端独立指定
$$
                 (a_\tau,d_\tau)\subset\mathcal I_\tau,\qquad
                      0\le a_\tau<d_\tau\le d_* .
$$
若至少移动一端，则存在 $q_\tau\ge0$，在移动端上和为 $Q$，使每个移动端均有
$$
  C_\tau+C_{\rm h,\tau}\ge
              \sqrt{q_\tau}\,P_\tau(a_\tau,d_\tau)
                    +(1-C_{b,\rho}d_\tau^{3/2})\,C_{\rm h,\tau},
             \qquad C_{b,\rho}d_*^{3/2}\le\tfrac12 .             \tag{2}
$$
故
$$
             C\ge \sqrt Q\min_{\tau\ {\rm 移动}}P_\tau(a_\tau,d_\tau).
                                                                    \tag{3}
$$
若同一构型在不同侧或不同端有多个这样的结论，同一方向的预算只能算一次。(2) 可按六方向分别分配，总计仍不超过 $C$。

特别地，在 $A_\pm=R$，$0<X=d\le d_*$，$2D<Y<2R+d$ 时
$$
       C\ge\sqrt Q\,P_-(\max(0,Y-2R),d).                          \tag{4}
$$
对于 $0<X,Y\le d_*$，取两端的 $(0,X),(0,Y)$，可得 $C\ge\alpha c_-\sqrt Q\,\min(X,Y)^2/2$，用方形对称性。若用这一个冲突给全部代价计价，按非负份额拆给两端不能降低 (3) 的下界。

## 2. 如何分配超额

先取闭区间 $J_\tau=[u_\tau,v_\tau]\Subset(a_\tau,d_\tau)$，两端点均为 FoldPrice §2 的 $M,H$ 连续点。在 MovableRays §4 固定 $r$ 后的隔行族上，记
$$
       T_{\tau j}=\min(K_{\tau j},L)+D_{\tau j},\qquad
                D_{\tau j}=\min(K_{{\rm h},\tau,l(j)},L).
$$
$L$ 为大于所有 $Q_r$ 的固定整数。仅移动一端时，除 $o(m)$ 排外 $T_{\tau j}\ge Q_r-o(1)$。移动两端时，在第一端保留下来的线中取 $T$ 最小的一条。它在第二端至多排除 $o(m)$ 个搭档。在第二端剩下的全部搭档上再取最小值。这样两个最小值的和至少是 $Q_r-o(1)$，两族各自除 $o(m)$ 个元素以外均不低于本族所用最小值。没有假定任意两条最便宜的斜线都能接合。

取子列使两最小值收敛，再适当减小极限得到和为 $Q_r$ 的非负 $q_\tau$。在所用隔行族上同时有
$$
     K_{\tau j}\ge q_\tau-D_{\tau j}-o(1),\qquad
        \limsup_m \frac2m\sum_j D_{\tau j}\le C_{b,\rho} C_{\rm h,\tau}^2
                                                                    \tag{5}
$$
第一式只对余下的线要求。无论所选奇偶性如何，隔行族可直接应用 [ConeRows 引理 2](ConeRows.md)，奇数排只需将排号和横标号原点一起平移。可先取奇偶性不变的子列。各方向提取 $M,H$ 用全排，故这种选择不改变相应预算。

## 3. 抵扣转向误差

以下固定一端，略去下标，$J=[u,v],\ l=v-u,\ q>0$。对任意固定 $h_0>H(u)$，按 FoldPrice §3 的有序表证明，保留的表值均在 $[0,h_0]$，半平方和至少 $(q-D_j-o(1))_+$。具体地，在 (5) 中先舍去首套例外盘所碰的 $o(m)$ 排；在其余排用 $K_j\le(1+O(g))b_j^2$ 和 ConeRows (4)。记该文 (6) 的函数为 $G=G_{h_0}$。有
$$
      G\big((q-x)_+\big)
        \ge G(q)\left(1-2\min(1,\sqrt{x/q})\right)\quad(x\ge0).  \tag{6}
$$
确实 $G$ 次可加，因为把两列增量接在一起即可实现平方和相加；其值是在单项上界 $h_0$ 下实现指定平方和的最小总增量。又 $G(x)\le x/h_0+\sqrt x$ 和 $G(q)\ge\max(q/h_0,\sqrt q)$。先对 $x\le q$ 相除，再用非负性，得到 (6)。所以跨越整数换支点时也不用导数有界。

对保留排的 $L_j$ 用 ConeRows (5) 并乘以 $\omega(z_j)$，再除以 $m$ 求和。左端极限为 $\int_{[u,v]}\omega\,d\lambda$。这是因为 $L_j/m$ 单调，保留排间距为 $o(1)$，在 $M$ 连续点处沿保留排趋于 $M$，且端点无原子。具体可给相继排增量在较外一排放一个原子，先在两个连续点间求和，再一致逼近连续权。右端由 (5)–(6) 给
$$
 \begin{split}
   \int_{[u,v]}\omega\,d\lambda
      &\ge G(q)\left(\int_u^v\omega-
          \frac{2\sup_J\omega}{\sqrt q}\,
                       \limsup_m\frac2m\sum_j\sqrt{D_j}\right)\\
      &\ge G(q)\int_u^v\omega
          \left(1-\frac{C_{b,\rho} C_{\rm h}}{\sqrt{ql}}\right).
 \end{split}                                                       \tag{7}
$$
第一步用每隔一排的因子二和 $o(m)$ 个例外，(5) 的一致 $o(1)$ 可加进 $D_j$。第二步用 Cauchy 和 $\sup_J\omega\le C_b l^{-1}\int_J\omega$，后者来自 SlipCost (3)。这里没有用去掉截断后的全部水平费用。

记 $\epsilon=C_{b,\rho}C_{\rm h}/\sqrt{ql}$。若 $\epsilon<1$，必有 $H(u)>0$，否则 $h_0\downarrow0$ 在 (7) 给出矛盾。让 $h_0\downarrow H(u)$。在 $(0,u)$ 用 $\lambda\ge H(u)\,dz$。两式相加，按 FoldPrice §4 对峰值取下界，得
$$
            C_\tau\ge (1-\epsilon)\sqrt q\,P_\tau(u,v).
$$
$\epsilon\ge1$ 时也成立。由 (1) 中试取 $N=\lceil v/l\rceil$，
$$
                    P_\tau(u,v)\le C_b v^{3/2}\sqrt l.
$$
故损失至多 $C_{b,\rho} v^{3/2} C_{\rm h}$。移回水平预算得到 (2) 的内部区间版本。$q=0$ 时直接用非负性。

最后令 $r\to\infty$，再将各个 $J_\tau$ 耗尽至开区间。份额在紧集内取收敛子列，和趋于 $Q$。对正带宽，(1) 只需局部有限个 $N$，因而连续，允许 $a=0$。取 $d_*$ 充分小，(2) 即证。(3) 用 $\sum\sqrt{q_\tau}\ge\sqrt Q$。$\square$

**逻辑范围。** 只知道弱极限的 (3) 式，即 MovableRays 对两种密度之和的下界，不足以直接推出这里的整数费用。证明使用 (5) 在整套隔行斜线上的限制。这里的高度条件是实际端排处能读出的数值，与假设局部构型必须有多少个折弯不同。仍需证明深窗无条件最优者出现哪些高度冲突，或从整张表的全部冲突求得价格。
