# 先按实际贯通力平均，再正交一次

先前的 [SmoothProjection](SmoothProjection.md) 按排号依次作正交投影。这里让一个函数同时检验夹层内**全部**站点。取各条近直通链上的最小水平力为权。先平均高度，再投影一次，不再付给辅助链数的平方根。允许辅助链在任意多个坏块中换排。重要的是将平滑产生的二阶项留在内积里，处理每一次参考高度换值。

## 1. 输入与结论

取 [TurningPorts §§1–2](TurningPorts.md) 中一个普通层 $P,Q$。两侧截面 $l,r$ 间距 $\asymp U$，$h=o(U)$，原链跨两侧且另有 $\gtrsim U$ 的缓冲，$U=O(m)$，$Y_Q-Y_P=\alpha h$，$N$ 是同文 (4) 的加宽三角形费用。$L=\log(2m)$。$Z$ 是本区各法向截力和体力绝对和的上界。原链切向误差 $O(k)$、法向误差一致 $o(1)$，按实际横坐标插值的 $v_P,v_Q$ 满足 $\|v_P'\|_2+\|v_Q'\|_2\le C\sqrt k$，含缓冲。设
$$
             0<k=o(1),\qquad
           C^{-1}\sqrt k\le A=o(1),\qquad A\le C\sqrt{U k}.
$$
两侧面两格缓冲内距公共格至多 $A$。按 [SlopeProjection §1](SlopeProjection.md) 记开部体力绝对和 $F_{PQ}$、越面法向荷载模和 $J_{PQ}$，各只对截面内非原链节点计。记 $G_{PQ}$ 为下链朝上口减上链朝下口，按原链的 $v_P,v_Q$ 分别测实际法向力的模，两端在内。非普通层不用本引理。令
$$
                  H=h(1+N),\qquad \rho=C_0 H L^2 .
$$

**定理 1。** 在上述条件下，
$$
 \boxed{\quad
 G_{PQ}\le C(1+\sqrt{Uk})F_{PQ}+C A J_{PQ}
       + C Z\left[m^{-5}+\sqrt{k H}\,L (1+\sqrt{Uk})\right].
       \quad}                                                     \tag{1}
$$
$C_0$ 为下文固定的大常数。与 [SlopeProjection (3)](SlopeProjection.md) 相比，$\sqrt{h(1+N)}$ 取代了 $h\sqrt{1+N}$。另保留对 $Uk$ 的依赖。不要求 $H A$ 小。两截面在知道辅助链以前即可选定。

若 $\rho\ge cU$，直接用每口荷载 $\le C Z$、$|v_P|+|v_Q|\le C(A+\sqrt{kU})$ 得 (1)，其中 $c$ 固定充分小。下文设 $\rho<c U$。

## 2. 水平力的分解

记 $\mathcal O$ 为两端在截面间的开部内边、开部到两原链的边及两原链的直接相接边，原链各自的步不算。取向从左到右（垂直时任选），写方向 $(a_f,b_f)$，轴力 $l_f$。列出从开部左侧外端走到右侧外端、两头含越面步、每步 $a_f>0$、$\sum(1-a_f)<1/4$ 的全部近直通路。每条 $\sum(1-a_f)\le2A$，因两外端由半整数格坐标定出，故不同路不共点。仍用真实横坐标，记折线为 $y_i(x)$，令
$$
       \tau_i=\min_{f\in i}l_f a_f,\qquad \tau=\sum_i\tau_i .
$$
从每条链各步扣掉 $\tau_i/a_f$ 的轴力，记剩余轴力为 $l_f^o$，对越面步也扣。这里扣除的是恒定水平流，不假定剩余轴力给出法向平衡。

有下列三个界：
$$
 \begin{split}
     \sum_i \tau_i\int_l^r |y_i'|^2&\le C h Z,\\
     \sup_{x}\sum_{\mathcal O,\ f\ {\rm 跨}\ x} l_f^o |a_f|
                 &\le C h Z,\\
         \sum_{\mathcal O} l_f^o |a_f b_f|
                  &\le C h Z(1+N+\sqrt{Uk}).                     \tag{2}
 \end{split}
$$
第一式用 $\int |y_i'|^2\le\sum b_f^2/a_f$ 及整个夹层加两侧步的 $\sum l_f b_f^2\le C h Z$，后者由法向截力积分。第二式是 [SlantLayers 引理 1](SlantLayers.md) 的流量证明。开部按余下水平力分解向右路径，通往原链的横力合计 $O(Z)$，因为那里的 $|b_f|\ge .75$，各口可用同一条法向截线。体力起止总量 $\le Z$。余下完整左右路不再有近直通路，因为每一条这样的原路已经有一步水平余量为零。每单位流量于是需要 $\sum b_f^2/a_f\ge2\sum(1-a_f)\ge1/2$，含两条越面步。原链直接接触另用口荷载即可。这不要求知道任何辅助链的高度跨度。

第三式按 [SmoothProjection (7)](SmoothProjection.md) 的列箱证明，在整个原层作一次。$|b_f|\ge1/4$ 时用法向平方和。其余步按中点所在的单位横列 $I$ 分组。各列有 $\sum l_f^o|a_f|\le C h Z$，用第二式在加宽列上积分，因 $|a_f|>.9$。比较同列最近的下链步 $e(I)$，有 $|b_f|\le C(n_I+|b_{e(I)}|)$，由加宽列中的简单三角片路比较两方向模 $\pi/3$。$n_I$ 为该列在全高加定宽缓冲的三角形费用，费用不小时直接放大常数。$\sum n_I\le C N$，$\sum |b_{e(I)}|\le C\sqrt{Uk}$。靠侧的固定列可直接用第二式。

## 3. 实际高度的平均

对 $\tau>0$，以 [RankColumns (2)](RankColumns.md) 取可变参考高度 $Y_i$，置
$$
                v=\tau^{-1}\sum_i\tau_i(y_i-Y_i).
$$
在以下完整块中要求排号对应于同一公共格。各块预留两格缓冲后指定给 RankColumns，证明中可取足够小的固定误差。由 (2) 得
$$
             \sum_i\tau_i\operatorname{Var}Y_i
                              \le C N L^2 h Z\le C\rho Z .        \tag{3}
$$
这一步若只用 $O(h(1+N))$ 的坏块总长，会多付一份 $h$。$v$ 是有界变差函数，端点值绝对值至多 $C A$。不要求它在内部有独立于 $h$ 的上界。

对 $I=[l,r]$ 上的有界变差函数 $d$（两头取内迹），以 $S d$ 表示
$$
          w-\rho^2 w''=d,\qquad w(l)=d(l),\quad w(r)=d(r).
$$
按弱解取，唯一且在 $H^2(I)$ 中，由一维有界区间的正定二次型，或先解齐次端值再加边值解。设
$$
        [u,w]_\rho=\int_I (u' w'+\rho^2 u'' w''),\qquad
                       |u|_\rho^2=[u,u]_\rho .
$$
这是模去常数的内积。对任意 $w\in H^2(I)$，分部积分给
$$
 \begin{split}
        \int_I w'\,d(D_{\rm BV}d)&=[S d,w]_\rho,\\
      \|d-Sd\|_2&\le\rho |S d|_\rho,\qquad
      \|w'\|_\infty\le C|w|_\rho/\sqrt\rho .                     \tag{4}
 \end{split}
$$
首式左边用 $d$ 的分布导数测度，包含内跳。两端取迹恰使边项相同。最后一式在长 $\rho$ 的单侧或双侧区间由平均及 Cauchy 得到。若 $d\in H^1$，取 $w=S d$ 还给 $|S d|_\rho\le\|d'\|_2$。

**引理 2。** $w_1=S v$ 满足
$$
 \sup_I(v_P-w_1)_++\sup_I(w_1-v_Q)_+
       \le C\sqrt\rho\,(\sqrt k+|w_1|_\rho)+C m^{-5}.             \tag{5}
$$

**证明。** 在截面间按宽 $100h$ 至 $200h$ 分块，预留固定倍 $h$ 缓冲。超过固定小费用的块至多 $C N$ 个。其余块按 [SlantLayers 引理 2](SlantLayers.md) 对齐原链，得到完整格，误差小于 [MeanHeights 引理 1](MeanHeights.md) 所需的固定小数。相接好块在公共格一致。沿每条近直链在好块内走的是同排相邻步，排号按此选入 (3)。原链与任一辅助链之间需要的格位均在块及缓冲内。

给定 $x\in I$，在距它 $C\rho$ 内、截面之间取一段长 $\rho$ 的区间，若 $x$ 靠一端即向内取。可以选出互不交、长 $C_4 h L$ 的完整块，总长 $\ge c'\rho$。确实坏块及其周围 $O(hL)$ 的区域长度至多 $C h L(1+N)$，剩余长段可按固定倍 $hL$ 切齐。$C_4$ 先按 MeanHeights 选定，再取 $\rho$ 的大常数。每块用该文长中央区间版本的同一权函数，相加为 $\phi$，有 $0\le\phi\le1,\ \int\phi\gtrsim\rho$。

用原链 $P$ 在 $x$ 的位移作下排基准。所取位置上法向振幅至多 $C\sqrt{\rho k}$，切向误差 $O(k)$。以每条辅助链作上排应用 [MeanHeights (1)](MeanHeights.md)，按 $\tau_i/\tau$ 相加得
$$
        \int\phi [v_P(x)-v]\le C(\sqrt{\rho k}+m^{-6})\int\phi .
$$
反射，用 $Q$ 作基准得另一向。由 (4)，把 $v$ 的平均改成 $w_1(x)$ 只付 $C\sqrt\rho\,|w_1|_\rho$，其中一项用 $\|v-Sv\|_2/\sqrt\rho$，另一项用 $w_1$ 在 $C\rho$ 内的振幅。得 (5)。$\square$

同样用 $P,Q$ 两原链互比，或用 SlopeProjection (5) 的完整段证明，得
$$
                     \sup_I(v_P-v_Q)_+
                                 \le C\sqrt{\rho k}+C m^{-5}.    \tag{6}
$$
用平均法时把上排在所测位置换成 $v_Q(x)$ 亦只付 $C\sqrt{\rho k}$。

## 4. 一次投影及法向平衡

取 $w_0=S v_P$，$|w_0|_\rho\le C\sqrt k$，且 $\|w_0-v_P\|_\infty\le C\sqrt{\rho k}$，用 (4) 在长 $\rho$ 的区间内先按平方平均选点再计两者振幅。若 $\tau=0$ 取 $w=w_0$。否则记 $a=[w_0,w_1]_\rho$，取
$$
        p=\begin{cases}0,&a\ge0,\\
             -a/(|w_1|_\rho^2-a),&a<0,\end{cases}
          \qquad w=(1-p)w_0+p w_1 .
$$
于是 $[w,w_1]_\rho\ge0$，且
$$
       |w|_\rho^2+p^2|w_1|_\rho^2=(1-p)^2|w_0|_\rho^2 .
$$
由 (5)–(6)
$$
 \begin{split}
  \sup_I(v_P-w)_++\sup_I(w-v_Q)_+&\le C\sqrt{\rho k}+C m^{-5},\\
       \|w'\|_\infty&\le C\sqrt{k/\rho},\qquad
       \|w\|_\infty\le C(A+\sqrt{U k}).                            \tag{7}
 \end{split}
$$
两侧面上 $w$ 是对应真实误差的凸组合，模为 $O(A)$，端点内一格也成立，由 $A\gtrsim\sqrt k$。

用 $w$ 测**全部开部点**的法向平衡。两口先用共同的 $w$，再按 (7) 改回，有
$$
 G_{PQ}\le C Z(\sqrt{\rho k}+m^{-5})+C A J_{PQ}
       + C(1+\sqrt{U k}) F_{PQ}
                         -\sum_{\mathcal O}l_f b_f\Delta w .      \tag{8}
$$
在直接跨两原链的边上，原来用 $w$ 时的下减上正好也是 $-l_f b_f\Delta w$。余力 $l^o$ 部分按 (2) 最后一式和 (7) 付
$$
        C h Z (1+N+\sqrt{U k})\sqrt{k/\rho}.
$$
在扣出的链步上，两端越面步骤补入区间内的部分，所多项的绝对和由 $C A J_{PQ}$ 覆盖（越面及内端值均为 $O(A)$）。此时完整扣出项为
$$
 \begin{split}
    \sum_i \tau_i\int_I y_i'w'
       &=\tau [w_1,w]_\rho
                +\sum_i\tau_i\int_I w'\,d(D_{\rm BV}Y_i)\\
       &\ge -C\rho Z\sqrt{k/\rho}
 \end{split}                                                      \tag{9}
$$
由 (3)–(4)。无承载辅助链时此项为零。将 (9) 及余力费用代回 (8)，用 $\rho=C_0 h(1+N)L^2$，得 (1)。$\square$

**反向检验。** 每个原层只用一次实际横流的最小值。若把平均权换成链数权，则 (9) 左边不再是实际功。若不保留二阶项，则有号均值不足以控制每条辅助链的斜率。和 [TwoAnchorTrace](TwoAnchorTrace.md) 合用，(1) 可排除 [HalfReaction](HalfReaction.md) 所述的正量切点回落，不能单凭 (9) 给真实得分对能量的积分上界。
