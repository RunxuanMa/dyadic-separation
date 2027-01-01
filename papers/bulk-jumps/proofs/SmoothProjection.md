# 在所有近直通链上同时作区间平均和斜率投影

[SlopeProjection (8)](SlopeProjection.md) 对每对链用最大的压低量。这里先在横向平均。平均缩小了压低量，也会抹掉需要测试的链斜率。解决办法是保留一部分原函数，同时改变计算投影的内积。端部要用偶延拓函数、奇延拓导数，且须先在两侧选出足够长的无盘区。

## 1. 有固定排号的辅助链

取 SlopeProjection 的单一普通层 $P,Q$，$h,N,L,D_*,b_*,Z,U,F_{PQ},J_{PQ}$ 及两截面 $l,r$ 同该文。$D_*=\sqrt{h(1+N)L}$。这里只要求
$$
     D_*^2\lesssim \lambda^2\rho,\qquad
        1\ll \rho=o(U),\qquad 0<\lambda\le1/2 .
$$
在距两侧面不超过 $2\rho+5$ 的条带，要求公共格标号误差 $\le A=o(1)$。在此层列出该文 (4) 全部辅助链。另要求每条链全程保持其参考排号，法向误差小于充分小的固定常数。后者可由 SlopeProjection (2) 得到，但下文的应用中直接由另一套圆盘给出。所有辅助链仍有 $B_i^2=\int_l^r |v_i'|^2\le C A$。

**定理 1。** 在上述条件下，
$$
 \boxed{\begin{split}
 G_{PQ}\le C(F_{PQ}+A J_{PQ})+C Z h m^{-3}
   +C Z b_*\bigg[&
       \sqrt{\rho}+h\sqrt{\lambda(1+N)L}+h\sqrt A\\
       &+\frac{h}{\sqrt{\rho}}\left(1+N+\sqrt U\, b_*\right)\bigg] .
 \end{split}}                                                     \tag{1}
$$
$\sqrt{\rho}$ 的代价只对两原链付一次。$b_*$ 在侧面附近的原链步若取整步而不是部分步，可照样用整步给出的范数上界；以下取这样的上界。工作区两端外若需再加宽固定格，原链的能量界也取在这些缓冲内。

## 2. 检验空间

平移横坐标，记截面间为 $I=[0,d]$。函数先对两端偶反射并以 $2d$ 为周期延拓。导数则奇反射。设 $K_+,K_-$ 分别为对偶、奇延拓的函数用 $[-\rho/2,\rho/2]$ 上的均匀概率作卷积，再限制回 $I$。均为 $L^2(I)$ 上的自伴压缩算子，因为在整个周期内成立，且保持相应对称性。$K_+$ 保序，定常值不变。置
$$
        S=\lambda I_d+(1-\lambda)K_+^2,\qquad
         T=\lambda I_d+(1-\lambda)K_-^2 ,
$$
$I_d$ 表示恒等算子。于是 $(S v)'=T v'$，且
$$
 \langle v',(S w)'\rangle
   =\lambda\langle v',w'\rangle
             +(1-\lambda)\langle K_- v',K_- w'\rangle
             =:\langle v',w'\rangle_* .                            \tag{2}
$$
不须假定原函数在两端为零。初值或终值的偏移至多 $C\sqrt\rho\,\|v'\|_2$，这个界其实对整个区间成立。

[同列比较 (5)](SlopeProjection.md) 的局部版本对 $i<j$ 给出
$$
    (v_i(x)-v_j(x))_+
       \le C D_*\big(\|v_i'\|_{L^2(I_x)}+
                       \|v_j'\|_{L^2(I_x)}\big)+C m^{-3},
       \quad I_x=I\cap[x-C D_*^2,x+C D_*^2].                      \tag{3}
$$
确实，用到的干净段和到该段的连接都在该区间内，Cauchy 只在这里作。固定排号假设使同一比较适用于所有 $x$。靠近端部可向内找干净格段。对某个函数 $v$，局部范数平方关于 $x$ 的积分至多 $C D_*^2\|v'\|_2^2$，由 Fubini。$K_+^2$ 的核在 $I$ 上密度至多 $C/\rho$，故对该局部范数取平均至多 $C D_*\|v'\|_2/\sqrt\rho$。由 (3)
$$
 \begin{split}
     \sup(Sv_i-Sv_j)_+
       &\le C D_* (\lambda+D_*/\sqrt\rho)(B_i+B_j)+C m^{-3}\\
       &\le C D_*\sqrt{\lambda}
                (\|v_i'\|_*+\|v_j'\|_*)+C m^{-3}.                \tag{4}
 \end{split}
$$
后一式用 $D_*/\sqrt\rho\lesssim\lambda$，以及保留下来的恒等算子份额。

按 [SlopeProjection (6)](SlopeProjection.md) 在 (2) 的内积里逐条取凸组合 $q_i$，两端 $q_0=v_0,\ q_{s+1}=v_{s+1}$，实际测试 $w_i=S q_i$。代入该文 (7)–(8) 得
$$
 \begin{split}
    \|q_i'\|_*&\le b_*,\qquad
                   \langle v_i', w_i'\rangle\ge0\quad(1\le i\le s),\\
    \sum_{i=0}^s \sup(w_i-w_{i+1})_+
       &\le C D_*\sqrt{\lambda h}\ b_*+C h m^{-3}.
 \end{split}                                                      \tag{5}
$$
所有 $w_i$ 一致有界。两侧面及内侧一格上 $|w_i|\le C A$，因为 $S$ 只取本点及距离至多 $\rho$ 的值。链上的插值顶点都在有标号缓冲内。另有
$$
     w_i'=d_i^{(1)}+d_i^{(2)},\qquad
      \|d_i^{(1)}\|_2\le\sqrt\lambda\,b_*,\qquad
      \|d_i^{(2)}\|_\infty\le C b_*/\sqrt\rho,                     \tag{6}
$$
分别取 $\lambda q_i'$ 与 $(1-\lambda)K_-^2 q_i'$，第二项对 $K_-q_i'$ 再作一次 Cauchy 平均。特别地 $\|w_i'\|_2\le b_*$，因 $T$ 是正的自伴压缩。

## 3. 同一条原链控制全层的角偏差

其余记号按 SlopeProjection §5。在第 $i$ 个小层的 $\mathcal O_i$ 上，除该文 (9) 还使用
$$
                 \sum_{\mathcal O_i} l_f |a_f b_f|
                    \le C h_i Z (1+N+\sqrt U\, b_*) .              \tag{7}
$$
这里必须用原层下链 $P$，不把右侧的 $b_*$ 换成新增链的斜率。

按 [SlantLayers 引理 2](SlantLayers.md) 的列估计。$|b_f|\ge1/4$ 的步由 $\sum l_f b_f^2$ 即可。在内部按物理横坐标单位列箱 $I'$ 计中点。将列箱左右加宽十，在整个原层高度并留十格缓冲，记三角形费用 $n_{I'}$，则 $\sum n_{I'}\le C N$。对于 $|b_f|<1/4$ 的步，取 $P$ 上最近的横步 $e(I')$，有
$$
            |b_f|\le C(n_{I'}+|b_{e(I')}|).
$$
$n_{I'}$ 不小则直接成立。很小时，沿同一加宽列内的简单邻片路比较两边方向模 $\pi/3$，转角误差和受片费用控制，所问两角都在离水平不到 $\pi/6$ 的同一小角区内。这一比较不需要整块都能发展。每小层在此箱有 $\sum l_f |a_f|\le C h_i Z$，对截力沿横坐标积分，因为 $|a_f|>.9$。靠截面固定格数的箱直接用这个界。合计再用 $\sum |b_{e(I')}|\le C\sqrt U b_*$，得 (7)。不同小层共用 $N$，其系数为 $h_i$，总和只用 $\sum h_i=h$。

## 4. 功估计

用 SlopeProjection (10) 的小层平衡。第一项按 (5) 相加。对含 $\Delta w_i$ 的项，(6) 的第一部分用横截力、$\sum l_f b_f^2$ 的两次 Cauchy，第二部分用 (7)，得到
$$
      C h_i Z b_*\left[\sqrt\lambda+
                       \frac{1+N+\sqrt U b_*}{\sqrt\rho}\right].
$$
辅助链的公共水平最小流项由 (2)、(5) 非负，超额力项在每条链上至多 $C Z B_i b_*\le C Z\sqrt A\,b_*$。所有侧面和体力按 $C(AJ_{PQ}+F_{PQ})$ 计。最后上下两原链读数由 $S v_0,S v_{s+1}$ 换回原值，因每口质量 $O(Z)$，只多付 $C Z\sqrt\rho\, b_*$。由 SlopeProjection (11) 后的相加方式得 (1)。$\square$

**反向检查。** 只平均而不保留恒等部分时，(4) 中从原导数换到新范数的费用没有这里的上界。只在普通内积中对原斜率作投影再平均，也不能保证 (5) 的符号。该估计的应用和指数见 [SmoothedSections](SmoothedSections.md)。
