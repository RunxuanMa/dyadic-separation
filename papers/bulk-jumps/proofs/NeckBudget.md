# 中线过流与真跳之和，及刚连通时的三次律

用 [MidpointResponse](MidpointResponse.md) 的连续量。仍令 $t=s/\sqrt{\alpha n}$，$f_n(s)=F_n(t)/n^2$。取对数坐标
$$
       z=\log s,\qquad z_*=\tfrac12\log a_*,\qquad
       T=n^{-1/2},\quad e=T\log n,\quad
       \Delta=(s^2-a_*)_+ .
$$
下文的常数在 $s$ 的任意固定内闭区间 $I\subset(0,1)$ 一致，必要时预留稍大的内闭区间。$T$ 不是最大可行间距。以 $j_n$ 记按 $z$ 计、以 $n^2$ 归一的真跳幅原子测度。令 $A_n(z)$ 为正则点的两轴完整跨墙流之和，亦以 $n^2$ 归一，按 [ContactFlow 第 2 节](../../square/ContactFlow.md) 分解。允许任意可测平衡及路径分解，且不要求不同开段沿同一构型延拓。定义正测度
$$
                            \mu_n=j_n+A_n\,dz .                    \tag{1}
$$

**定理 1**　在上述范围内成立以下结论。

1. 对任意闭区间 $[L,R]$，$s=\exp z$，
$$
   \mu_n([L,R])=2\int_L^R D(\exp z)\,dz
                                 +O(T+(R-L)e).                   \tag{2}
$$
这里 $D(s)=\int_{-1/2}^{1/2}(V_a(0,y)-\tau_a)_+\,dy/a$，$a=s^2$。
2. 在每个单点有
$$
    j_n(\{z\})\le t\,[ D(s)+O(e(\Delta+e)+\sqrt T(\Delta+e)^2)] .  \tag{3}
$$
特别地，刚连通的 $|s^2-a_*|\le C e$ 上，原始得分的单次真跳至多 $O(\sqrt n\log^2 n)$。
3. 设 $\delta\downarrow0$，$\delta/n^{-1/4}\to\infty$。用 [MidpointResponse 第 2 节](MidpointResponse.md) 的 $A,v$，有
$$
          \mu_n([z_*,z_*+\delta])
                   =\left(\frac{8v^2}{3A}+o(1)\right)\delta^3.    \tag{4}
$$
只用 (2) 的端点误差会要求 $\delta\gg n^{-1/6}$（此处意为比值趋于无穷）。(4) 需用反向补缝及平移平均来提高分辨率。

这里 $A_n$ 是连续损失中超出角点缩放基准的部分，误差见 (5)。若在 (4) 的窗口内过流积分至多为主项的 $1-\varepsilon$ 倍，则至少有 $c_\varepsilon\delta\sqrt n$ 个不同的真跳。确由 (3) 的 $O(T\delta^2)$ 与 (4) 即得。尚不知道这样的过流缺额是否发生。

## 1. 力分解

给任一全局最优者 $X$，令 $g_i=\nabla_i S$，对单位方形坐标求导。置
$$
 q_n(X)=\frac{\sum_{i,k}(-g_{i,k})_+-S(X)}{n^2},
       \qquad q(z)=-s f'(s)-2D(s) .
$$
正则点选定最优分支及平衡，简记 $q_n(z)=q_n(X)$。则
$$
 \begin{split}
       q_n(X)&=q(z)+O(e),\\
 -\frac d{dz}f_n(\exp z)&=q_n(z)+A_n(z)-L_n(z),
                           \qquad 0\le L_n(z)\le C e^2 .         \tag{5}
 \end{split}
$$
这里 $L_n$ 是两轴上两端均为体力的路径总流量，采用相同归一化。证明如下。由 [PopulationThreshold 第 4 节](../../square/PopulationThreshold.md) 与 [ContactFlow 第 2 节](../../square/ContactFlow.md) 的点胞比较，$g_i/n=\nabla V_a(x_i)+O(e)$，经验测度摊到相应小胞后与 $\rho_a$ 总变差 $O(e)$。这些估计只用内闭区间。用该文对 $\Pi_a$ 的分部积分和 [MidpointResponse (5)](MidpointResponse.md)，即得第一式。第二式的恒等式逐轴从负墙流量中扣除所有体力汇再加回体力到体力的流量，最后用两轴坐标功。正则点所有乘子总量给同一导数，因为把分支速度代入每条活跃行都有等号。

每条体力到体力的路径从该轴分量为正的点走向负的点，坐标递增。由势的对称强凸性与梯度估计，路径在宽 $C e$ 的中线带中。带内只有 $O(ne)$ 个点，各体力相应分量为 $O(ne)$，证得 $L_n$ 界。相同估计表明，按正中线选择最近角点 $P_i$ 时，
$$
          n^{-2}\sum_i g_i\cdot(P_i-x_i)=q_n(X)+O(e^2) .
$$
任意选角时左端不超过 $q_n(X)$，因各坐标独立取最大值后用 $\sum_i g_i=0$。

现在积分 (5)，按左连续和有限半代数分段，扣减闭区间两端时取 $f_n(\exp L)-f_n((\exp R)+)$。用 $f_n(s)=f(s)+O(T)$ 的普遍估计（见[论文 V](../../jumps/paperV-body.tex)，右迹由连续极限取右极限），即得 (2)。也可直接用截断点胞将点集摊开，再把方形外的 $O(T)$ 质量补到内部；反向以步长略大于 $t$ 的平移三角格填 $H_a$，在边界处调整 $O(nT)$ 个点。内闭区间上留有固定面积以调整数目。这给同一误差。由 MidpointResponse，$q$ 是局部 Lipschitz 函数。

## 2. 在中线上切缝

设 $z_2=z+h$，$0<h=o(1)$，$\theta=\exp(-h)$，$b=1-\theta+t$，$w=\sqrt{T+h}$。以下记 $\Phi_n(z)=f_n(\exp z)$。在较小间距的一个最优者 $X$ 中，沿两个轴各切一条宽度 $b$ 的带，带中心在 $[-w,w]$ 内选择。删去带内点，将剩余四块各自绕相应角点放大 $1/\theta$ 倍，如 [SurfaceExchange 第 7 节](../../square/SurfaceExchange.md)。带边选成无点，跨带的坐标间隔严格大于 $(b-1+\theta)/\theta=t/\theta$。保留点在方形内，因只在同侧半区略加宽的范围放大，向对墙有固定余量。

对这一步需要以下中线估计。写 $U$ 为经验势，$k$ 为删点数。可选两条带使
$$
 \begin{split}
 k/n &\le C b(\Delta+h+e),\\
 n^{-1}\sum_{\rm 删}(U(x_i)-\tau_a)
      &\le 2bD(s)+ C b\left[
           \sqrt{T+h}(\Delta+h+e)^2+(h+e)(\Delta+h+e)\right].     \tag{6}
 \end{split}
$$
确实，每一旧点都有 $V_a(x_i)\ge\tau_a-C e$，由 PopulationThreshold (1)–(2)。距中线 $O(w)$ 的点因而只能出现在距两端不超过 $C(\Delta+w^2+e)$ 的范围。这里用 $V_a(x,y)\le V_a(0,y)+C x^2$，在边中点附近沿中线向内有一致的正势降率，且边中点势超出阈值的正部为 $O(\Delta)$。远离 $a_*$ 时同一常数界由紧性给出。半径 $t/2$ 圆盘计数证得第一行，对每个带中心成立。

对第二行先用 $(V_a-\tau_a)_+$ 上界，另付 $C e k/n$。每条带均匀选中心，命中概率至多 $b/(2w)$，且只命中距中线 $w+b/2$ 内的点。将点摊到半径 $t/\sqrt3$ 内的截断胞，所得密度至多 $1/a$。对每个命中可能点的胞，权重上界可用相应中线上 $(V_a-\tau_a)_+$ 加 $C(w^2+t)$，纵坐标越出方形时先截回。误差只需在总端长 $O(\Delta+w^2+e)$ 内计。越出方形的部分厚度 $O(t)$，其权重至多 $C(\Delta+w^2+t)$。扩大横宽后的因子 $(2w+b+O(t))/(2w)=1+O(\sqrt{T+h})$，而 $D(s)\le C\Delta^2$。据此取平均即得 (6)。

需补回 $k$ 个点。原点移动至多 $C h$，可在阈值下方距阈值 $C_3(h+e)$ 至 $C_4(h+e)$ 的势带放入新点。先选 $C_3$ 足够大，由原点的势下界和 Lipschitz 界留出严格余量。再选 $C_4$ 足够大，由 PopulationThreshold (10) 保证面积，平移平均一个格距 $2t/\theta$ 的方格可放至少 $k$ 个。此时接触只可能发生在各保留块内部，可再作任意小的额外放大而保持跨块和新点严格分离，故也得到较大间距的右迹比较者。

只移动保留点时，用距离和的凸性作下支撑，代价至多 $(\theta^{-1}-1)q_n(X)+O(h k/n)$，因给删点任意补角即可。增删时用 [Marginal (3)](Marginal.md)，势与原势相差 $O(h)$，二次项绝对值为 $O((k/n)^2)$。从而
$$
 \begin{split}
 \Phi_n(z)-\Phi_n((z+h)+)
  &\le h q_n(X)+2(h+t)D(s)+C\mathcal R,\\
 \mathcal R&=h^2+(T+h)\left[
    \sqrt{T+h}(\Delta+h+e)^2+(h+e)(\Delta+h+e)\right].            \tag{7}
 \end{split}
$$
这里误差对 $h$ 没有正下限要求。

为证 (3)，只切一条宽 $t$ 的竖带。取 $h=0$，$w=\sqrt T$，(6) 的 $2tD$ 改为 $tD$。补点同上。保留点先各自以本侧的外墙为中心作任意小的横向放大（即左块以左墙为中心，右块以右墙为中心），横坐标原来不同的块内接触都能严格打开。再任意小扰动各保留点横坐标至互异，打开竖直接触。这个 [SurfaceExchange 第 6 节](../../square/SurfaceExchange.md) 的办法保持新点及跨带距离的严格余量。令扰动趋零，即得 (3)。

## 3. 反向补缝

现从较大间距 $s_2=\exp(z+h)$ 的最优者 $Y$ 出发。以下只需 $T=o(h)$。以各自最近角为中心缩至 $\theta$ 倍，间距至少 $t$，且中间两条宽 $1-\theta$ 的带完全空出。用 (5) 后的角点公式及凸性得到至少 $h q_n(Y)-C(h^2+h e^2)$ 的归一得分增量。

记 $a_2=s_2^2$，$\Delta_2=(a_2-a_*)_+$。把空带各侧留出 $t$，在剩余两条窄带与 $H_{a_2}$ 的交上插入间距 $t$ 的三角格。两带相交处属于固定中央孔。用平移平均，至少有一个相位使命中点的归一化超额势之和满足
$$
 \begin{split}
 \frac1n\sum_{\rm 新}(V_{a_2}-\tau_{a_2})
   &\ge \frac1a\int_{\rm 窄带}(V_{a_2}-\tau_{a_2})_+\\
   &\ge 2(1-\theta-2t)D(s_2).
 \end{split}
$$
最后一步用横向截面在中线取势最小，且 $a<a_2$。新点数 $k$ 对每个相位均有 $k/n\le C h(\Delta_2+h+e)$，同 (6) 的第一行。可在旧点中删等量势至多 $\tau_{a_2}+C(h+e)$ 者，用缩前的势计。这由 PopulationThreshold 的点胞总变差界及阈值上侧势带面积下界得到，因 $k/n\le C h$，先选充分大的带宽常数。缩后经验势与 $V_{a_2}$ 差 $O(h+e)$。同样核算增删和二次项，得到
$$
 \Phi_n(z)-\Phi_n(z+h)
 \ge h q_n(Y)+2(h-2t)D(s_2)
           -C[h^2+h(h+e)(\Delta_2+h+e)] .                       \tag{8}
$$
这里仅比闭约束。严格右迹的下端得分更低，故 (8) 也给含两端跳幅的下界。

## 4. 平移平均

令 $L=z_*,R=z_*+\delta$，$T=o(h)$，$h=o(\delta^2)$，例如 $h=\delta\sqrt T$。由正测度性，
$$
 \frac1h\int_L^{R-h}\mu_n([z,z+h])\,dz
 \le\mu_n([L,R])\le
 \frac1h\int_{L-h}^R \mu_n([z,z+h])\,dz .
$$
对上界用 (7)，下界用 (8)。由 (5)，每个长度 $h$ 的得分损失须再减 $\int_z^{z+h}q_n(r)\,dr$ 并加 $O(he^2)$。与 (7) 或 (8) 的 $h q_n$ 合并，除 $h$ 并积分后总误差仅为 $O(h(\delta+e))$。具体地，把 $q_n$ 减去 $q(L)$，用一致界 $C(\delta+e)$；端点选值与滑动平均的积分只差两端长至多 $h$ 的部分。参数端点的例外值集有限，对平移积分无影响。

两侧的 $2D$ 积分都只差 $O(h\delta^2)$ 的端部，以及 $O((T/h)\delta^3)$ 的系数误差。余下各项的总误差至多
$$
 C\left[h(\delta+e)+\delta e^2+
     \delta\{h+\sqrt{T+h}(\delta+h+e)^2+(h+e)(\delta+h+e)\}\right]
                                                      =o(\delta^3).
$$
于是 $\mu_n([L,R])=2\int_L^R D(\exp z)\,dz+o(\delta^3)$。由 [MidpointResponse (3)](MidpointResponse.md)，$D(\exp z)=(4v^2/A)(z-z_*)^2+o((z-z_*)^2)$，证得 (4)。
