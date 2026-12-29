# 斜线与水平线的缩短分布

本篇将 [SlipCost](SlipCost.md) 的价格用于未知的缩短分布。不预设在哪些格排发生缩短。横跨孔边的路径可以根据实际资料选择，不能预先丢掉有大力的接触。使用的是投影长度，和反力大小无关。

## 1. 每个方向的预算

设 $g\asymp1/m$，$\ell=m-E_mg^2/2$，$E_m$ 非负有界，固定充分小正孔极限。取任意可行点集序列，在 [SlipCost (1)](SlipCost.md) 的归一化下 $\mathcal C_m\to C<\infty$。沿子列，在 $0<z<.1$ 中取 $K_{\nu j}$ 的截断弱极限。明确地，对每个整数 $L\ge1$ 取
$$
  \frac1m\sum_j \min(K_{\nu j},L)\,\delta_{z_j}
           \ \rightharpoonup\ \kappa_{\nu,L}(z)\,dz,\qquad
                 \kappa_\nu(z)=\sup_{L\ge1}\kappa_{\nu,L}(z).       \tag{1}
$$
取非负逐项递增的代表。极限对紧支撑连续测试。排距为 $1/m$，所以密度不超过 $L$。水平方向另取只用长排、因子改成 $2/m$ 的极限 $\kappa^{\rm long}_\nu$，有 $\kappa^{\rm long}_\nu\le2\kappa_\nu$ 几乎处处。这里 $K_{\nu j}$ 仍计一排全部实际格邻缩短的正部，和使原问题发生真跳的点数函数无关。

**定理 1**　有非负 $C_\nu$，总和至多 $C$。对每个方向存在非负、关于 $z$ 不增且局部有界的 $H_\nu$ 与非负局部有限测度 $\lambda_\nu$，使
$$
 \begin{aligned}
     &\int_{(0,.1)}\omega_\nu\,d\lambda_\nu\le C_\nu,\qquad
                   \lambda_\nu\ge H_\nu(z)\,dz,\\
     &\kappa_\nu(z)\le H_\nu(z)\,\frac{d(\lambda_\nu)_{\rm ac}}{dz}
                                       \quad\text{几乎处处}.        \tag{2}
 \end{aligned}
$$
特别地，$0<r<.1$ 时有
$$
 \boxed{\displaystyle
       \int_r^{.1}\kappa_\nu(z)\,dz
                         \le\frac{C_\nu^2}{2\alpha^2 c_\nu^2 r^3}.} \tag{3}
$$
可以取 $\kappa_\nu(z)=0$ 于 $z>2D$ 的斜切方向，及 $z>2(R-D)$ 的水平格线方向。这里 $D,R$ 为 [SlitTables](SlitTables.md) 的竖向和斜向支撑值。

**证明。** 采用 [FoldPrice §2](FoldPrice.md) 的单调峰值 $H_\nu$ 及 $\lambda_\nu=-dM$。其构造与 $\lambda_\nu\ge H_\nu dz$ 均未使用该文的逐排缩短条件。取 $C_\nu$ 为 (2) 首项积分，由 SlipCost §§3–4 可相加，且总和不超过 $C$。

对 (1) 的每个固定 $L$，舍去 $o(m)$ 排不影响极限。在固定紧带内舍去遇盘排及 $\rho_j>m^{-1/8}$ 的排。按 [ConeAverage §3](ConeAverage.md) 及格步投影，余下排有
$$
 \min(K_{\nu j},L)\le(1+O(h^2))\big[
   (H_j+c_0+C'\rho_j)(M_{j+1}-M_j+e_j)+(a_j+a_{j+1})T_j\big] .
$$
$h=\sqrt g$，各项记号同该文；$M_{j+1}-M_j+e_j\ge0$。另舍去 $a_{j+1}>m^{-1/8}$ 的排，仍只用 $o(m)$ 排。由 $\sum T_j=O(m\log(2m))$，最后一项的和为 $o(m)$。对两个连续点 $u<v$，即 $H_\nu,M$ 在两处均连续，$u<z_j<v$ 的保留排上 $H_j\le H_\nu(u)+o(1)$ 一致。将第一项的增量扩展至全部排求和，得到
$$
               \int_u^v\kappa_{\nu,L}\le H_\nu(u)\lambda_\nu([u,v]).
$$
令 $L\to\infty$ 后对区间作微分，证得 (2)。这一步只需要绝对连续部分，没有把极限中的集中质量假定为零。

令 $H_*=H_\nu(r+)$。若为零则 (3) 立即成立。否则用 (2) 在两段分别计价，
$$
       \frac{C_\nu}{\alpha c_\nu}\ge
                 \frac{r^2}2 H_*+
                          \frac r{H_*}\int_r^{.1}\kappa_\nu .
$$
算术几何平均即给 (3)。最后，[HoleRounds §5](../../paths/HoleRounds.md) 的一次传播在 $|w|>R$ 或 $|\xi\pm w|>R+2D$ 有固定余量处给 $O(g)$ 位移和 $O(mg^2)$ 总平方差，允许 $o(m)$ 排例外。因此紧含在所述零区的测试上，除例外排外 $K_{\nu j}$ 之和为 $O(mg)=O(1)$。在 (1) 中可舍去例外，即得支撑声明。$\square$

## 2. 路径选择时截断的用法

在某固定紧带取长度不小于固定正数的排号区间（以 $z$ 计），容许随 $m$ 移动。同一截断 $L$ 下，(1) 的各区间质量与极限密度积分相差一致为 $o(1)$。可用端点紧性及无原子性证明。实际标号若采用 [BridgeGrid §1](BridgeGrid.md) 的 $w$ 坐标，则 $z$ 至多有公共的 $O(m^{-2})$ 平移，结论不变。

若已知某个端点冲突量 $Q$ 非负且 $Q\le L$，每条被检路径都满足
$$
                       Q\le\sum_{\nu,j\ {\rm used}}K_{\nu j}+o(1),
$$
就可以把右边每项截到 $L$，再按路径取平均。只要有一项被截断，截断后已不小于 $Q$。费用中某个系数为 $1/2$ 时可改用 $2L$。这样不必以未截断的上界控制落在少数例外排的总量。反过来，(3) 不控制任意指定的单条斜线，也不能任意给每条路径都加上同一条高压线再使用平均。
