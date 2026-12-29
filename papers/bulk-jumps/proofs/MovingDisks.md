# 距孔边余量随网格缩小的位移界

沿用 [ChainBlocks §2](ChainBlocks.md) 的选择轴、格子和误差测度。用物理长度，$\mathcal K$ 为**当前**参数 $\alpha n/\ell^2$ 的孔放大 $\ell$ 倍，反射处也计入各镜像孔。这里 $\delta$ 表示单位方形中的余量，不是亏损。

## 1. 定理

假设 $|m-\alpha k|=O(1/m)$，$0\le m-\ell=O(m^{-2})$，面积参数在充分接近一的固定内部紧带。取固定 $\beta>0$，
$$
       m^{-1/2}\le\delta\le c,\qquad
       1\le d\le m^{1-\beta}\delta^2,\qquad
       D'=d/\delta,\quad R=m\delta .
$$
对每个固定 $\eta>0$，在 $\operatorname{dist}(\cdot,\mathcal K)\ge R$ 处，除总半径至多 $B$、半径至少一的圆盘外，有完整的实际格标号，且
$$
        \boxed{\quad B=C_{\beta,\eta}D'm^\eta,\qquad
                 |u|\le A=C_{\beta,\eta}\frac{D'}{R}.\quad}       \tag{1}
$$
这里的完整性允许要求任意固定物理厚度的无例外邻域。包括贴墙处，格子与 [ThinDisks](ThinDisks.md) 相同。可以同时要求圆盘总半径 $o(R)$。不假设最优性或应力条件。

## 2. 起始误差和旋转

取 $0<\kappa<\min(\beta,\eta,1)/100$，$\theta=\kappa^2/10$。在固定多个周期中工作。先看离孔至少 $R/2$ 的区域。按 [ChainBlocks (4)](ChainBlocks.md) 的证明，取距各孔至少 $R/4$ 的误差测度 $\nu$，有 $\|\nu\|\le C D'$。对所需各中心 $z$ 和二进尺度 $1\le s\le C m$ 写 $M_s(z)=\nu(B(z,C's))$，常数吸收固定缓冲。删去有某个 $M_s(z)>m^{-2\kappa}s$ 的位置，用同尺度或跨尺度的不交球选择及固定倍扩大，覆盖总半径至多 $C D'm^{2\kappa}$。检验可对实际位置和标号位置同时作，保留单位邻域时预先放大常数。单位例外和浅墙投影深度大于 $m^{-2\kappa}$ 的点已按单位尺度计入。

说明未删处得到的两个逐点估计。位移用镜像投影后的 $u$，邻差指相邻格步。取足够大的固定 $C'$，有
$$
  |u(z)|\le C\left(\frac dm+\sum_s\frac{M_s(z)}s\right),\qquad
  |\Delta u(z)|\le C\left(\frac d{m^2}+\sum_s\frac{M_s(z)}{s^2}\right).
                                                                    \tag{2}
$$
从单位方块起，沿最近外法线扩大，最后接入固定外框，正是 ChainBlocks §2 的方块链。对每级的固定多个相邻方块用 [ExteriorCoordinates (5)](../../paths/ExteriorCoordinates.md) 和 [LatticePhases (3)](../../paths/LatticePhases.md)。相邻拟合在 $z$ 处的模格位置差为 $O(M_s/s)$，旋转角差为 $O(M_s/s^2)$，后者多除一次相交区尺度。外框起始位置误差 $O(d/m)$，角误差 $O(d/m^2)$。不同路径都和同一外框比较。加总后位置误差 $o(1)$，故单位邻域可直接按 [TurningPaths §1](../../paths/TurningPaths.md) 用相邻三角片比较和绕数认定格位，实际点到标号和反过来的对应均成立。单位片的长度误差由 $M_1$ 控制，因而每个格步有第二个界。这里无需沿一条长路选择转角代表。镜面对称按最近标号唯一性相容，周期差 $O(1/m)$。可在边长加宽 $O(m^{-4})$ 后实施一般位置，再取极限，额外逐点误差由 (2) 吸收。

每尺度内每个质量影响 $O(s^2)$ 个格位，故
$$
        \sup |u|\le m^{-\kappa},\qquad
              \sum_{\rm retained\ edges}|\Delta u|\le C D'\log(2m).
                                                                    \tag{3}
$$
这是初始匹配上的和，计入无需投影不等式的横步。在任意半径 $C_1 R$ 的球中，对所取区域内的未删标号，另有
$$
             \sum |u|\le C_{C_1} D'R.                             \tag{4}
$$
确实 (2) 各尺度的贡献至多 $C D'\min(s^2,R^2)/s$，按 $s\le R$ 和 $s>R$ 分别几何求和。外框项由 $R d/m\le D'$ 控制。由半径和 $o(R)$ 知，任一这样的球中因初始删除而损失的标号数为 $o(R^2)$。这一局部估计替代了固定余量版的全域终点假设。

## 3. 转向的末级长度

用 [ThinDisks §§2–3](ThinDisks.md) 的两个密度检验。对 (3) 的绝对邻差测度筛一次，阈值为半径乘 $m^{-\kappa}$，连同初删代价为 $O(D'm^{3\kappa})$。再做 $N=\lceil2/\kappa\rceil+1$ 步，每步筛旧圆盘的半径测度，阈值为半径乘 $m^{-\theta}$。总半径至多
$$
          C_{\beta,\eta}D'm^{3\kappa+N\theta}=o(R).
$$
给每步留 $R/(3N)$ 的缓冲，终段长度改为 $c_{\beta,\eta} R$，足够小使整棵树都在旧缓冲。首长 $\lfloor m^{\theta/8}\rfloor$，相邻长度比例至多 $2m^{\theta/8}$，层数一致有界，因 $m^{1/2}\le R\le m$。旧上界 $A_0$ 下，半径 $r$ 内的可用边平方差和至多 $C A_0 m^{-\kappa}r$。取每段容限 $A_0m^{-\kappa/2}$，首段安全，后段碰旧盘或超容限的概率为 $O_{\beta,\eta}((m^{-\theta}+m^{-\kappa/2})m^{\theta/8})$。这些估计都是以根为中心的检验，不必令远端每一点也通过新检验。

末级再同长转一次，取长排终点，每个终点的单点概率至多 $C_{\beta,\eta}/R^2$。由 (4)，单个终点违反 $|u|\le C_*D'/R$ 或无初始匹配的概率至多 $C_{\beta,\eta}/C_*+o(1)$。先按树的节点数选足够大的 $C_*$，再取大 $m$，即可同时满足所有终点界和路径要求。沿投影不等式倒推，得到新上界
$$
                    C_{\beta,\eta}(D'/R+m^{-\kappa/2}A_0).
$$
取 $N$ 次后即为 (1)。最后按 ThinDisks §4 由内邻斜步恢复浅墙点，因 $D'/R\ge1/m$，真实墙、镜面与参考墙的微小差异均可吸收。$\square$
