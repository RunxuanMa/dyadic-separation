# 给三个晶向的全部受力线合计作功

采用 [LinePower](LinePower.md) 的记号，仍在固定孔外、中央开带内。把宏观位移光滑化以后在极限应力上作功。这个量能同时支付可数条线上的费用，既不用对每条线分配一次完整的竖力，也不用假设竖力分散。原接触上的功与光滑化后测得的功可能不同，最后保留这一差额。

## 1. 合计不等式

在开集 $\Omega$ 内令 $\varphi_\delta$ 是任一固定非负光滑单位质量核按半径 $\delta$ 缩小的结果，定义
$$
       W^\delta=\varphi_\delta*W,\qquad
       \mathcal M_\delta=\Sigma:\nabla W^\delta,\qquad
       \mathcal P=\sum_e\mathcal P_e .
$$
只在卷积可用处计算。由 LinePower (1) 和 $\Sigma=\sum e\otimes e\,\tau_e$，$\mathcal M_\delta\ge0$。由于 $\operatorname{div}\Sigma=0$，
$$
    \int\chi\,d\mathcal M_\delta
                    =-\int W^\delta\cdot d\Sigma\,\nabla\chi         \tag{1}
$$
对任意固定紧支光滑测试 $\chi$ 最终成立。$W$ 局部有界，所以左侧在紧块上有界。记任一局部弱极限为 $\mathcal M$。

沿用 LinePower (2)–(3)，对可数条正功线 $L$ 用各自的长度变量 $x$，只在 $p>0$ 处置
$$
         z=\sqrt{p/(2q)},\qquad
           d=d_L,\qquad b=J-d .
$$
于是 $0<2z\le b\le J$。下面各式出现 $p$ 的被积函数在 $p=0$ 处取零。核的支持取在单位球，旋转坐标时也旋转核。

**定理 1。** 对任何相对紧 Borel 集 $B\subset\Omega$ 有
$$
 \boxed{\quad
  \mathcal M(B)\ \ge\ \sum_L\int_{B\cap L} b\rho\,dx
       \ \ge\ \sum_L\int_{B\cap L}\frac{J-d}{J-z}\,p\,dx .
 \quad}                                                          \tag{2}
$$
特别地，在 $B$ 上 $|W|\le C_0$ 时（在一邻域按本质上界取），有
$$
 \boxed{\quad
    \mathcal P(B)
      +\frac{\mathcal P(B)^{3/2}}
                  {2 C_0\sqrt{2G\,\operatorname{tr}\Sigma(B)}}
       \ \le\ \mathcal M(B)
                +2\sum_L\int_{B\cap L}\frac dJ\,p\,dx .
 \quad}                                                          \tag{3}
$$
分子为零时中项取零。若 $\mathcal M(B)\le\mathcal P(B)$ 而实际有正量功，则有正长度的受力线部分，必须同时有 $d>0$ 和 $J>d$。若在 $B$ 的邻域宏观位移几乎处处只有同一个固定方向的分量，且该方向垂直于某个晶向，比如只有原来的竖移，则 (3) 右端最后一项为零。因为在平行于该晶向的线上 $d=0$，另外两向的线上 $b=0$。

## 2. 法向力可以在变窄的横条内移动

在一条线的坐标中，设 $\Lambda_t$ 是法向截力，$m$ 为 $\Sigma_{xy}$。正的三晶向分解给
$$
    \partial_t\Lambda+\partial_x m=0,\qquad
        |m|\le \frac1s\,\Lambda,\qquad \Lambda(dx\,dt)=\Lambda_t(dx)\,dt .
$$
这是因为横向晶线不计，两穿线晶向的切法分量之比为 $\pm1/s$。在一个局部矩形内，若 $\psi$ 是非负连续紧支函数，$t$ 足够小使得所有需要的平移有余量，则
$$
        \int\psi\,d\Lambda_t\ \ge\
           \int\min_{|h|\le |t|/s}\psi(x+h)\,d\Lambda_0(x).         \tag{4}
$$
例如先取 $t>0$ 和光滑 $\psi$，在 $0\le r\le t$ 取
$F(x,r)=\min_{|h|\le(t-r)/s}\psi(x+h)$。由小步分拆，
$F_r\ge |F_x|/s$ 在可微处成立。先对两个测度作同一局部卷积，保留方程和不等式，再对 Lipschitz 的 $F$ 积分，右端随 $r$ 不减。由 LinePower (4) 的弱连续性可去掉卷积，得 (4)。负 $t$ 反向，连续 $\psi$ 用一致逼近。该式保留原子，不断言截力逐点给出同一密度。

## 3. 线上的收费

固定 $L$ 的一个内段。两个横穿方向 $e'=(\varepsilon/2,\alpha)$ 的非负应变测度 $\partial_{e'}(e'\cdot W)$ 各自包含
$$
   \alpha^2\,[J+\varepsilon(u^+-u^-)]\,dx\restriction L
                                 \ \ge\ \alpha^2 b\,dx\restriction L.
$$
沿 $e'$ 平行线对单调函数取左右极限即得，法向有一次 $\alpha$ 的换元，投影中还有一次 $\alpha$。亦可用趋向该线的三角形测试对分布求导。因 $\alpha^2\sum_{e'\not\parallel L}\tau_{e'}=\Lambda$，在稍小内段
$$
  \mathcal M_\delta\ \ge\
                 [\varphi_\delta*(b\,dx\restriction L)]\,\Lambda .
$$
右侧取在固定矩形内的线段，卷积支持在 $|t|\le\delta$，核坐标也按该线旋转。

乘以非负连续紧支测试 $\chi$，逐 $t$ 用 (4)。在右边只保留 $\Lambda_0$ 的绝对连续部分 $\rho\,dx$，写 $t=\delta v$。几乎每个 $x$ 是 $b$ 的 Lebesgue 点。在每个这样的点，**一致地**对 $|h|\le\delta/s,\ |v|\le1$，
$$
 \delta\, [\varphi_\delta*(b\,dx\restriction L)](x+h,\delta v)
                  =b(x)\int\varphi(u,v)\,du+o(1).
$$
误差由 $C\delta^{-1}\int_{x-2\delta}^{x+2\delta}|b(r)-b(x)|\,dr$ 控制。$\chi(x+h,\delta v)$ 也可换成 $\chi(x,0)$。积分并用 Fatou 得 $\mathcal M\ge b\rho\,dx\restriction L$。由于各线右边对长度绝对连续，相交只在零测集，可数相加得 (2) 首式。没有要求光滑尺度固定以后再对每条线选取不同的应力极限。次式用 LinePower (3)。

## 4. 非线性余量及实边界

由 $0<z\le J/2$，
$$
           \frac{J-d}{J-z}\ \ge\ 1+\frac zJ-2\frac dJ .
$$
在所有计费的线取不交并。由 (2) 的 $p z/J$ 项和 Hölder，
$$
    \mathcal P(B)^{3/2}
       \le \left(\sum_L\int_{B\cap L}\frac{p z}{J}\,dx\right)
              \left(\sum_L\int_{B\cap L}2qJ^2\,dx\right)^{1/2}.
$$
按 LinePower (2)，有 $\sum_L\int_{B\cap L}q\,dx\le G\,\operatorname{tr}\Sigma(B)$，另用 $J\le2C_0$ 即得 (3)。$\square$

写明何时可以比较两个功。在 $\chi\in C^\infty_c(\Omega)$ 下，实际构型按同一个 $W_i$ 测试 $\chi W_i$ 得
$$
     \int\chi\,d\mathcal P
         =-\lim_m\frac1\ell\sum_f l_f
           \left(d_f\cdot\frac{W_i+W_j}{2}\right)
                 (d_f\cdot\nabla\chi) .                           \tag{5}
$$
梯度在边中点读，$d_f$ 任一定向。确实 $d_f\cdot\Delta W=g|\Delta W|^2/2$，测试的中点分解精确，Taylor 余项由局部迹有界支付，体力项趋零。若在 $\operatorname{supp}\nabla\chi$ 的开邻域上 $W$ 连续且实际 $W_i$ 局部一致收敛，则 (1)、(5) 给 $\mathcal M(\chi)=\mathcal P(\chi)$。因此当 $\chi\ge0$ 且其上各正功线均为 $d=0$ 时，必有 $\mathcal P(\chi)=0$，用 (2) 的严格余量即可。更一般地可以保留两式右边的差。不能只以平面积分收敛删去该差，尤其在有切向集中力的接缝上。
