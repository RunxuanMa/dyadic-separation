# 固定减少至少两点时，可行端点和中央得分的精确量级

取 [TwoOpen (1)](TwoOpen.md) 的任一固定负错配轨道，使用该文的 $t(\mu),U_p,D_p$。$n$ 为完整网格 $X$ 的点数，$p$ 为减少点数。

**定理 1**　固定整数 $p\ge 2$，则
$$
 \boxed{\displaystyle \frac{N(\ell T_{n-p}-1)}B\asymp(\log k)^2.}    \tag{1}
$$
对每个固定 $C_0>0$，存在 $c>0$ 使得一致地
$$
 \boxed{\displaystyle
  F_{n-p}(t(\mu))-(S(X)-U_p)\asymp(\log k)^2
    \quad(-C_0\le\mu\le c(\log k)^2).}                             \tag{2}
$$
在有界参数且 $t(\mu)\le T_n$ 时，(2) 也适用于 $F_{n-p}(t(\mu)+)-D_p(t(\mu))$。所有结果都是全局的。式 (1) 即 $T_{n-p}-T_n\asymp(\log k)^2/k^5$，因为 $N(\ell T_n-1)/B$ 有界。这里的常数允许依赖轨道和 $p$。

**定理 2**　固定 $p\ge 1$，物理间距至少 $1-C_0B/N$。对所有 $n-p$ 点构型 $Y$，
$$
                        S(Y)\le S(X)-U_p+C(\log k)^2.              \tag{3}
$$
若 $S(Y)\ge S(X)-U_p-C_1(\log k)^2$，则 [ExteriorMax](ExteriorMax.md) 的匹配可取原奇偶类 $X$（允许方形对称），所有增删点都在物理方心 $o_\ell=(\ell/2,\ell/2)$ 的 $C\log k$ 邻域，外部真实位移 $O(B\log k)$。特别地，在 (2) 的区间中，所有全局最优者都有此性质。

(1) 的上界见 ExteriorMax 推论 2，(1) 和 (2) 的下界见 TwoOpen 定理 1。显然在有界参数且 $t\le T_n$ 时有
$D_p(t)=S(X)-U_p+O(1)$，因为完整网格点数的每个闭可行者都在 [CycleGrids §§3–4](../../paths/CycleGrids.md) 的匹配下有 $O(B)$ 位移，分数和 $S(X)$ 相差 $O(1)$，删除代价变化 $O(p/k)$。应用 (3) 与 TwoOpen 推论 2 即得右迹断言。下面证明定理 2。

## 1. 单点价格及两个奇偶类

令 $X_e$ 为参照网格的奇偶类 $e$，在物理坐标定义单位方形得分的单点价格
$$
   C_e(z)=\ell^{-1}\sum_{a\in X_e}|z-a|,\qquad
   \mathcal U(x)=\int_{[0,1]^2}|x-y|\,dy,\qquad o=(1/2,1/2).
$$
对所有物理方形中的 $z$，写 $a_z=|z-o_\ell|$，有
$$
 \begin{aligned}
 |\nabla C_e(z)|&\le C(1+a_z),\\
 c a_z^2-C&\le C_e(z)-C_e(o_\ell)\le C(1+a_z^2).
 \end{aligned}                                                     \tag{4}
$$
格点处梯度只算非自项。确实，方向核的黎曼和误差为 $O(k)$（未归一）。在格距 $R$ 至 $2R$ 的区域，每格误差 $O(1/R)$，近处有界项与方形边缘 $O(k)$ 项直接估计即可。因此梯度与 $|X_e|\nabla\mathcal U(z/\ell)/\ell$ 相差 $O(1)$。$\nabla\mathcal U(o)=0$，其 Hessian 连续且在闭方形上一致正定。核的二阶导数的模至多 $C/|x-y|$，在小圆盘中积分一致小，而任一固定非零方向二阶导数沿该方向所在直线外为正。沿线积分并吸收线性误差即得 (4)。所以
$$
                             U_p=p C_0(o_\ell)+O_p(1),              \tag{5}
$$
这里带自变量的 $C_0(\cdot)$ 指 $e=0$ 的价格。确实，删点之间的重复计价有界，亦可直接删 $p$ 个距方心有界的点。

当 $M,k$ 都是偶数时，$|X_1|=n-1$，且
$$
                 S(X)-S(X_1)=n\mathcal U(0,0)+o(n).               \tag{6}
$$
为验证它，将左侧写成
$$
 \frac12\sum_{i=0}^M\sum_{l=0}^k(-1)^{i+l}
                \sum_{z\in X\cup X_1}|(i/M,l/k)-z/\ell|.
$$
对固定 $y=z/\ell$，距离函数 $G_y(x)=|x-y|$ 的双重交错和为四角值的均值加上一致的 $o(1)$。一维偶数分段时，
$$
  \sum_{i=0}^M(-1)^i F(i/M)
       =\tfrac12(F(0)+F(1))+\int_0^1 b_M F',
$$
其中 $b_M$ 在网格小区间上交替为 $-1/2,+1/2$。两次应用，余项为用 $b_M,b_k$ 测试四条边的一阶导数及用 $b_M b_k$ 测试混合导数。它们皆趋零，因为测试函数有界且弱星趋零，而被测函数族在 $L^1$ 中紧。边导数有界且依 $y$ 几乎处处连续，混合导数按上面的局部可积界同样给出 $L^1$ 连续性。公式可先把距离换成 $\sqrt{|x-y|^2+\epsilon^2}$ 再令 $\epsilon\downarrow0$。对 $z$ 作普通黎曼和即证 (6)。


## 2. 盘外的得分

取 ExteriorMax 定理 1 的匹配，记删点和增点分别为 $D_-,D_+$。令 $R=C\log k$ 充分大，按其 §2 在所有中心周围截断并恢复墙法向。由该文 (1)、(11)，有
$$
       \|f\|_\infty\le CBR,\qquad
       \sum|\nabla_P f|+W_0\le CBR^2 .
$$
在原格上看截断恢复场 $w$ 对全体格点的一阶贡献。它是 $f,f\circ\mathcal I$ 的固定有界系数线性组合。每个数组在相应的层坐标下均有全群平均为零的表示，由奇性即知。以 $B R^2$ 的固定倍数归一后，可用 [KernelSums 引理 1 及 §3](KernelSums.md)。奇格先平移一个整数标号至偶类，相位的常平移不改变变差，核中心作相同平移。也可以直接按模 $2g$ 分组证明，频率和区间估计原样成立。记 $\mathcal K(u)=u/|u|,\ \mathcal K(0)=0$。于是
$$
 \left|\sum_{a\in X_e}\nabla C_e(a)\cdot w(a)\right|
 =\left|\frac1\ell\sum_{b\in X_e}\sum_{a\in X_e}
                      \mathcal K(a-b)\cdot w(a)\right|
 \le C\,\frac{n k}{\ell}\, B R^2\le C R^2.                          \tag{7}
$$
恢复之前的盘外场只再花费 $O(k W_0)=O(R^2/k)$。这里没有假设盘外的状态可以单独补全为可行者。

## 3. 盘内的得分与中心位置

各组中心取原物理方形中的 $z_i$，置 $a_i=|z_i-o_\ell|$，净删点数为 $d_i>0$，$\sum_i d_i=|X_e|-n+p$。由 ExteriorMax (13)，盘内真实位移的一阶项满足
$$
      \left|\sum_{\rm 盘内已配对}\nabla C_e(a)\cdot w^*(a)\right|
                      \le C(1+\max_i a_i).                         \tag{8}
$$
确实，对每个标号取最近中心，使用 (4) 和带距离权的位移和。折回不增 $H$ 距离，因为 $H(i,l)=\max(|l|,(|i|+|l|)/2)$。没有组时上式取零。

删除、移动、增加三步总共给出
$$
 \begin{aligned}
 S(Y)=S(X_e)
 &-\sum_{a\in D_-} C_e(a)+\sum_{a\in D_+} C_e(a)\\
 &+\sum_{a\notin D_-,\,a\in X_e}\nabla C_e(a)\cdot w^*(a)+O(1).
 \end{aligned}                                                     \tag{9}
$$
有界数目的增删点之间直接估计。增删点与匹配点相互作用的位移修正为 $O(\sum |w^*|/\ell)=O(1)$。匹配点之间的二次余项也为 $O(1)$，因为单位方形中每点对其他标号的倒距离和为 $O(n)$，故余项绝对值至多 $C n\sum|w^*|^2/\ell^2$，见 [VacancyLocation §3](../../square/VacancyLocation.md)。尾项没有用到移动后的格点仍然有小位移。

每一组的增删点都在距 $z_i$ 有界处，用 (4) 把位置换至 $z_i$ 的费用为 $O(1+a_i)$。结合 (7)–(9)，再用 (4) 吸收线性项，就得到
$$
     S(Y)\le S(X_e)-\left(\sum_i d_i\right) C_e(o_\ell)
                       -c\sum_i d_i a_i^2+C R^2.                   \tag{10}
$$
当 $e=0$，用 (5) 即得 (3) 及近最优时的中心界。若只能取 $e=1$，则首两项由 (5)、(6) 及 $C_e(o_\ell)=n\mathcal U(o)+o(n)$ 合为
$$
          S(X)-U_p-n\big(\mathcal U(0,0)-\mathcal U(o)\big)+o(n).
$$
括号严格为正，故此类也满足 (3)，且不能近最优。定理得证。$\square$

**范围。** 上界同样适用于少一点，(1) 和 (2) 的下界则使用了两个空位。对固定 $p\ge2$，全局最大值的量级与原点数直接删点严格分开，但尚未证明 $F_{n-p}$ 在任何具体位置跳或不跳。上界证明不排除少一点时存在非平凡全平面单缺口。
