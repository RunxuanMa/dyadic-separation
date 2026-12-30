# 把有限增距的得分费用限制在中央六边形外部

[FixedRows](FixedRows.md) 用整块平移判断右可达性。在有界个格距的余量下，原位移放大常数为 $O(m^2)$。为比较实际得分，这里分别估计最大位移与**平均位移**。使用 [DoubleChords](DoubleChords.md) 的平均截线。要克服两个问题，截断一半的可行运动可能压短一条接触，在原位置做的非负一阶修正也可能在截断后反向。

## 1. 有限延拓和实际分数

沿用 DoubleChords (1)–(2) 的 $X,\ell,b,r,A,P,\chi,c_0$，$Y_i=X_i/\ell$。用 $S$ 表示物理距离和，$G_i=\nabla_i S(X)$。以下集合均按**原位置**选取。令
$$
     I=\{i:Y_i\notin Z_m(b)\},\qquad
     H=\{i\in I:Y_i\in Z_m(c_0 b/2)\}.
$$
$H$ 在六边形的内侧过渡区。$C_*$ 取得足够大，使 $Z_m(c_0 b)$ 中每点的每个短边邻点在 $Z_m(c_0 b/2)$ 中。

**定理 1**　$0\le h\le1$，给定 $X_i+W_i$（$i\in I$），这些点在边长 $\ell-h$ 的方形内满足全部间距一约束。设
$$
  \max_{i\in I}|W_i|\le\eta/8,\qquad
  R=\max_{i\in H}|W_i|,\qquad Q=R+mR^2,\qquad A Q\le c_* ,        \tag{1}
$$
其中 $c_*$ 固定充分小，空集上最大值取零。将 $W$ 在其余点取零。则存在同一较小方形中全体点的可行构型
$$
       X_i'=X_i+(1-\chi_i) W_i+D_i,\qquad
       \max_i|D_i|\le C A Q,\qquad
               \frac1{m^2}\sum_i |D_i|\le C P Q .                 \tag{2}
$$
$D$ 支撑于 $Z_m(c_0 b)$。故 $H$ 外所给点全部保留，$H$ 内不要求逐点保留。特别有全局比较
$$
 \boxed{\begin{split}
       \frac{S(X)-(\ell-h)F_n(1/(\ell-h))}{mn}
       &\le -\frac1{mn}\sum_{i\in I}(1-\chi_i)G_i\cdot W_i
                                             +C m P Q\\
       &\le \frac1m\sum_{i\in I}|W_i|+C m P Q .
 \end{split}}                                                     \tag{3}
$$
若 $X$ 是右迹最优者，(3) 正是以右迹为起点、闭值为终点的物理得分差，不含端点跳幅。

**证明。** 用方心 $O$，令 $\theta=8 R^2$，先作
$$
       \widetilde X_i=X_i+(1-\chi_i) W_i+\theta\chi_i(X_i-O).
$$
取仅在 $Y_i\in Z_m(c_0 b/2)$ 保留此改动、其余点还原到 $X_i$ 的 $\widehat X$。其扰动至多 $C Q$，可取 DoubleChords (2) 对应的场 $V$。在至少一端属于 $Z_m(c_0 b)$ 的每条短边上，$\widehat X$ 和 $\widetilde X$ 的两端相同。

核对这样一条短边。令 $u=X_j-X_i$，交换端点到 $s=\chi_i\ge\chi_j$，$\delta=s-\chi_j$。则
$$
 \widetilde X_j-\widetilde X_i
       = u+(1-s)(W_j-W_i)+\theta s u
                         +\delta\big(W_j-\theta(X_j-O)\big).      \tag{4}
$$
在 $s<1$ 时两点都在 $I$ 中，故 $|u+W_j-W_i|\ge1$。由两向量凸组合的平方恒等式，
$$
             |u+(1-s)(W_j-W_i)|^2\ge1-4s(1-s)R^2 .
$$
$s=1$ 时该式直接成立。左边平方内向量与 $u$ 的内积至少 $1/2$，所以加上 $\theta s u$ 后长度平方至少一。最后一项模至多 $C\delta Q$，因此 (4) 的模平方至少 $1-C'\delta Q$。

取 $X'=\widetilde X+C'' Q V$。对上述短边，交叉项至少 $2 C''Q\delta$，平方项非负，长度至少一。其余短边原已由 $I$ 的可行性保证。$D_i=\theta\chi_i(X_i-O)+C''Q V_i$ 满足 (2)，因 $m R^2\le Q$ 及 $A,P\ge1$。在选定 $C''$ 后缩小 $c_*$，保证每点总位移至多 $\eta/4$，原较长点对全合格，中央改动不遇墙。最后对 $S$ 用凸性下切平面及 $|G_i|\le n$ 得 (3)。$\square$

## 2. 第一深窗的两个用法

取 $d\le C$，$b=m^{-2/3}$。此时 $P\le C,\ A\le C\sqrt m$。对任意固定 $C_1$，$R\le C_1/m$ 自动满足 (1) 的小量条件，附加的归一化得分费用至多 $C_{C_1} m R$。在 $R=o(1/m)$ 时为 $o(1)$。若取 $b=C_2/m$，$C_2$ 充分大固定，则 $A,P\le C m$，在 $R\le c/m$ 仍可恢复所有点，附加费用上界为 $C m^2 R$。

在 [SupportBand](SupportBand.md) 及 [PrescribedLoad](PrescribedLoad.md) 的任一内部支撑 $a$，对任一真实闭值全局最优者 $X$ 取此插值。$E=a+\Delta E$ 仍在扩大支撑区间，$h=g^2\Delta E/2>0$。由支撑定义和 (3)，任何满足 (1) 的外部方案都必须满足
$$
             q\,\Delta E \le
       -\frac1{mn}\sum_{i\in I}(1-\chi_i)G_i\cdot W_i+C m P Q .
                                                                    \tag{5}
$$
这里不需要支撑点连续。取 $b=m^{-2/3}$，若 $\max_{i\in I}|W_i|\le C_1/m$，则特别有
$$
                    \max_{i\in I}|W_i|\ge c_{C_1} q\Delta E/m .  \tag{6}
$$
因此对每个固定 $m$，以外部增距所需的最小最大位移 $r_I$ 计，$\liminf_{\Delta E\downarrow0} m r_I(g^2\Delta E/2)/\Delta E\ge c q$。$r_I$ 较大时自动满足此下界。外部能做一阶压缩时也可直接将一阶速度沿射线代入，接触一阶非压缩已足够，非接触对固定网格有余量。用旧的 $m^2$ 放大或 $b^{-2}$ 放大会使 (6) 中丢去一个网格幂次。

## 3. 按实际得分损失积分

在 [InversePressure](InversePressure.md) 的正则段上用 $z=-\ell F_n/(mn)$，$\dot X=dX/dz$，实际平衡 $f_i=G_i/n^2$。对 (2) 中所用的原位置权函数 $\chi$，真实接触 $u_{ij}$ 满足 $u_{ij}\cdot\dot X_i=u_{ij}\cdot\dot X_j$。故
$$
 \sum_i \chi_i f_i\cdot\dot X_i
      =\sum_{i<j}l_{ij}(\chi_i-\chi_j)u_{ij}\cdot\dot X_j
$$
（左式的支撑无墙）。在每条非零项上可选 $\chi$ 较小的外端来读速度，此端在 $H$ 内。按 [DoubleChords (6)](DoubleChords.md) 和 $M=O(1)$ 得
$$
  \begin{split}
    \frac n m\left|\sum_i \chi_i f_i\cdot\dot X_i\right|
                               &\le C m P\max_{i\in H}|\dot X_i|,\\
    1 &\le \frac1m\sum_{i\in I}|\dot X_i|+
                                          C m P\max_{i\in H}|\dot X_i| .
  \end{split}                                                       \tag{7}
$$
第二式用 $-(n/m)\sum f_i\cdot\dot X_i=1$。$\chi$ 不求导。在 $d$ 有界、$b=m^{-2/3}$ 下，对真实开窗的任何这类正则可测部分 $\mathcal R$，
$$
         \boxed{\quad
       \int_{\mathcal R} dz\le
             \frac1m\int_{\mathcal R}\sum_{i\in I}|\dot X_i|\,dz+
                     C m\int_{\mathcal R}\max_{i\in H}|\dot X_i|\,dz .
                 \quad}                                           \tag{8}
$$
右边只取实际最优支上的速度。用固定网格的有限解析分段，逐段选取分支和可测的密墙轴序。允许多个有效轴序时可选右边较小者。$I,H$ 随点取，不用跟踪永久标号。$dz$ 只在正则集上积分，不含开窗任何内部跳幅或两端跳幅。换回单位方形归一化损失 $D$ 时按 InversePressure (3) 有 $dD\le(m/\ell)\,dz$。

**仍缺的部分。** (5)–(8) 排除了只在孔边内侧发生运动、外面几乎不动的一类高压解释。它们仍容许一条贯穿链靠外的位置有非常大的速度，也容许很多支在不同位置接续。支撑点的运动下界本身没有排除连续下折，未证明 $J(n)>0$。
