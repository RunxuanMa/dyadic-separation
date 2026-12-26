# 独立弯曲各排时的静态证书

## 1. 结论

沿用[折排比较](ZigzagTest.md)的记号，放大到最小间距一，取

$$
 \ell=m+d=kh,\quad h=\sqrt{1-d^2},\quad 0<d<1/2,\quad
 D=(2m+1)^2-3k^2\in\{1,6,9,13,22,25,33,37\}.
$$

令 $X$ 为相位 $0,d$ 严格交替的等步长满排刚核，$n=(m+1)(k+1)$，$t=1/\ell$。我们允许各排独立弯曲。称 $Y$ 满足排内高度条件，如果经过正方形对称后，全体点可以分成 $k+1$ 组，每组 $m+1$ 点，按横坐标递增排列时满足

$$
 \max_{i,j}|y_{i+1,j}-y_{ij}|\le \epsilon/k . \tag{1}
$$

这里用放大后的坐标。不预设不同排之间如何对齐，也不指定点的横坐标。以下得分和参考势一律缩回单位方形计算。

**定理。** 存在绝对常数 $\epsilon,c>0$，对上述八族及充分大的 $k$ 成立。

- 若 $D\le13$，满足 (1) 且间距至少为一的构型就是 $X$，允许对称与重编号。
- 若 $D=22,25,33,37$，对每个满足 (1)、间距至少为一且不与 $X$ 对称等价的 $Y$，选取适当朝向的 $X$，从它删去任意一点得到 $Q'$，则[增删一点上界](MirrorCompetitors.md)满足
$$
 S(Y)\le L_{Q'}(Y)=\sum_{y\in Y,q\in Q'}|y-q|-S(Q')
 \le S(X)-c\sqrt n . \tag{2}
$$
- 后四族存在满足 (1) 的严格增距构型。限制在 (1) 内的严格竞争者得分上确界与 $S(X)$ 的差为 $\Theta(\sqrt n)$。

因而在后四族上，若原问题在 $t$ 没有真跳跃，则必有严格竞争者的得分趋近或超过 $S(X)$，且这些竞争者最终都无法按 (1) 分排。这把待处理的对象具体化了。[移动前沿](MovingFront.md)给出实际反例，对后四族均有违反 (1) 且得分高出至少 $cn$ 的严格竞争者。

## 2. 排内起伏的自洽估计

下文 $C$ 表示可变的绝对常数，先取 $\epsilon$ 足够小。由[折排比较](ZigzagTest.md)知 $m/k\to\alpha=\sqrt3/2$，$\eta=1/2-d$ 满足 $k^2\eta\to D/4$。记

$$
 v_{ij}=y_{i+1,j}-y_{ij},\quad R_j=\sum_{i=0}^{m-1}v_{ij}^2,
 \quad R=\sum_jR_j,\qquad z_{ij}=x_{ij}-i.
$$

由排内横距至少为 $\sqrt{1-v_{ij}^2}\ge 1-v_{ij}^2$ 及两端的墙，$-R_j\le z_{ij}\le d+R_j$。有 $R_j\le C\epsilon^2/k$，$R\le C\epsilon^2$。同列的任意两点纵距至少为 $h-O(\epsilon^2/k)$，而每排起伏总和至多 $m\epsilon/k$。故按首列高度排列各排后，所有列都有同样的次序。记

$$
 u_{ij}=y_{ij}-jh,\qquad H_{ij}=u_{i,j+1}-u_{ij}.
$$

同列横距至多为 $d+R_j+R_{j+1}$，于是 $H_{ij}\ge-C(R_j+R_{j+1})$。又 $u_{i0}\ge0\ge u_{ik}$，故每列满足

$$
 \sum_j |H_{ij}|\le CR,\qquad \max_j |u_{ij}|\le CR . \tag{3}
$$

同列横距因而至少为 $d-C|H_{ij}|$。每个 $z_{ij}$ 都接近 $0,d$ 之一，相邻排在同一列必接近不同的端点。每列可有两种朝向，但任意 $i<i'$ 都有 $z_{i'j}\ge z_{ij}-R_j$，如果两列朝向不同，总有一排从接近 $d$ 降到接近零，矛盾。适当反射后写

$$
 x_{ij}=i+e_jd+(-1)^j a_{ij},\qquad e_j=j\bmod 2.
$$

此时 $a_{ij}\ge-R_j$，且相邻排同列横距为 $d-a_{ij}-a_{i,j+1}$，所以 $a_{ij}+a_{i,j+1}\le C|H_{ij}|$。每列均有

$$
 \sum_j |a_{ij}|\le CR . \tag{4}
$$

对内排 $0<j<k$ 的任一条排内边，检查与上一排和下一排的两条斜边。偶数排以本排的 $i+1$ 点配上下排的 $i$ 点，纵距为 $h+H_{ij}-v_{ij}$ 和 $h+H_{i,j-1}+v_{ij}$。奇数排以本排的 $i$ 点配上下排的 $i+1$ 点，纵距为 $h+H_{i+1,j}+v_{ij}$ 和 $h+H_{i+1,j-1}-v_{ij}$。两条斜边的横距均为 $1-d$ 加上由相应 $a$ 控制的误差。对 $\sqrt{1-x^2}$ 用局部 Lipschitz 界，得到

$$
 |v_{ij}|\le b_0+E_{ij},\qquad
 b_0=h-\sqrt{1-(1-d)^2}=\eta/\alpha+O(\eta^2), \qquad
 \sum_j E_{ij}\le CR \quad(\text{每个 }i). \tag{5}
$$

这里 $E_{ij}\ge0$ 可取为涉及的 $|H|,|a|$ 之和乘常数，由 (3)、(4) 可求和。首末排用 $v_{i,j+1}-v_{ij}=H_{i+1,j}-H_{ij}$ 借用相邻内排的界。由 $v^2\le b_0^2+2|v|(|v|-b_0)_+$，结合 (1)、(5) 得

$$
 R\le m(k+1)b_0^2+C m(\epsilon/k)R,\qquad R=O(k^{-2}). \tag{6}
$$

最后一步固定足够小的 $\epsilon$ 吸收右边第二项。若 $R=0$，则 (3)、(4) 已给出 $Y=X$。其余情形由 $|v_{ij}|\le 2\max|u|\le CR$ 得 $R\le Ck^2 R^2$，所以 $k^2 R$ 有正的统一下界。

## 3. 各列的共同下降量

记 $p_{ij}=k^2u_{ij}$，$s_{ij}=k^2 v_{ij}=p_{i+1,j}-p_{ij}$。由 (3)、(6)，两者一致有界。由 (5) 及 $k^2b_0\to\beta_D=D/(2\sqrt3)$，

$$
 \frac1{mk}\sum_{i,j} (|s_{ij}|-\beta_D)_+\to0,\qquad
 \sum_{i,j<k}|s_{i,j+1}-s_{ij}|=O(k). \tag{7}
$$

第二式用 (3) 对相邻两列求和。令

$$
 c_j=\frac{1}{2\sqrt3\,k^2}\sum_{l=0}^{m-1}s_{lj}^2,\quad
 T_j=\sum_{r<j} c_r,\quad W_k=T_k .
$$

每个 $c_j=O(1/k)$。对每列均有
$$
 p_{i,j+1}-p_{ij}\ \ge\ -c_j-\rho_j,\qquad
 \rho_j\ge0,\quad \sum_{j<k}\rho_j=o(1). \tag{8}
$$

为证 (8)，在偶数排从左墙、奇数排从右墙累加排内横距。于是
$$
 a_{ij}\ge-\frac1{2k^4}\sum_{l\in I_{ij}}s_{lj}^2-O(k^{-7}),
$$
其中 $I_{ij}$ 在偶数排是 $l<i$，在奇数排是 $l\ge i$。相邻两排正好使用互补的区间。将下一排的平方换成本排平方，误差由 $C\sum_l|s_{l,j+1}-s_{lj}|$ 控制。再用同列横距 $d-a_{ij}-a_{i,j+1}$ 和函数 $\sqrt{1-x^2}$ 在 $d$ 处的导数 $-d/h=-1/\sqrt3+O(k^{-2})$。具体地，把横距以刚才的两个部分和给出的上界代替，该上界与 $d$ 相差 $O(k^{-3})$。乘 $k^2$ 后可取 $\rho_j=C k^{-2}\sum_l|s_{l,j+1}-s_{lj}|+C k^{-3}$，由 (7) 可知总误差趋零。

因此存在关于 $j$ 不减的 $V_{ij}\in[0,W_k]$，使
$$
 p_{ij}=V_{ij}-T_j+o(1) \tag{9}
$$
一致成立。事实上对 $p_{ij}+T_j$ 加上 $\sum_{r<j}\rho_r$ 即不减，底端非负，顶端至多为 $W_k+o(1)$，截断即可。

对任意非平凡竞争者序列，提取子列使 $W_k\to W$。由 (6) 及其后的下界，$W$ 有界且正，因为
$$
 W_k=\frac{k^2 R}{2\sqrt3}+O(k^{-1})
 =\frac14\,\frac1{mk}\sum_{i,j<k}s_{ij}^2+o(1). \tag{10}
$$
这里求和中 $i=0,\ldots,m-1$，$j=0,\ldots,k-1$。由 (9)，$|s_{ij}|\le W+o(1)$，再用 (7)，
$$
 4W\le\min(W,\beta_D)^2 .
$$
所以 $W\ge4$ 且 $\beta_D\ge4$。这已证明 $D\le13$ 的断言。

## 4. 剩余四族的得分估计

记中心化单位方形为 $Q$，均匀势为 $U(x,y)=\int_Q|(x,y)-q|\,dq$。对 $0\le r\le1/2$ 定义
$$
 g(x,r)=U_y(x,r)\ge0,\qquad P(x,r)=U(x,r)-U(x,0),\qquad
 A(r)=\int_{-1/2}^{1/2}P(x,r)\,dx .
$$
用 $x_i=i/m-1/2$，$z_j=j/k-1/2$ 作求积点。以下 $\langle\cdot\rangle$ 是 $0\le i<m,\ 0\le j<k$ 上的平均。先令
$$
 Z_{ij}=\begin{cases}
 V_{ij}, & z_j\le0,\\
 W_k-V_{ij}, & z_j>0 .
 \end{cases}
$$
则 $Z_{ij}$ 在各半边均从中线往外不增。我们有
$$
 \frac{\ell k^2}{n^2}\big(L_{Q'}(Y)-S(X)\big)
 \le \left\langle \frac{A(|z_j|)}4s_{ij}^2
                 -g(x_i,|z_j|)Z_{ij}\right\rangle +o(1). \tag{11}
$$

首先 $L_{Q'}(X)=S(X)$。对单点凸权在新位置取次梯度，其与位移的内积给出增量上界。次梯度除以 $n$ 后一致趋近 $\nabla U(x_i,z_j)$，证明同[折排比较](ZigzagTest.md)第 4 节的方向核截断，删去一个参考点和可能的重合项只贡献 $O(1/n)$。放大后的位移乘 $k^2$ 一致有界，横向分量由 (4) 得绝对值平均 $O(1/k)$。最后一列、一排的贡献可略。因此左侧至多为 $\langle U_y(x_i,z_j)p_{ij}\rangle+o(1)$。代入 (9)，$V_{ij}$ 项为 $W_k\mathbf1_{\{z_j>0\}}U_y-gZ_{ij}$。将 $W_k$ 与 $T_j$ 按 $c_r$ 展开，对固定 $r$，
$$
 \frac1{mk}\sum_{i,j}U_y(x_i,z_j)
 (\mathbf1_{\{z_j>0\}}-\mathbf1_{\{j>r\}})
 = A(|z_r|)+o(1).
$$
误差对所有截断位置一致，由连续性及沿纵向积分可知。用 $\sum c_r=O(1)$ 和 $m/(2\sqrt3 k)\to1/4$ 即得 (11)。

设 $B_0=10.69>37/(2\sqrt3)$，$b=\min(W,B_0)$，$\lambda=1/1000$。由 (7)、(9)，$\langle(|s|-b)_+\rangle=o(1)$。又 $|s_{ij}|\le Z_{ij}+Z_{i+1,j}+o(1)$。故
$$
 s_{ij}^2\le b^2 M_{ij}+\delta_{ij},\qquad
 M_{ij}=\min(1,(Z_{ij}+Z_{i+1,j})/b),\qquad
 \langle|\delta|\rangle=o(1).
$$
在 (11) 的代价项可把 $Z_{ij}$ 换成 $(Z_{ij}+Z_{i+1,j})/2$，误差 $o(1)$，因为 $g$ 一致连续且端列有界。因此该代价至少为 $b\langle g M\rangle/2+o(1)$。给平方项的系数加上 $\lambda$ 后用 (10) 扣回，得
$$
 \frac{\ell k^2}{n^2 b^2}\big(L_{Q'}(Y)-S(X)\big)
 \le \left\langle M_{ij} f(x_i,|z_j|)\right\rangle-\frac{4\lambda}{B_0}+o(1),
 \qquad f(x,r)=\frac{A(r)}4+\lambda-\frac{g(x,r)}{2B_0}. \tag{12}
$$
这里用了 $W/b^2\ge1/B_0$ 和 $b\le B_0$。$M_{ij}$ 在每半列从中线到墙不增，且在 $[0,1]$ 内。按它的水平集积分，每层都是始于中线的一段，故
$$
 \left\langle M_{ij} f(x_i,|z_j|)\right\rangle
 \le 2\int_{-1/2}^{1/2}\max_{0\le t'\le1/2}
             \int_0^{t'} f(x,r)\,dr\,dx+o(1). \tag{13}
$$
这只对连续的 $f$ 作部分和求积，不要求竞争者的起伏趋近某个连续函数。

## 5. 一维积分的严格余量

写 $a=x-u$。沿纵向先积分，有
$$
 g(x,r)=\int_{-1/2}^{1/2}
 \left(\sqrt{a^2+(1/2+r)^2}-\sqrt{a^2+(1/2-r)^2}\right)\,du .
$$
关于 $r\ge0$，被积函数递增且凹，后者由 $a^2/(a^2+s^2)^{3/2}$ 随 $s\ge0$ 递减得到，$a=0$ 时直接成立。于是 $A$ 凸，$f$ 凸。被积函数至多为 $2r$，所以 $A(r)\le r^2$。对 $0\le r\le1/10$，有
$$
 g(x,r)\ge r\int_{-1/2}^{1/2}\frac{du}{\sqrt{(x-u)^2+0.6^2}}
 \ge r\,\operatorname{arsinh}(5/3)>1.2r \qquad(r>0).
$$
首步把根式之差有理化，次步用偶对称递减核在边界取最小积分。因此在此段 $f(x,r)\le\lambda-0.031r$，尤其 $f(x,1/10)<0$。凸性说明从 $1/10$ 起 $f$ 至多由负转正一次，原函数的最大值只需检查前一小段和末端。前一小段的积分至多 $\lambda^2/0.062$。

记 $P_*(x)=P(x,1/2)$。由[全局换点](SurfaceExchange.md)第 7.2 节，$2\int_0^{1/2}A(r)\,dr=q_0/2<0.06715$。另有
$$
 P_*(x)\ge0.1719+0.11\min(1/2-|x|,1/4).
$$
事实上 $P_*(x)$ 是区间 $[x-1/2,x+1/2]$ 上一个偶且随绝对值递减的核的积分，因为 $g$ 的被积函数有此性质。所以 $P_*$ 在 $0\le x\le1/2$ 上递减且凹，对 $1/4,1/2$ 两点用弦下界即可。具体值 $P_*(1/2)>0.1719$、$P_*(1/4)>0.2006$ 由以下矩形积分及[有理区间脚本](../../scripts/check_resonant_rows.py)核验，
$$
 \begin{aligned}
 I(a,b)&=\int_0^a\int_0^b\sqrt{s^2+t^2}\,dt\,ds\\
 &=\tfrac13\left(ab\sqrt{a^2+b^2}
   +\tfrac{a^3}2\operatorname{arsinh}(b/a)
   +\tfrac{b^3}2\operatorname{arsinh}(a/b)\right),\\
 P_*(x)&=\sum_{a=1/2\pm x}(I(a,1)-2I(a,1/2)).
 \end{aligned}
$$
$I(0,b)=0$，和式按两个符号分别计入。公式可对两个上限求导核对。

令 $v=0.06715/4+\lambda-0.1719/B_0$，则 $0<v<0.11/(4B_0)$。两倍末端积分的正部至多为 $(v-0.11(1/2-|x|)/B_0)_+$。积分此三角形上界，将 (13) 代入 (12)，右侧至多为
$$
 \frac{2\lambda^2}{0.062}+\frac{B_0 v^2}{0.11}-\frac{4\lambda}{B_0}+o(1)
 < -0.00005
$$
对充分大的 $k$ 成立。由于 $b\ge4$ 且 $n^2/(\ell k^2)\asymp\sqrt n$，得到 (2)。任何使统一结论失败的序列都可以先固定 $D$ 再取上述收敛子列，故常数可对四族同时选取。

最后，[折排比较](ZigzagTest.md)第 6 节取 $\beta=5$ 时有 $|v_{ij}|=5/k^2$，严格微扰可以保留 (1)，各点在放大方形中的位移为 $O(k^{-2})$。由距离的三角不等式，得分损失至多为 $O(n^2/(\ell k^2))=O(\sqrt n)$，与 (2) 合起来证明最后一项。

这里的静态证书控制一类严格竞争者。它没有证明全局最优性，也没有作 Lean 形式化。
