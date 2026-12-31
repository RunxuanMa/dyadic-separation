# 固定点数的多窗计数与共同得分层

以下只数正方形闭约束全局值在可行区间**内部**的真跳。约定 $n\ge5$。最小间距 $\delta$ 和得分 $S$ 均按单位方形，$S$ 为无序点对距离和。用 [论文 II](../../polytopes/SeparationPolytopes.tex) 的紧性、严格递减及有限 Nash 分割，特别是 $F=F_n$ 左连续、正则段上 $F'<0$。右极限写作 $F(t+)$。

## 1. 先固定 $n$

在 [WindowSum 定理 1](WindowSum.md) 的充分小正孔带内取非退化紧区间 $I$，可令全部第一层极限能量严格落在 $(1.29130,1.29600)$。记 $\alpha=\sqrt3/2$。

**引理 1**　任给固定正整数 $r$，对所有充分大的 $n$，可取 $r$ 个不同的整数 $m$，各配一个正整数 $k$，有
$$
 b=1-\alpha n/m^2\in I,\qquad g=m-\alpha k>0,\qquad
               c_I r\le mg\le C_I r .
$$
对每个网格取 $\ell=m-Eg^2/2,\ t(E)=1/\ell$。有开能量窗 $(u,v)$ 严格包含于上述数值区间，$h=v-u=o_r(1)$。物理间距闭窗 $[a,b']= [t(u),t(v)]$ 两两不交，均在可行区间内部。取
$$
           D(E)=[F(a+)-F(t(E))]/n .
$$
则 $D(u+)=0,\ D(v)>1$，并且在 $u<E<v,\ D(E)\le1$ 时 [WallThreshold](WallThreshold.md) 的亏损 $d$ 一致有界，界允许依赖 $I,r$。这里和以下各网格的 $a,b',D$ 各自计算。

**证明。** 在 $I$ 内缩一个固定小量，候选 $m$ 构成长度 $\asymp_I\sqrt n$ 的整数区间。按 [论文 VII 的选网证明](https://github.com/RunxuanMa/dyadic-separation/blob/4615e3d/papers/turns/proofs/ContinuousTurns.md) 分为 $r$ 个长 $N\asymp_I\sqrt n/r$ 的连续块。数 $1/\alpha$ 的部分商有界，取不超过 $N$ 的最大渐近分母 $q$，有 $q\gg N$。每块前 $q$ 点的小数部分是一个平移的 $1/q$ 网各点再移动至多 $1/q$，故最大空档至多 $C/N$。可令 $\{m/\alpha\}\in[2C/N,4C/N]$，取 $k=\lfloor m/\alpha\rfloor$ 即可。

对固定 $r$ 用 WindowSum (4)，其 $0<\beta<1/2$ 固定。两端一致趋近各自的 $\Theta(R_0(b))$，左端右迹亏损有界，右端闭值与之差除以 $n$ 至少 $(1-o(1))m^{1/2-\beta}$。按 [UniformWindows (3)](UniformWindows.md) 参照值在此能量紧区间内的变化除以 $n$ 为 $O(mg^2)=o(1)$，故首单位有界亏损。$\ell=m-O_r(m^{-2})$ 保证不同网格闭窗不交。因 $b$ 有固定正下界，在略大的间距仍可用三角网容纳 $n$ 点（单位分离方形边长取 $(1-c)m$，可放 $(1-c)^2m^2/\alpha+O(m)$ 点，$c>0$ 充分小）。证毕。

用 $Z=D'$ 于正则且 $0<D<1$ 处，其余令 $Z=0$。写 $p=-tF'(t)/n^2$。在该正则部分，
$$
    Z=\frac{ng^2}{2\ell}p\asymp_{I,r}p/m,\qquad
    Z\le C_{\epsilon,I,r} m^\epsilon (m^{5/32}+B_y).               \tag{1}
$$
第一式用 $t'=g^2/(2\ell^2)$，第二式用 WallThreshold (2)，对任一实际得分平衡成立，按密墙水平定向。该文**推论 2**的网格上限及点数平均在这里并不成立为可用假设。实际上
$$
         4m^2-3k^2=8mg-4g^2\in\mathbb Z_{>0}.
$$
若固定 $mg\le.51$，此正整数只能为 $1,2,3,4$，且模三排除 $2$，模四排除 $3$。每个固定带、固定 $n$ 的可选数目有常数上界，见 WindowSum (5) 前的间隔证明。

## 2. 首单位的精确截断

对任意满足引理 1 的开窗，令 $d_1=\min(1,D)$ 于 $(u,v]$，$d_1(u+)=0$。记
$$
       H=\sum_{u<E<v}\big(d_1(E+)-d_1(E)\big),\qquad
       C=\int_u^v Z\,dE .
$$
按有限分割逐段积分，得到
$$
                           H+C=1 .                                 \tag{2}
$$
没有把 $D(u)$ 用作起点，也没在 $v$ 使用右迹。恰好落在截断线的原子按实际交长计。设 $A$ 为 $(0,1)$ 中由正则点取得的相对损失值集合，每个 $y\in A$ 的原像 $E(y)$ 唯一，写 $P(y)=Z(E(y))$。则
$$
       C=|A|,\qquad \int_A P(y)^{-1}\,dy\le h,\qquad
       \int_A\psi(P(y))\,dy=\int_{\{Z>0\}}\psi(Z)Z\,dE .             \tag{3}
$$
$\psi$ 可为任意非负 Borel 函数。各段上换元，分段端点的像只有有限个。特别地 $A$ 与可取全局值对应的相对损失集仅差有限点。对每个固定 $n$，$\psi(s)=\log(1+s)$ 时积分有限，因为 Nash 段端点只有可积的 Puiseux 型导数奇性。

**定理 2**　取上述 $r$ 个网格，下标为 $j$。令 $0<\theta_j<1$，
$$
 a_j^*=\frac{\int Z_j\log(1+Z_j)\,dE}{\log(1+1/h_j)},\qquad
 B_j=\{y\in A_j:P_j(y)\ge\theta_j/h_j\},\qquad
 M_j=|B_j|=\int_{\{Z_j\ge\theta_j/h_j\}} Z_j\,dE .
$$
则
$$
 \boxed{\displaystyle
       J(n)\ge r-\sum_{j=1}^r
                 \min\{1,a_j^*,M_j/(1-\theta_j)\}.}                \tag{4}
$$
实际还有 $|A_j\setminus B_j|\le\theta_j$。若有至多 $B$ 个开窗含真跳，则
$$
 \int_0^1\#\{j:y\in B_j\}\,dy=\sum_j M_j,\qquad
 \left|\{y:\#\{j:y\in B_j\}< r-B\}\right|\le\sum_j\theta_j.        \tag{5}
$$
更强地，除至多 $\sum\theta_j$ 测度外，**同一批**所有无跳开窗在该 $y$ 同时有高压。

**证明。** 由 (2) 无跳给 $C_j=1$。一般地，对全窗上的 $Z_j$ 用凸函数 $s\log(1+s)$ 得分子至少 $C_j\log(1+C_j/h_j)$。另一方面低压部分的得分长度至多 $(\theta_j/h_j)h_j$。故无跳时最小值为一，有跳时最小值非负。每个含跳窗至少贡献一个不同跳点，得 (4)。对无跳窗的 $B_j$ 取补集并用并集界即得 (5)，不需假设诸窗的最优者有关联。$\square$

**可变门槛。** 若用任意 $T_j>0$ 替代 $\theta_j/h_j$，则所有无跳窗同时达到 $P_j(y)\ge T_j$ 的例外测度至多 $\sum_j h_j T_j$。例如固定 $r$ 可取 $T_j=h_j^{-1/2}$。此时每窗还可要求 $p/m\to\infty$，但 (1) 本身未必强迫 $B_y\to\infty$。若另有 $h_j=O(m_j^{-\gamma})$，$\gamma>5/32$，则 $0<\nu<\gamma$ 时，在无跳窗的首单位中，存在一份 $B_y\le m_j^\nu$ 的实际得分平衡的正则损失长度至多
$$
          C_\epsilon m_j^{\epsilon+\max(5/32,\nu)-\gamma}.
$$
这是条件推论。$1/6-5/32=1/96$，单凭 $h_j=o(1)$ 不能代入幂次窗宽。

**跨窗的积分门槛。** 在任意可测 $Y\subset(0,1)$ 上，令 $h_j(Y)=\int_{Y\cap A_j}P_j^{-1}$。对任意固定正数 $w_j$，逐层的几何检验若能给出
$$
       \sum_{j\in L}w_j/P_j(y)\ge c_L(y)
$$
于每个可同时实现的网格集 $L$ 及几乎处处 $y\in Y\cap\bigcap_{j\in L}A_j$，那么任何全无跳的网格集 $L$ 必有
$$
                  \int_Y c_L(y)\,dy\le\sum_{j\in L}w_j h_j(Y)
                                          \le\sum_{j\in L}w_j h_j. \tag{6}
$$
这里可把 $c_L$ 取为所有允许实现上的下确界。若只排除了几乎处处的共同实现，左侧可记为无穷。这一形式对任何固定小段得分均可用。由于各 $P_j$ 来自不同构型，不能仅凭压力非负或平衡就指定 $c_L$。

## 3. 一个有界跳数反例须同时满足的算术条件

仅用 $r$ 个网格会隐藏格参数的自由度。下面把同一列点数上所有固定规模的网格同时写出。不要求对增长的 $mg$ 一致使用 WindowSum。

设 $U=7+4\sqrt3$，横杠表示把 $\sqrt3$ 换成 $-\sqrt3$，令
$$
  d_n=\lfloor\log_U\sqrt{\alpha n}\rfloor,\qquad
  \rho_n=U^{-d_n}\sqrt{\alpha n}\in[1,U),\quad
  \Lambda=2\mathbb Z+\sqrt3\mathbb Z .
$$
对 $1\le\rho\le U$ 记
$$
 \mathcal L_\rho=\{z\in\Lambda:z,\bar z>0,\
               b(z)=1-(4\rho/z)^2\in\operatorname{int}I\}.
$$

**定理 3**　假定有无穷多 $n$ 满足 $J(n)\le B$，$B$ 为固定非负整数。可取其中一列 $n_i\to\infty$，$\rho_{n_i}\to\rho$，及一个与 $y$ 无关的例外集 $\mathcal E\subset\mathcal L_\rho$，$|\mathcal E|\le B$。对每个固定 $z\in\mathcal L_\rho\setminus\mathcal E$，取
$$
    2m_i+\sqrt3 k_i=U^{d_{n_i}}z,\qquad
         G(z)=z\bar z/8 .
$$
则 $b_{m_i n_i}\to b(z)$，$m_i g_i\to G(z)>0$，相应 WindowSum (4) 的开窗最终无跳。可使**同一个**满测度集的每个 $y\in(0,1)$ 及每个上述 $z$ 都满足
$$
                 y\in A_{i,z},\qquad
                 P_{i,z}(y)\longrightarrow\infty,\qquad
                 p_{i,z}(y)/m_i\longrightarrow\infty .            \tag{7}
$$
集合归属指充分大的 $i$，可依赖 $y,z$。两个发散量可同时超过任意预先指定的随 $i$ 增长的有限门槛，取列时允许使用该门槛。每个固定 $z$ 还满足
$$
   \int_{A_{i,z}}\frac{m_i}{p_{i,z}(y)}\,dy
                 \le (1+o(1))\frac{(1-b(z))G(z)^2}{2\alpha}\,h_{i,z}.
                                                                    \tag{8}
$$
任取 $I$ 内开子带 $I'$、任取两整数的剩余类 $(a,b)\bmod Q$。可在选列时令 $d_{n_i}$ 对每一给定模周期最终固定。于是格中使 $(m_i,k_i)\equiv(a,b)\pmod Q$ 最终成立、$b(z)\in I'$ 且 $G(z)\le L$ 的参数，去掉 $\mathcal E$ 后，个数为
$$
             \frac{2L}{\sqrt3 Q^2}\int_{J'}\frac{dx}{x}+o(L),
 \qquad J'=\{x>0:1-(4\rho/x)^2\in I'\},\qquad L\to\infty .        \tag{9}
$$
特别地任意给定的孔带及剩余类都可以同时检验无穷多个不同错配。$y$ 只按 (2) 的相对损失对齐。

**证明。** 乘 $U$ 在 $(m,k)$ 上为整数矩阵
$\left(\begin{smallmatrix}7&6\\8&7\end{smallmatrix}\right)$，行列式一。先取 $\rho$ 的收敛子列，再对每个模数取该矩阵幂最终恒定的对角子列。逐个固定 $z$ 时
$$
  m_i=(U^{d_{n_i}}z+U^{-d_{n_i}}\bar z)/4,\qquad
  g_i=U^{-d_{n_i}}\bar z/2 .
$$
故二者符号、点数带和错配极限均如所称，$k_i$ 最终为正。反过来，若 $mg$ 有固定上界、$b_{mn}\in I$，则 $U^{-d_n}(2m+\sqrt3k)$ 及其共轭均有统一上界，故只需有限多个格元素，极限在带端点的另计。任意有限个不同 $z$ 的窗口最终闭包不交。枚举可数的 $\mathcal L_\rho$，对每窗的含跳指示量再取对角子列。若最终含跳的有 $B+1$ 个，有限选出它们即矛盾。

对前 $i$ 个非例外参数，把点数选到足够大，令这批开窗无跳且满足 (1) 第一式。以 $\min_E ng^2m/(2\ell)$ 的正下界与相应上界比较 $P$ 和 $p/m$。为使二者均超过给定门槛 $T_i\to\infty$，只需各自 $P$ 超过 $C_zT_i$，$C_z$ 为固定常数。可令 $\sum h_{i,z} C_z T_i<2^{-i}$，因为每一步只有有限个固定参数。(5) 的并集估计及可和性给 (7)，不要求独立性。由 (1)、(3) 和 $ng^2m/(2\ell)\to(1-b(z))G(z)^2/(2\alpha)$ 得 (8)。

最后给出计数细节。固定剩余类在逆矩阵下为 $(m_0,k_0)$ 的一个剩余类。写 $x=2m_0+\sqrt3 k_0$，则 $\bar z=x-2\sqrt3 k_0$。令 $y=\bar z/L$。在任意有界矩形 $x\in J,\ y\in[c,d]$，先用 $-2\sqrt3 k_0/L$ 代替 $y$ 只改 $O(1)$ 个候选参数。$k_0$ 在给定剩余类中约有 $L(d-c)/(2\sqrt3 Q)$ 个选择。对每个选择，允许的 $x$ 为步长 $2Q$ 的平移网，平移相位按 $\sqrt3/2$ 等分布，故平均个数趋于 $|J|/(2Q)$。于是矩形计数为 $L|J|(d-c)/(4\sqrt3 Q^2)+o(L)$。用有限矩形内外逼近 $x\in J',\ 0<y\le8/x$ 即得 (9)。有限个例外不影响主项。$\square$

(9) 的极限顺序是先确立每个固定参数的子列性质，再计参数。它不能把跨点数的密度一结果转给特定 $n_i$，也没有给出跨窗压力上界。
