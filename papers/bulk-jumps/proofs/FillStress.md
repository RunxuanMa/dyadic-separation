# 补入外部格邻与孔边短弦后有一致双边界的平衡

这一结论是 [OpeningRates (3)](OpeningRates.md) 的有限维对偶。它不需要真实接触力的任何上界。特别是允许原点集有自应力。补入的行可能未活跃，所以约束的灵敏度不能用这份平衡直接计算。使用它比较两个构型时，必须保留未活跃行的间隙变化。

## 1. 点态平衡

在 OpeningRates 定理 1 及该文第 2 节的条件下，点对集 $\mathcal L$ 取 (1) 的两类并集，不重复计，墙标记集为 $\mathcal W$。记 $e_{ij}=(X_j-X_i)/d_{ij}$，$F_i=\nabla_i S/n$。给每个站点任意向量 $b_i$，$|b_i|\le c_0$，无需总和为零。

**定理 1。** 存在与 $\rho$ 无关的 $c_0,c,C>0$，使上述每一份扰动都有下列平衡，
$$
 \boxed{\begin{aligned}
       F_i+b_i-\sum_{ij\in\mathcal L}a_{ij}e_{ij}
                              &=\sum_{w\in\mathcal W(i)}q_w\nu_w,\\
  c r_{ij}\le a_{ij}=a_{ji}&\le C r_{ij},\qquad
                     c m\le q_w\le C m .
 \end{aligned}}                                                   \tag{1}
$$
在这里对一个站点的和取所有相邻点。按 $f_i=\nabla_i S/n^2$ 计时，边的轴向力是 $a_{ij}/n$，墙力是 $q_w/n$，各墙总力为 $\Theta(1)$。不要求 $X$ 有正则运动。

**证明。** OpeningRates (2)–(3) 对任意速度 $v$ 都成立，其使用 $W\ge0$ 只在最后吸收。于是即使 $W<0$，也有
$$
             W(v)+c_1(V+A+B)\le C_1 P.                             \tag{2}
$$
确实取该文 (3) 的误差系数小于 $c/(2C_2)$ 并用 $M\ge (V+A+B)/C_2-P$。

对每条点对行记 $L_e(v)=D_{ij}$，$h_e=r_{ij}$。墙行用 $L_w(v)=-\nu_w\cdot v_i$，$h_w=m$。有
$$
                  \sum_{\mathcal L\cup\mathcal W}h_e|L_e(v)|
                                      \le C_2'(V+A+B).           \tag{3}
$$
只需解释 $100<d_{ij}\le R_0$ 的行。若 $\min(r_i,r_j)\le 100R_0+2C_0$（$C_0$ 用 AnnularPairs 的覆盖常数），用 $V$ 和固定重数即可。其余这样的行都在孔边带，离墙有固定宏观余量。用 [AnnularPairs (3)](AnnularPairs.md) 在边长 $R_0$、中点为中心的正方块，拟合区的 $r$ 均可比，刚体速度对 $D_{ij}$ 无贡献。扩大块重叠至多为只依赖 $R_0$ 的常数。故用 $A$ 即可。$R_0$ 已固定，不再需要 (3) 的常数独立于它。

选 $c_0,c$ 充分小，由 (2)–(3) 有
$$
    -\sum_i(F_i+b_i)\cdot v_i-c\sum_e h_e L_e(v)
                 \le C_3\sum_e h_e(L_e(v))_+
                     \qquad\text{对任意 }v .
$$
右侧是各行 $L_e$ 乘区间 $[0,C_3h_e]$ 后的和集的支撑函数。该和集紧凸，故左侧线性泛函在其中。将 $c h_e$ 加回并按站点读系数，就是 (1)。$\square$

这还给一项可直接核验的限制。给定每点的一小份扰动、每条补入行的一小份预设下界，余下的非负补力可同时求得。给定的是统一半径的扰动球，不随真实接触中最小正力而缩小。

## 2. 有限比较不要求同一支

取原标号上任意点集 $Y$，边长记为 $\ell'$，不用假设它是最优者。令 $u_i=Y_i-X_i$，对原标记算两箱内的实际墙隙 $g_w(Y),g_w(X)$。原右墙和上墙标记的 $q$ 总和记为 $Q$。写
$$
 \begin{split}
 R_e&=|Y_j-Y_i|-d_{ij}-e_{ij}\cdot(u_j-u_i)\ge0,\\
 R_S&=\big(S(Y)-S(X)\big)/n-\sum_i F_i\cdot u_i\ge0 .
 \end{split}
$$
对 (1) 的每个解都有
$$
 \begin{aligned}
 &\frac{S(X)-S(Y)}n-\sum_i b_i\cdot u_i
                                +R_S+\sum_e a_e R_e\\
 &\qquad =Q(\ell-\ell')+
      \sum_e a_e\big(d_e(Y)-d_e(X)\big)
                  +\sum_w q_w\big(g_w(Y)-g_w(X)\big).             \tag{4}
 \end{aligned}
$$
等式直接由 (1) 乘 $u_i$，墙项用
$\nu_w\cdot u_i={\bf1}_{w\text{ 为右或上}}(\ell'-\ell)-g_w(Y)+g_w(X)$。
选 $b_i$ 使 $-b_i\cdot u_i=c_0|u_i|$，这时允许 (1) 的解依赖 $Y$。若 $\ell'\le\ell$ 且 $S(Y)\le S(X)$，只计开大的项即可控制 $\sum_i|u_i|$、得分损失及全部余量。若要求对许多 $Y$ 都用同一份解，则可取 $b=0$，此时不加 $c_0\sum_i|u_i|$。

**反向检验。** 当 $\ell,\ell'$ 分属同一开窗，$Q(\ell-\ell')/m=O(h/m)$。另外两项不能直接省略。即使两点集的真实得分完全相同，跨支换标号仍可产生很大的开隙和余量。故不能把 (4) 在许多次换支处只保留正项再当成真实连续损失的等式。
