# 先选网格，再选整段整数点数

本篇固定基线为仓库提交 `bbeec0a`。先导出原有几何估计的统一推论，再研究跨点数的损失。每一处 $F_n$ 都是单位正方形、无序点对、闭约束的**全局**最优值。记 $F_n^+(t)=F_n(t+)$，在 $t<T_n$ 还记

$$
 h_n(t)=F_n(t)-F_n^+(t),\qquad
 C_n([u,v))=\int_u^v -F_n'(t)\,dt,\qquad
 H_n([u,v))=\sum_{u\le t<v}h_n(t).
$$

积分只用正则开段，段端用反常积分。由[论文 II，命题 1.1 及第 2 节](../../polytopes/SeparationPolytopes.tex)，内区间上

$$
 F_n(u)-F_n(v)=C_n([u,v))+H_n([u,v)).                 \tag{1}
$$

这是计量损失的约定。$H_n$ 是幅度和，$J(n)$ 是点数为 $n$ 时跳点的个数。

## 1. 共用一个区间的全部整数

置 $s=\sqrt3,\ \alpha=s/2$。取正整数解 $m^2-3q^2=1$，$k=2q$。令

$$
 g=m-\alpha k=\frac1{m+s q},\qquad
 I_m=[u_m,v_m),\qquad
 u_m=\frac1{m-Lg^2},\quad v_m=\frac1{m-Rg^2},
 \qquad L=\frac{64401}{100000},\quad R=\frac{2077}{3200}.
$$

给定 $0<\epsilon<1$，在 [RowClocks，定理 1](../../paths/RowClocks.md) 的 $\delta_\epsilon$ 和带权定理适用范围内取**任意固定** $0<b_0<b_1$，使 $b_1$ 严格小于相应上限。记

$$
 B_m=\{n\in\mathbb Z:(1-b_1)m^2/\alpha\le n\le(1-b_0)m^2/\alpha\}.
$$

**命题 1（统一推论）**　当 $m$ 充分大时，$\overline I_m$ 对 $B_m$ 中每个 $n$ 都在可行间距内部。对所有这些 $n$ 同时有

$$
 \begin{aligned}
 |B_m|&=(b_1-b_0)m^2/\alpha+O(1),\\
 m^4 |I_m|&\longrightarrow (R-L)/4=2021/1600000,\\
 F_n^+(u_m)-F_n(v_m)&\ge (1-o(1))\,n m^{1-\epsilon}.            \tag{2}
 \end{aligned}
$$

每个 $t\in\overline I_m$ 上的每个闭约束和右迹最优者都避开以中心为圆心、半径 $c\sqrt{b_0}$ 的开圆盘。还有 $t/T_n\le 1-c'$，其中 $c'>0$ 只依赖所取区间。整个下降下界不使用左端可能发生的跳跃。$I_m$ 的**内部**至少有一次真跳跃或连续下折。

**证明**　$mg\to1/2$，且
$$
 v_m-u_m=\frac{(R-L)g^2}{(m-Rg^2)(m-Lg^2)}.
$$
计数对实端点取整。面积参数 $a=\alpha n t^2$ 与 $\alpha n/m^2$ 一致相差 $O(m^{-3})$。三角格平移平均给 $T_n\ge1/\sqrt{\alpha n}$，故 $t/T_n\le\sqrt a\le\sqrt{1-b_0/2}$。空洞断言用 [PopulationThreshold (2)](../../square/PopulationThreshold.md)。

以 $\ell=1/t$ 为单位间距下的边长。沿用 [OuterResonance](../../paths/OuterResonance.md) 的记号

$$
 \mathcal B_n(\ell)=\tfrac12 n^2\mathcal E(\rho_a)
      + n(1+1/s)\ell B_a,\qquad
 d(X,\ell)=1+\left(\frac{\mathcal B_n(\ell)-S(X)}{n}\right)_+ .
$$

在上述紧区间上，$\mathcal E(\rho_a)$ 和 $B_a$ 对 $a$ 局部 Lipschitz，见 [ResonantTurns 第 1 节](../../paths/ResonantTurns.md)。所以当 $\ell=m+O(g^2)$ 时
$$
          |\mathcal B_n(\ell)-\mathcal B_n(m)|=O(n m g^2)=O(n/m). \tag{3}
$$
[RowClocks 第 5 节](../../paths/RowClocks.md) 的七排构造给出 $2\sigma/g^2\to 1+((6-\sqrt{11})/5)^2>2L$，原始边长 $m-\sigma$。在单位方形内其间距严格超过 $u_m$。选出 $n$ 点后得分至少是 $\mathcal B_n(m)-O(n(1+mg))=\mathcal B_n(m)-O(n)$，这里使用 (3)。另一端 $2(m-1/v_m)/g^2=2077/1600$，故同一定理的严格不等式排除 $d\le m^{1-\epsilon}$ 的一切构型。两端相减得 (2)。对 $u_m$ 的右迹是直接构造的下界。

最后令 $w=v_m-u_m$。左侧区间 $[u_m-w,u_m]$ 的总损失是 $O(n)$，由全局带权上界、(3) 和同一构造即得。只凭这一步可在 $(u_m-w,v_m)$ 中推出联合事件。为了把事件限制到 $(u_m,v_m)$，在 $L$ 和 $\tfrac12[1+((6-\sqrt{11})/5)^2]$ 之间取固定 $L'$。置 $u'_m=1/(m-L'g^2)$。同一比较给 $F_n^+(u_m)-F_n(u'_m)=O(n)$，而 $F_n(u'_m)-F_n(v_m)\ge (1-o(1))n m^{1-\epsilon}$。两段长度之比趋于固定正常数。若开区间内无联合事件，按论文 II，$F_n$ 在其中凸，且可用 $F_n^+(u_m),F_n(v_m)$ 连续补上两端。两个割线斜率的次序与刚才的估计矛盾。证毕。

## 2. 同一网格上可指定幂次的双边版本

另取 [HoleRounds (1)–(2)](../../paths/HoleRounds.md) 中某个 $J_*=j$ 开区间的非退化紧子区间 $[b_0,b_1]$，$\rho=2^{-j}$，$j\ge3$。此处不要求与命题 1 使用同一 $\epsilon$。若两者都要用，先选命题 1 的带，再在其中靠近零处选 $j$ 的带。设

$$
 t_0=1/m,\quad t_1=1/(m-Dg^2),\qquad D\ge C_0
$$

为充分大的固定常数，$C_0$ 是该文定理 1 的常数。对 $n\in B_m$ 一致有

$$
 F_n^+(t_0)-F_n(t_1)\asymp n m^{1-2\rho},\qquad
 F_n(t_0)-F_n^+(t_1)\asymp n m^{1-2\rho}.                       \tag{4}
$$

事实上 $Dg^2\asymp m^{-2}$，直接应用该定理控制右端，再用命题 1 的七排构造和带权上界知 $F_n(t_0)-F_n^+(t_0)=O(n)$。空洞和到可行端点的相对间隔仍如命题 1。$j$ 可以任意大，但一经选定，$[b_0,b_1]$ 在整个取极限过程中保持固定。这个改变 $n$ 的幂次结论不决定任何一个固定 $n$ 的 Puiseux 首项。

## 3. 跨点数汇总与压力门槛

用 $I=[u,v)$ 表示 (2) 或 (4) 的区间，分别取 $\gamma=\epsilon$ 或 $2\rho$。删掉左端，只在 $I^\circ$ 内计真跳幅，仍有
$$
 \sum_{n\in B_m}\left(C_n(I)+H_n(I^\circ)\right)\gg m^{5-\gamma}.   \tag{5}
$$
在 (4) 的情形该式还有同阶上界。令 $p_n=-t F'_n(t)/n^2$，则对任一可测子集 $E\subset I$，
$$
 \int_{E\cap\{p_n\le P\}}-F'_n(t)\,dt
      \le P n^2\log(v/u)=O(Pm).
$$
因此每个没有内部真跳跃的 $n\in B_m$ 都必须在 $p_n\ge c m^{2-\gamma}$ 的正则开段上连续损失 $\gg m^{3-\gamma}$。可将这些门槛取为严格不等式，先以足够小的两倍常数估计低压部分。由 [ContactRotation (3)](../../square/ContactRotation.md)，这些开段上的**每条**解析最优分支都需要有接触边满足
$$
                |d\theta_e/d\log t|\gg m^{1-\gamma/2}.
$$
这里只给必要条件，未从角速度推断连续损失上界。

在 (4) 的带上，如果某个 $m$ 的连续损失总和比 (5) 的总量少至少 $\eta m^{5-2\rho}$，则 $B_m$ 中至少 $c\eta m^2$ 个不同整数有真跳跃。因为每个点数能贡献的跳幅和至多 $C m^{3-2\rho}$。若固定 $\eta>0$ 且这一条件在每个充分大的正 Pell 解上成立，则 $\liminf A(X)/X>0$。事实上正解可写为 $m+s q=(2+s)^a$，相邻 $m$ 的比有界。取最后一整带落在 $[2,X]$ 的解，它的 $m^2\gg X$。若只在无穷多个解上成立，则只推出正的上密度。

该条件未被 (5) 本身验证。下面的跨点数方法不把总损失当作跳幅使用。
