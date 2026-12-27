# 墙带迫使的逐点压力下界

本篇证明一个在任意小正压缩量下仍然成立的下界。与固定点数的 Puiseux 首项相比，这里允许压缩量和点数一起变化。对偶的构造上界见 [UniformOpening](UniformOpening.md)。

## 1. 结论

采用 [ContinuousTurns 定理 B](ContinuousTurns.md) 的假设，
$$
 s=\sqrt3,\quad\alpha=s/2,\quad g=m-\alpha k,\quad
 0<c_0\le mg\le C_0,\qquad a_0\le\alpha n/m^2\le a_1<1 .
$$
$a_0$ 充分接近一。用物理边长 $\ell=m-\sigma$，间距 $t=1/\ell$。在每个闭约束全局最优者上选定晶向，按 [VerticalWork](VerticalWork.md) 记平衡，
$$
         f_p+\sum_q l_{pq}(X_p-X_q)=\sum_\nu b_{p,\nu}\nu,\quad
             f_p=\nabla_p S(X/\ell)/n^2 .
$$
梯度对单位点坐标求，物理接触长为一。只在接触及活跃墙上放非负荷载。由[论文 II](../../polytopes/SeparationPolytopes.tex) 的极锥检验有这种平衡。

在每条长排中，从左到右依次取左墙水平反力、格横边的水平分力及右墙水平反力，未贴墙或未接触处放零。把它们的最小值记作 $r_j$。只在底部的完整三角网带中使用这个定义。

**定理 1**　存在 $h_*,c,\lambda>0$，当 $m$ 充分大且 $0<\sigma\le\lambda g^2$ 时，上述**每一个**平衡都满足
$$
      B_x\ \ge\ \sum_{\text{长排 }0\le j\le h_*m}r_j
                         \ \ge\ c/\sqrt\sigma .                     \tag{1}
$$
顶墙也有同一结论。在正则点 $p_n(t)=-tF'_n(t)/n^2\ge c'/\sqrt\sigma$，从而
$$
      F_n(1/m)-F_n(1/(m-\sigma))\ge c''n m\sqrt\sigma .              \tag{2}
$$
参数可取使本篇整个区间没有真跳。

## 2. 带压缩量的功不等式

由子列反证法只需处理 $m\to\infty,\ 0<\sigma/g^2\to0$。由 [BulkComparison](BulkComparison.md)、[SlitWork](SlitWork.md) 得到底部固定墙带的完整匹配、$\sup |Z|=o(1/m)$ 及 $B_y\le C$。取 $h_*$ 为 [PinnedStrip (2)](PinnedStrip.md) 的力条件一致成立且在上方还有固定缓冲的一段正比例排高。这些条件的证明同该文第 6 节，因 $\ell/m\to1$。统一性来自内闭参数带上的子列紧性。以下只处理底墙。

取从底排一直到长排序号 $H$ 的一段。$M_H$ 为其最大物理位移，$E_H$ 为内部全部格边位移差的平方和，$L_H=\sum|Z_p|$ 为位移模之和。$j$ 是格排号，$H$ 则只数长排。记
$$
                     R=\sum_{j\le h_*m,\ j\text{ 为长排}}r_j .
$$
只要段在上述墙带内且 $H$ 足够大，就有
$$
 \begin{split}
 E_H&\le C mM_H^2,\qquad E_H\le C M_H L_H,\qquad
               E_H\ge 2(H+1)\sigma,\\
 L_H&\le C m^2(E_H+\sigma R),\\
 (H-h)^2 M_h&\le C L_H+C(H-h)^2 E_H\qquad(1\le h<H\le m/2).
 \end{split}                                                       \tag{3}
$$

说明与 PinnedStrip 不同的地方。每条长排端点有 $u_{\rm left}\ge0,\ u_{\rm right}\le-\sigma$，故其 (3)–(7) 完全保留。在 $\Delta u\ge-|\Delta Z|^2/2$ 中沿一排相加，给本篇 $E_H$ 的下界。平方和的两个上界仅用分离和外部补零，后继计数也没有改变。

斜边荷载在每个排口的和一致有界。沿任一排的相邻水平传力项之差的绝对值和有界，因此扣除最小项后，各剩余项均有界。短排不可能接触两侧竖墙。在长排中 $r_j>0$ 时，整排两端贴墙，$m$ 个单位步的水平分量 $a_e$ 满足
$$
               \sum_e(1-a_e)=\sigma,\qquad
          \tfrac12|\Delta Z_e|^2=1-a_e,\qquad a_e\ge1-\sigma .
$$
这里仅为核算功而分解荷载，弯曲的一串水平分力不可直接作为非负自应力扣除。内部接触功中由 $r_j$ 带来的部分为
$$
                    r_j\sum_e(1-a_e)/a_e\le2\sigma r_j .
$$
右墙每一笔反力在负体力功中还要加上 $\sigma$ 乘该反力。每排扣去最小量后只需另付 $O(\sigma)$，在所有排上合计受 $C E_H$ 控制。左、底墙法向功为零，上口与 PinnedStrip 第 4 节一样，负向误差为 $O(E_H)$。故
$$
         -\sum_{\rm segment} f_p\cdot Z_p
                      \le C E_H+C\sigma R .
$$
结合该文 (7) 即得本篇 (3)。

## 3. 无最小尺度限制的递推

若 (1) 不成立，可令 $R\sqrt\sigma\to0$。置
$$
          w=m\sqrt\sigma\to0,\qquad e=m\sigma R=o(w),
                      \qquad z_H=m M_H .
$$
由 (3)，当 $H$ 至少为 $m$ 的固定正比例时，$z_H\ge c w$，而
$$
                  z_h\le C(m/(H-h))^2(z_H^2+e).                    \tag{4}
$$
注意小量 $e$ 出现在每一次迭代中。仅把无强迫时的极限结论应用到这里会失去 $w$ 的量级。

取固定小 $\beta>0$，令 $H_j=\lfloor\beta m(1+2^{-j})\rfloor$ 在墙带内。令
$$
              W=\max(w,m^{-4}),\qquad
            J=\lceil\log_2(4\log_2(1/W))\rceil .
$$
可假设 $W<1/4$。到第 $J$ 步各排间距均 $\gg m 2^{-j}$，故写 $y_j=z_{H_j}$ 有
$$
             y_{j+1}\le C_1 4^j(y_j^2+e).
$$
令 $a_j=2 C_1 4^{j+1}y_j$，增大 $C_1$ 使它至少为一。于是
$$
             a_{j+1}\le\max(a_j^2,C_2 16^j e).
$$
由初始条件 $a_0=o(1)$（此处 $a_j$ 为递推量）。又 $C_2 16^J e=o(\sqrt W)$，因 $16^J\le C\log^4(1/W)$。故
$$
              a_J\le\max(2^{-2^J}, C_2 16^J e)=o(\sqrt W).
$$
最后留出一个固定宽度的内段 $h=\lfloor\beta m/2\rfloor$。若 $w\ge m^{-4}$，再用 (4) 就得 $z_h=o(w)$，矛盾。

若 $w<m^{-4}$，则 $m^2 M_{H_J}=m y_J=o(1)$。用 $E_{H_J}\le C M_{H_J}L_{H_J}$ 将 (3) 的第二行吸收，得到 $L_{H_J}\le C m^2\sigma R$，同时 $E_{H_J}\le C\sigma R$。直接用 (3) 的最后一行得 $z_h\le Ce=o(w)$，仍然矛盾。这一步允许 $w$ 远小于任意负幂。证毕。

由坐标测试 $p_n=B_x+B_y-F_n/n^2$，见 [IntegerPaths 第 2 节](IntegerPaths.md)。在正则段取给导数的平衡得到压力下界。取 $\lambda$ 不大于 ContinuousTurns 的无跳常数，按 $dt/t=d\sigma/(m-\sigma)$ 积分，利用 $n\asymp m^2$ 得 (2)。
