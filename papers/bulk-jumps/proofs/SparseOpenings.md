# 正开隙控制和间隙预算可以同时成立

这里不要求外部格匹配，不局限在起始得分的一个小邻域。结论同时保留两个性质。只须支付距离增加和墙隙增加，而且所选行的**当前**间隙总量受亏损控制。单独的第一项若用大范围短弦会付出过多的当前间隙，单独的第二项如 [WeightedKorn (10)](WeightedKorn.md) 仍须计算双向的长度变化。

## 1. 同一组行

用 [AdaptiveBand §1](AdaptiveBand.md) 的物理箱、真实全局最优者、固定正孔紧带，$d=o(m^2)$，以及 (1) 的 $N=V+A$。写 $W(v)=-\sum F_i\cdot v_i$。行记号为
$$
 \begin{array}{c|ccc}
          &w_e&s_e&L_e(v)\\ \hline
      ij&r_i+r_j&|X_j-X_i|-1&D_{ij}\\
      (i,\Gamma)&m&\operatorname{dist}(X_i,\Gamma)&-\nu_\Gamma\cdot v_i .
 \end{array}
$$
法向取向外。$L_e$ 先在**固定箱**读。非负的 $s_e$ 量间隙，点对基准长度全部为一。

**定理 1。** 有 $c>0,C<\infty,R<\infty$。在所有充分大网格上存在行集 $\mathcal L$，只含 $d_{ij}\le R$ 的点对及 $g_w\le R$ 的墙标记。可让它包括全部 $d_{ij}\le1.01$ 的点对及全部 $g_w\le .05$ 的墙标记。有
$$
 \boxed{\begin{aligned}
        &\sum_{e\in\mathcal L} w_e s_e\le C m d,\\
        & W(v)+cN(v)\le C\sum_{e\in\mathcal L} w_e (L_e(v))_+
                                  \qquad\text{对一切速度 }v .
 \end{aligned}}                                                   \tag{1}
$$
同一组行还有下列性质。任给每个站点模至多 $c$ 的力扰动 $b_i$，有解
$$
 \begin{gathered}
    -\sum_i(F_i+b_i)\cdot v_i=\sum_{e\in\mathcal L} a_e L_e(v)
                           \qquad\text{对一切 }v,\\
                      c w_e\le a_e\le C w_e .                    \tag{2}
 \end{gathered}
$$
这里常数 $c$ 可统一缩小、$C$ 可统一增大。系数可依赖扰动。

**证明。** 先不加最后指定的近接触行。按 [CellWork](CellWork.md) 的 (1)–(2) 记 $P_{\rm out}$ 为 $a_{ij}>0,q_w>0$ 的行上 $w_e(L_e)_+$ 之和，$B_q=\sum q_w|\nu_w\cdot v_i|$。用 $l=2l_+-|l|$ 得
$$
       -\sum_i\chi_i F_i\cdot v_i
          \le C P_{\rm out}-c(A_{\rm out}+B_q)+\varepsilon N .
$$
取 $\beta_i=1-\chi_i$ 用 AdaptiveBand (6)，在 $u_i\le3 f_i$ 时 $\beta_i\ge1/2$。设
$$
          M=A_{\rm out}+B_q+\sum_{u_i\le3 f_i}|v_i|,
           \qquad P=P_{\rm in}+P_{\rm out}.
$$
由以上两式及 AdaptiveBand (6)–(7) 有
$$
 \begin{split}
 W(v)&\le C P-c_1 M+(\varepsilon+C/L+C/T)N,\\
 N&\le C_1(M+P).
 \end{split}                                                       \tag{3}
$$
这些 $C,c_1,C_1$ 由孔带、尺度比较及绝对几何常数决定。先定 $\varepsilon,1/L,1/T$ 使总误差系数小于 $c_1/(2C_1)$，再按 CellWork 与 AdaptiveBand 的各项要求选标记精度、墙端渐变步数、$\zeta,\lambda, B$，最后 $m$ 充分大。代入 $M\ge N/C_1-P$ 即得 (1) 第二式。取两文所用行的并集，$R=\max(200L,1100)$，首式由两文的支撑费用相加。重复行只计一次，影响第二式中的常数。

加入近接触行。$d_{ij}\le1.01$ 的点对在原图有靠中点的公共面段，见 CellWork §2 (c)。$g_w\le .05$ 的站点在垂足附近有一段正长墙面，因单位分离。远离固定扩大的标记邻域时，点对费用如该文 (3) 按内三角片计，墙隙按浅点深度计。对后者，取墙误差容限小于 $.1$，交错深点不在此范围，坏墙段总长度和单位区间数 $O(d)$，允许常数依赖已固定的参数。标记邻域按 (3) 的例外权和计。这证明增广后 (1) 仍然成立。

最后
$$
                     \sum_{e\in\mathcal L} w_e|L_e(v)|\le C_R N .
$$
墙行用 AdaptiveBand (7) 第二式，固定带宽 $1100$ 已足够。点对若 $\min(r_i,r_j)\le 10^4 R$，用 $V$ 和固定重数。其余用 AdaptiveBand (5) 的固定尺度拟合，取半径 $2R$，扩大球仍离孔有余量。刚体项消去，$r$ 可比，按固定重数用 $A$。将 $c\sum w_e L_e$ 从 (1) 的 $W$ 中减去并加上小扰动，余下仍受各行区间 $[0,Cw_e] L_e$ 的和集的支撑函数控制。有限维分离给 (2)，详见 [FillStress §1](FillStress.md)。$\square$

## 2. 关于大系数与很小间隙

(2) 的墙系数总和至多 $C m^2$，并且 $\sum a_e s_e\le C m d$。按 $F_i/n$ 的归一化，四墙合力的模之和至多常数，间隙代价至多 $Cd/m$。该组系数一般用非接触行，不能作为真实活跃约束的拉格朗日乘子。以 $b_i=0$ 时为例，读出任何只在真实接触和贴墙行支撑的平衡，再与 (2) 相减，所得齐次平衡在所有非接触行都带确定的负号，且绝对值与 $w_e$ 可比。真实平衡的大小没有被 (2) 控制。

在 (1) 中给定 $H_0\ge0$，可用如下不含辅助行集的形式。$\mathcal R$ 为整个半径 $R$ 内的点对及墙行，有
$$
 \frac1m\left(W(v)+cN\right)
   \le C\left(H_0 d+
        \frac1m\sum_{\mathcal R} w_e(L_e(v)-H_0s_e)_+\right).       \tag{4}
$$
这来自 $(L_e)_+\le H_0s_e+(L_e-H_0s_e)_+$，只对第一项用 (1) 首式。不能直接对 $\mathcal R$ 中所有间隙求和宣称有同样小的支撑费用。

## 3. 物理箱改变时

取 $g=m-\alpha k,\ \ell=m-Eg^2/2$，$0<c_0\le mg\le C_0$，$E$ 在固定有界区间。任取一条真实正则最优支，撇号表示对 $E$ 求导，$v_i=X'_i$，$Z=-[F_n(1/\ell)]'/n$。若 $e$ 是上墙或右墙行，记 $b_e^*=1$，其余取零。于是
$$
 L_e(v)=s_e'+b_e^*g^2/2,\qquad
 W(v)/m=(\ell/m)Z+\frac{ng^2}{2m}\frac{F_n(1/\ell)}{n^2}.
$$
由 (2) 得有号恒等式
$$
 (\ell/m)Z+\frac{ng^2}{2m}\frac{F_n(1/\ell)}{n^2}
       =\frac1m\sum_{\mathcal L}a_e s_e'
                        +\frac{g^2}{2m}\sum_{\mathcal L}a_e b_e^*. \tag{5}
$$
从 (1)、(4) 得
$$
 \boxed{\begin{split}
 Z+N/m&\le C/m+\frac C m\sum_{\mathcal L} w_e(s_e')_+,\\
 Z+N/m&\le C/m+C H_0 d+
          \frac C m\sum_{\mathcal R}w_e(s_e'-H_0s_e)_+ .
 \end{split}}                                                       \tag{6}
$$
墙标记的总数为 $O_R(m)$，故两式中改箱的费用均至多 $C/m$。$s_e=0$ 的可微内点必有 $s_e'=0$，所有一侧项只在真实的未接触行读数。$H_0$ 可逐个正则点任取。所有权均在当前点读取，没有对选图、选行、最近孔点或权求导。

**反向检验。** 即使完全没有角速度集中，(5) 中的未接触行仍能作正功。该项的系数有大小上界，乘间隙的总和也有上界，但这并未给出积分时的导数上界。将 (6) 用于多个窗口及增长损失见 [LogOpenings](LogOpenings.md)。
