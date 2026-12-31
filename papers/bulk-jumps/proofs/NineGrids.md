# 同一点数的同范数网格与三窗消元

按用户提供的 2026-12-31 札记《同一点数的九个窗口，怎样挑出可比较的三个》复核并推广。这里的九个窗口属于**同一个点数的不同网格**，与 [NineBands](NineBands.md) 区分。下述有理系数只匹配整数尺度，不粘接接触图。

## 1. 任意长的同范数列

**定理 1**　取 [CommonLayers 引理 1](CommonLayers.md) 的孔面积闭带 $I$，内部非空。任给固定整数 $L\ge3$ 及 $Q\ge1$，对每个充分大的 $n$，存在 $L$ 个递增的正整数 $m_j$，各配一个正整数 $k_j$，$0\le j<L$，满足

* $b_{m_j n}=1-\alpha n/m_j^2$ 位于 $I$ 内两两分离的固定子带，$\alpha=\sqrt3/2$；
* $g_j=m_j-\alpha k_j>0$，$m_jg_j$ 同时在固定正紧带内，$4m_j^2-3k_j^2$ 完全相同，并且 $(m_j,k_j)$ 模 $Q$ 相同；
* 存在与 $n$ 无关的 $\rho>1$，使 $g_{j+1}=g_j/\rho$，$2m_{j+1}+\sqrt3 k_{j+1}=\rho(2m_j+\sqrt3 k_j)$，$\rho+\rho^{-1}\in\mathbb Q$；
* [AllClean (1)](AllClean.md) 的开窗均可用，物理闭窗两两不交且严格在可行区间内部。

故 $L=9r$ 时可分成任意固定 $r$ 组九窗，组间也有相同的范数。常数依赖 $I,L,Q$，不控制增长率，不要求 $mg\le .51$。

**证明。** 选 $A>4$ 任意大，满足 $\gcd(A^2-12,Q)=1$。对 $Q$ 的每个素因子，若整除 12 则取 $A\equiv1$，否则取 $A\equiv0$，用中国剩余定理。置
$$
 a_\pm=A\pm2\sqrt3,\qquad T_\pm=
 \begin{pmatrix}A&\pm3\\ \pm4&A\end{pmatrix}.
$$
在写法 $2m+\sqrt3 k$ 中乘 $a_\pm$ 正是让列向量 $(m,k)^t$ 左乘 $T_\pm$。对 $Q=1$ 取 $b=1$，否则可统一取 $b=(Q^4)!$，因可逆矩阵模 $Q$ 至多 $Q^4$ 个，故 $T_\pm^b\equiv{\rm Id}\pmod Q$。令
$$
 D=A^{b(L-1)},\quad w_j=a_-^{b(L-1-j)}a_+^{bj},\quad
 \rho=(a_+/a_-)^b,\quad H=(A^2-12)^{b(L-1)} .
$$
$\rho$ 的共轭为 $\rho^{-1}$，$w_j\overline w_j=H$。固定 $b,L$，令 $A$ 变大有 $w_j/D\to1$。先选 $b_*$ 在 $I$ 内部，再固定足够大的 $A$，使 $1-(1-b_*)D^2/w_j^2$ 是 $I$ 内部的 $L$ 个不同数。取含 $b_*$ 的小闭区间 $I_0$，有正长度，使这批映射在 $I_0$ 的像有两两不交的闭邻域，仍在 $I$ 内。

置 $N=\lfloor n/D^2\rfloor$，用 CommonLayers 引理 1 的整数选取部分在 $I_0$ 取**一个**种子 $(m,k)$，$b_{mN}\in I_0,\ mg\asymp1$。令
$$
 2m_j+\sqrt3 k_j=(2m+\sqrt3 k)w_j,\quad
 g_j=g\overline w_j,\quad m_j=m w_j+\tfrac12 g(\overline w_j-w_j).
$$
首式和共轭给出另两式，及所述范数和模条件。$m_j,k_j$ 终于都为正且递增。$m_jg_j=Hmg+O_{A,b,L}(g^2)$，$b_{m_jn}=1-(1-b_{mN})D^2/w_j^2+O_{A,b,L}(n^{-1})$。取一个足够大的固定紧带包含全部 $m_jg_j$，对**原来的 $n$** 用 AllClean 定理 1 即得。$N$ 只用于选整数。$\square$

## 2. 不限等距的消元

对正整数 $s$ 置 $c_s=(\rho^s-\rho^{-s})/(\rho-\rho^{-1})$。这是正有理数，因为 $c_0=0,c_1=1$ 且 $c_{s+1}=(\rho+\rho^{-1})c_s-c_{s-1}$。对任取 $i<j<k$，令
$$
 \lambda=\frac{c_{k-j}}{c_{k-i}},\qquad
 \mu=\frac{c_{j-i}}{c_{k-i}} .
$$
直接代入 $\rho^{\pm j}$ 得
$$
 \boxed{\quad \lambda v_i+\mu v_k=v_j
              \qquad(v=m,\ k_{\rm grid},\ g).\quad}                 \tag{1}
$$
因此同一批正整数份数能同时匹配两轴。不等距时一般要用不等份数。等距步长 $d$ 时 $\lambda=\mu=1/C_d$，$C_d=\rho^d+\rho^{-d}$，还有 $g_i g_k=g_j^2$。

记 $\ell_a=m_a-E_a g_a^2/2$。三个实际位置的残差及在三窗同时正则的相对得分层上的导数为
$$
 \begin{split}
 \mathcal R_{ijk}
    &=\frac{2(\ell_j-\lambda\ell_i-\mu\ell_k)}{g_j^2}
      =\lambda\rho^{2(j-i)} E_i+\mu\rho^{-2(k-j)} E_k-E_j,\\
 \mathcal R_{ijk}'(y)&=\frac{2}{n g_j^2}
       \left(\lambda\frac{\ell_i}{p_i}+\mu\frac{\ell_k}{p_k}
                           -\frac{\ell_j}{p_j}\right).
 \end{split}                                                       \tag{2}
$$
这里 $y=[F_n(t_a(s_a)+)-F_n(t_a(E_a))]/n$ 在各窗分别取，$s_a$ 为开窗起点。若三窗内部无跳，$0<y<z\le1$ 都在其像内，反函数连续严格递增且分段 Nash。$p=-tF_n'(t)/n^2>0$，故 $\ell'=-\ell/(np)$。对 $m=m_0\asymp\sqrt n$ 和 AllClean 指数 $\xi$，
$$
           \int_0^z|\mathcal R'_{ijk}(y)|\,dy
              =\operatorname{Var}_{(0,z)}\mathcal R_{ijk}
              \le C m^{-\xi}.                                    \tag{3}
$$
此处只用单调和三路各自的窗宽。端点若有导数奇性，在有限个正则段取反常积分即可。等距时用户札记的残差为本式的 $C_d$ 倍。没有假定 $\mathcal R$ 或其变化为零。

## 3. 共同得分层

取 $.111<\nu<\xi<\kappa<1/9,\ 0<\omega<\nu-.055$。对任意固定 $h>0$ 取 AllClean 中共同的 $z=z_h$。指定一组九窗，假设九个开窗内都无跳。则在 $(0,z)$ 去掉长至多 $C m^{\nu-\xi}$ 的集合后，同时有全部九窗的正则全局最优值、固定孔外完整性及 $p_j>m_j^{1+\nu}$。这只对九窗用 AllClean (2) 及有限分割，不需假定其他窗无跳。以下事件半代数或可测。特别地比较含实指数的阈值时，固定 $n$ 后阈值只是常数。可对所有最优者、允许的轴序及其非负得分平衡作存在量化。

令红表示存在上述选择使 $B_y\le m_j^\omega$，蓝表示相反。由 [有限枚举](../certificates/nine_grids.py)，九位置两色必有同色等距三元组。16 个等距三元组连同颜色有 32 个事件，至少一个固定事件在测度 $\ge (z-Cm^{\nu-\xi})/32$ 的集合上发生。无红色等距三元组时至少四个位置为蓝，且有蓝色等距三元组。

使用 (1) 还可得到

* 九位置两色若红色个数为 $a$，任意同色三元组共 $\binom a3+\binom{9-a}3\ge14$ 个。所以固定三元组和颜色的测度下界可取 $(z-Cm^{\nu-\xi})/12$，代价是放松等距。
* 可改为四种可测颜色，九位置仍必有三个同类，固定事件至少有 $(z-Cm^{\nu-\xi})/336$。例如在蓝中再分是否存在 $B_x\ge\epsilon m B_y$ 的平衡。若用趋零阈值，余下类型就强迫 $B_x=o(m B_y)$，满足 [EmptyColumns (1)](EmptyColumns.md) 的反力条件。要同时有该文的全部固定孔外完整性，须先让 $h\downarrow0$ 并相应缩小 $z_h$，再沿对角线选取，不可将一个固定 $h$ 当成所有 $h$。
* 对一般 $s$ 色，$2s+1$ 窗已足够。若目标只是排除两种颜色分别在任意三个位置同时出现总长度为 $o(1)$，每组只需五个窗。

这里的下界均允许集合碎成很多小段。若每组能排除所有这些正测度事件，则每组内部至少一跳，定理 1 给 $J(n)\to\infty$。仍未证明这种排除。
