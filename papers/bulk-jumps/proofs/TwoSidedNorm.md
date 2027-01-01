# 九个真实窗口的上墙反力积分有同阶下界

[NormWork (6)](NormWork.md) 给上界。用 [WholeWall (1)](WholeWall.md) 计入全部水平墙力，得到下界。在全部无跳的假设下，若试图用一个与范数无关的常数把上墙反力积分换成总连续损失，必然遇到下面的相反不等式。

## 1. 两侧积分

记
$$
       C_7'=\frac{16\alpha E_7}{1-b_7},\quad
       C_{\rm wall}=4(1+c),\quad c=(\sqrt{2E_7-1}-1)/2,
       \qquad N=4m^2-3k^2=8mg-4g^2 .
$$
沿用 [SeventhTips (2)](SeventhTips.md) 的 $\nu,\xi,\kappa$。给定 $\epsilon>0$，先选 $R_7$ 充分小右邻域中的非退化闭孔带，再对任意固定 $r$ 选 [NineGrids](NineGrids.md) 的 $9r$ 个同范数网格。固定任何给定的 $N$ 下界也可做到。[SeventhForce §3](SeventhForce.md) 的开窗适用。$z\in(0,1)$ 在所有上述选择后固定，最后取所有充分大的 $n$。

每窗 $\mathcal R_j$ 为开窗中相对损失 $0<y<z$ 的正则点，$Z_j=dy/dE$。记 $\underline B_{y,j},\overline B_{y,j}$ 为该点所有全局最优者、合格轴序及真实得分平衡上的下确界和上确界，未归一，均可测，见 [AllTips §2](AllTips.md) 和 [SeventhForce §4](SeventhForce.md)。则对任意可测 $A_j\subset\mathcal R_j$，
$$
 \boxed{\begin{aligned}
  \frac{(1-\epsilon)C_7'}{C_{\rm wall}}\,\sum_j\int_{A_j} Z_j\,dE
             -O(n^{-(\xi-\nu)/2})
     &\le N\sum_j\int_{A_j}\underline B_{y,j}\,dE\\
     &\le N\sum_j\int_{A_j}\overline B_{y,j}\,dE\\
     &\le (1+\epsilon)C_7'\,\sum_j\int_{A_j} Z_j\,dE
             +O(n^{-(\xi-\nu)/2}).
 \end{aligned}}                                                   \tag{1}
$$
可只在任意一组九窗上使用，常数允许依赖所有固定参数。若对 $A_j$ 上每份平衡另有 $B_y\ge m^{\nu_1}$，固定 $\nu_1>1/2$，则 $C_{\rm wall}$ 可换成二。该要求不作默认。

**证明。** 对 $p>m^{1+\nu}$，每份平衡 $B_y\ge c_*m^\nu\ge m^{.111}$，且 $B_x/p=1+O(1/m)$。用 $\mathcal Q=EgB_x/B_y$，直接换算
$$
    \frac{N B_y}{Z}=
       \frac{2\alpha E}{1-b_{mn}}\frac{N}{mg}
         \frac{\ell}{m}\frac{B_x}{p}\frac1{\mathcal Q},
        \qquad Z=\frac{ng^2}{2\ell}p .                            \tag{2}
$$
$N/(mg)=8+o(1)$。由 $R(b)$ 及 $\Theta$ 连续性，先固定足够小孔带再用 WholeWall (1)–(2) 留出误差余量，即在高压层上逐点得到 (1) 的两侧系数。低压层有 $Z=O(m^\nu)$，$B_y\le C(1+B_x/m)=O(m^\nu)$ 由 SeventhForce (1)。乘 $O(m^{-\xi})$ 的窗宽，使用 $m\asymp\sqrt n$ 及在选网后已固定的范数上界，即得 (1)。这里 $N$ 对不同点数可以不同。$\square$

取 $A_j=\mathcal R_j$ 时，任一组中右端的得分积分总和正是
$$
                            9z-\sum_{j=1}^9 H_{j,z}.
$$
只计严格内部的跳过层。若该组无跳，$N$ 倍反力积分至少是 $9z(1-\epsilon)C_7'/C_{\rm wall}-o(1)$，不论九个构型及其力怎样选。若能用独立方法把其中某种可选反力积分压到这个数以下并留固定正余量，就会在组内迫使真跳。上界没有这样做，常数比在邻域缩小时仍可到 $4(1+c)$。

## 2. 非同范数的小乘积窗口

在 [SeventhTips §3](SeventhTips.md) 的密度一选取中，(1) 可改为各窗用本身 $N_j$ 乘积分，$C_{\rm wall}=2(1+c)$。在提高反力门槛的正则集合上 $C_{\rm wall}=1$。误差可取为 $o(z_n)$，需按各阶先固定网格与共同首段，后把阶起始整数增大，确保包括该阶的 $N_j$ 上界在内的低压误差合计小于 $z_n$ 除以阶数。上述结论来自 WholeWall 最后一种量词。不能将同范数组的 (1) 直接改成这些系数，见 PhaseTargets 定理 2。

## 3. 真跳静力也有正贡献时

把 [LayerStress](LayerStress.md) 的构造用在本带。每个内部跳过层的左端闭值全局最优者有非零非负自应力，取 $B_x+B_y=1$。若其与 $(0,z)$ 的交长为 $d_u>0$，原子反力质量定义为 $d_u B_y/c_E$，$c_E=ng^2/(2\ell)$。这些最优者也在 WholeWall 的起始段内，$B_x=1+O(g)$，由 (2) 的纯代数换元（令 $p=1,\ Z=c_E$）得
$$
             \frac{(1-\epsilon)C_7'}{2}\,d_u
              \le N d_u B_y/c_E\le (1+\epsilon)C_7'd_u .          \tag{3}
$$
因此即使有跳，把原子补上也完全满足总积分下界。以上没有预设无跳，亦没有反证无跳。单靠普遍适用于两类力的几何上界，仍无法从这种量级比较中分出 $H_{j,z}$。需要实际速度、最小可选反力或严格得分遗漏。
