# 墙边横功全为零时，首段得分还差多少

这里反向检验第一深窗。在两个靠墙的开三角形及它们之间的中央线上，即使把真正的水平接触功**全部置零**，仍得不到九个窗口的连续下降严格小于 $9z$。本篇确定换算中各项的符号、大小和未控制项。[LayerStress](LayerStress.md) 还给出用**真实最优者**检验静力估计的办法。本篇没有断言九窗确实能同时无跳。

## 1. 同一点数、开窗、保留的首段

用 [NineGrids §1](NineGrids.md)、[PowerLayers](PowerLayers.md)、[AllClean 定理 1](AllClean.md)、[AllTips](AllTips.md)。固定充分小且有非空内部的正孔面积闭带 $I$，第一层阈值在 $(1.29130,1.29600)$ 内。先任定正整数 $r$，再固定选网常数。对每个充分大的整数 $n$ 可选 $9r$ 个网格，分成 $r$ 组。记
$$
 \alpha=\sqrt3/2,\quad b=1-\alpha n/m^2,\quad
 g=m-\alpha k,\quad \sigma=Eg^2/2,\quad \ell=m-\sigma,\quad
 t_{\rm phys}=1/\ell,\quad N=4m^2-3k^2=8mg-4g^2 .
$$
$N$ 在所选网格间相同，可以随 $n$ 变化，$0<G_-\le mg\le G_+$ 是固定紧带，绝不要求 $mg\le .51$。复核选网时，令 $L=9r$，$A>4$ 是大整数，
$D_0=A^{L-1},\ w_j=(A-2\sqrt3)^{L-1-j}(A+2\sqrt3)^j$。
在 $n'=\lfloor n/D_0^2\rfloor$ 用 [CommonLayers 引理 1](CommonLayers.md) 取一个种子 $(m_0',k_0')$，在二次域乘 $w_j$ 即
$2m_j+\sqrt3k_j=(2m_0'+\sqrt3k_0')w_j$。模二保留偶常数项。取共轭得 $g_j=g_0'\overline w_j$，取范数给公共 $N$。孔带映射为
$1-(1-b_{m_0'n'})D_0^2/w_j^2+O_{A,L}(1/n)$。
先对 $I$ 内一点固定足够大的 $A$，再缩小种子的正长度带，所得像有两两分开的闭邻域，均在 $I$ 内。全部 $m\asymp\sqrt n$，下述物理闭窗两两不交且在可行区间内部。种子不用于最优值比较。

固定
$$
 .111<\nu<\xi<\kappa<1/9,\qquad
 0<b_*<\min(1/4,(1-9\kappa)/2).
$$
用 PowerLayers §2 的门槛 $e$ 和 $W=5\cdot10^5m^{-\xi}$。每窗取 AllClean 的非跳起点 $s\in[e-3W,e-2W]$，终点 $t=e+W$，能量宽 $h=t-s\in[3W,4W]$。记
$$
 \mathfrak l(E)=(F_n(1/m)-F_n(1/\ell))/n,\quad
 a=\mathfrak l(s)=\mathfrak l^+(s),\quad y(E)=\mathfrak l(E)-a .
$$
$a\le C,\ a-\mathfrak l^+(s-m^{-\kappa})\le C m^{\xi-\kappa},\ y(t)>1$。
取 AllTips 的固定外部余量 $h_*$，固定 $0<z\le z_{h_*}\le1$。还可按所需的**固定**外部余量及精度再缩小 $z$，最后才让 $n$ 趋于无穷。常数允许依赖 $I,r,A,G_\pm$、指数、选定的外部余量、精度和相应的匹配常数。以下未指定数值的常数只从这些输入及所引定理继承。

在 $(s,t)$ 且 $0<y<z$ 的正则开段置
$$
 S=F_n(1/\ell),\quad s_F=S/n^2,\quad
 p=-t_{\rm phys}F'_n(t_{\rm phys})/n^2,\quad
 c_E=\frac{ng^2}{2\ell},\quad Z=\frac{dy}{dE}=c_Ep,\quad d\mu=Z\,dE .
$$
别处 $\mu$ 为零。用 $\mathcal G$ 记其中 $p>m^{1+\nu}$ 的部分，$H_z$ 是开窗内每一真跳跳过的相对损失区间与 $(0,z)$ 的交长之和。半代数有限分段、左连续和上述两个端点条件给
$$
 z=H_z+\mu(\mathcal G)+d_{\rm low},\qquad
 0\le d_{\rm low}\le c_t m^{1+\nu}h,\qquad
 \sum_{9r}d_{\rm low}\le \delta_n:=\sum_{9r}c_t m^{1+\nu}h
                =O(n^{-(\xi-\nu)/2}).                         \tag{1}
$$
$c_t=ng^2/(2\ell(t))$，这里的 $t$ 是终点能量。端点原子均未计入。各窗可以有自己的真实最优者、定向和平衡。

## 2. 有号的有限功公式

在 $\mathcal G$ 上用 [IntegerPaths](IntegerPaths.md) 的单位接触实际平衡。点 $X_i$ 在边长 $\ell$ 的物理方形内，$f_i$ 是物理距离和的梯度除以 $n^2$，$F=\sum|f_i|\le1$，$M=m^2\max|f_i|\le m^2/n$。$B_x,B_y$ 只计右、上墙。每份平衡满足
$$
 p=B_x+B_y-s_F,\qquad B_y\ge c_* p/m,\qquad
 \widehat B_x\le m/c_*\cdot(1+s_F/p).                          \tag{2}
$$
帽号表示除以 $B_y$。第一式在固定最优解析支上用速度测试平衡，见 [InversePressure (3)](InversePressure.md)。后两式用 AllTips (1),(4)，其中 $m^{1.1109}M=o(m^{1+\nu})$ 可吸收。以下静力公式也适用于非零非负自应力，取 $f=0$，由 AllTips (1) 有 $B_x\le C m B_y$，因此 $B_y>0$（总墙力为零时用坐标测试得零应力）。此时不用 (2) 的导数公式。

按 [ReverseHeights (1)](ReverseHeights.md) 用同一最近格标号 $Q_i$，写 $X_i=Q_i+gW_i$。固定完整外框保证贴墙点标在 $x=0,m$ 或 $y=0,\alpha k$ 上。允许内侧标号重复、接触不保格。置
$$
 \theta=\sigma/g=Eg/2,\qquad \Phi=\sum_i \widehat f_i\cdot W_i,\qquad
 |\Phi|\le C M/(mg B_y).
$$
末式来自 $\sum |X_i-Q_i|\le Cm$。对单位接触 $d_e=X_j-X_i$ 用同一方向取差。把平衡
$f_i+\sum_j l_{ij}(X_i-X_j)=\sum_\nu b_{i,\nu}\nu$ 与 $W_i$ 点乘相加，得
$$
 1-\theta(1+\widehat B_x)=
 \Phi+\sum_e\widehat l_e d_e\cdot\Delta W_e,\qquad
 d_e\cdot\Delta W_e=\frac{1-|\Delta Q_e|^2+g^2|\Delta W_e|^2}{2g}.
                                                                  \tag{3}
$$
上墙读 $1-\theta$，右墙读 $-\theta$，另两墙读零。若格邻，则这一项正是 [LinePower (2)](LinePower.md) 所用的非负功。水平格接触时它等于竖分力乘归一化竖差再除以 $1+d_{e,x}$（步向右读）。非格邻项的和记 $P_{\rm bad}$，保留符号，无小量假定。

## 3. 完整贯穿链恰贡献多少

令 $\mathcal P$ 为恰走 $m$ 条单位接触的左右贯穿链，$r_P$ 为两端墙力及沿链水平分力的最小值。链彼此不交，置
$$
 R_c=\sum_{P\in\mathcal P}\widehat r_P,\qquad \rho=\widehat B_x-R_c,\qquad
 c_{\rm ex}=(m+1)^2/\ell-\ell=2(1+\sigma)+(1+\sigma)^2/\ell .
$$
有
$$
 0\le\rho\le\widehat F+\ell(1+\widehat F)/c_{\rm ex}.             \tag{4}
$$
此处独立复核了蜂窝分支 [WallIntervals §§1–3](https://github.com/RunxuanMa/dyadic-separation/blob/3398e776a3e7517c621393a501df6dfe40328fc6/papers/honeycomb/WallIntervals.md)。从墙到墙扣除最短链上的最小水平流，余下横向分解只有至多 $\widehat F$ 的所选墙流可由体力起止。余下每条贯穿路径至少走 $m+1$ 步。对水平增量 $a_e>0$，竖向增量 $b_e$，每单位流收费 $\sum b_e^2/a_e=\sum 1/a_e-\ell\ge c_{\rm ex}$，全图收费不超过 $\ell(1+\widehat F)$，由竖向截线积分即得。若只读墙上区间 $I'$，每条只取到首次收满 $c_{\rm ex}$（最后一边按比例），沿程绝对竖移由 Cauchy 不超过 $\sqrt{\ell c_{\rm ex}}$。故右端的 $\ell$ 可换为区间以此半径加宽后与墙的交长。若上下均留固定宏观余量的全宽完整带内读墙，可只收最初两条斜步，每条 $3/2+O(1/m)$，因为横步保持排号，长排到长排不可能恰走一次斜步。此时改用 $3-O(1/m)$ 及 $O(1)$ 物理加宽。

对最短链有 $\sum(1-a_e)=\sigma$，故 $a_e\ge1-\sigma$。横向部分和与整步相差至多 $\sigma$，任一竖向部分和模至多 $\sqrt{2m\sigma}$。从完整外框上的长排端点出发，整链都在相应水平格位的 $O(1/m)+\sigma+\sqrt{2m\sigma}=o(1)$ 邻域。故即便走近孔尖，**最近格标号沿全链逐步恰差水平单位向量**。链不可能宏观地深入断排高度开带，因为这样它将穿过孔内的一个固定紧块，违反 [ChainBlocks §2](ChainBlocks.md) 的孔内排除。

从每边的归一化轴力扣去 $\widehat r_P/a_e$，所得非负余量记 $\widehat l_e^\rho$，链外照旧。扣掉的 (3) 中的功为
$$
 P_c=\sum_P\frac{\widehat r_P}{g}\sum_{e\in P}\frac{1-a_e}{a_e}
       =\theta R_c+e_c,\qquad
 0\le e_c\le\theta R_c\frac{\sigma}{1-\sigma}=O(m^{-2}).           \tag{5}
$$
在 AllTips (1) 第一行的两尖区域，**包括未扣余量**的链上全部功还满足
$$
 \sum_{P,e\ {\rm 尖}}\frac{\widehat l_e(1-a_e)}g
 \le\frac{C m^{-1-1/10000}}{(2-\sigma)g}
 \le\frac{C}{(2-\sigma)G_-}m^{-1/10000}.                          \tag{6}
$$
这不估计孔尖附近的所有非链边。

记 $U=\sum_{|\Delta Q|=1}g\widehat l_e^\rho|\Delta W_e|^2/2\ge0$，
$\mathcal R=U+P_{\rm bad}+\Phi+e_c$。将 (5) 代入 (3)，代数整理得到
$$
 Eg\widehat B_x=1-\theta+\theta\rho-\mathcal R,\qquad
 L_E=Eg(1+\widehat B_x)=1+\theta+\theta\rho-\mathcal R .
                                                                  \tag{7}
$$
特别在 $\mathcal G$，$Eg\le L_E\le Eg[1+(m/c_*)(1+s_F/p)]$。即使 $P_{\rm bad}$ 很负，组合仍有这个上界。不能由此给 $U$ 单独定上界。

## 4. 剩余各区与九窗总量

先在有限网写不丢项的公式。令
$$
 k_E=\frac{ng}{2E\ell}
 =\frac{(1-b)N}{16\alpha E}\frac m\ell\left(1+\frac{4g^2}{N}\right).
$$
由 (2),(7)，在 $\mathcal G$ 上有
$$
 \boxed{\quad Z=k_E B_y[1+\theta+\theta\rho-U-P_{\rm bad}-\Phi-e_c]
                       -c_E s_F .\quad}                           \tag{8}
$$
按任意可测选择取最优者、轴序及平衡。可用半代数选择，格标号在等距时按固定顺序取。左边与选择无关。任取一组九窗 $Q$，置
$$
 \begin{split}
 \mathcal T_Q&=\sum_{j\in Q}\int_{\mathcal G_j}k_E B_y L_E\,dE,\qquad
 d_Q=\sum_{j\in Q}d_{{\rm low},j},\\
 d_Q^S&=\sum_{j\in Q}\int_{\mathcal G_j}c_E s_F\,dE
 \le\frac{\sqrt2}2\sum_{j\in Q} c_t h=O(n^{-(1+\xi)/2}).
 \end{split}
$$
网格下标在积分内省略。**精确差额**为
$$
 \boxed{\quad \sum_{j\in Q}H_{z,j}=9z-d_Q+d_Q^S-\mathcal T_Q .\quad} \tag{9}
$$
所以 $\mathcal T_Q<9z-\delta_n$ 足够，$\mathcal T_Q\le9z+o(1)$ 不够。若全连续，取高压区各窗 $k_E$ 和 (7) 的 $L_E$ 上界在全组的最大值 $k_+,L_+$，必有
$$
  \sum_{j\in Q}\int_{\mathcal G_j}B_y\,dE
       \ge \frac{9z-\delta_n}{k_+L_+},\qquad
 \frac{\sum\int_{\mathcal G_j}B_y\,dE}{\sum_{j\in Q}h_j}
       \ge\frac{9z-\delta_n}{k_+L_+\sum_{j\in Q}4W_j}.              \tag{10}
$$
$k_+\asymp N$，$L_+$ 允许依赖 $G_\pm$。积分换成得分时每窗在高压处恰有
$k_E B_y\,dE=(1+s_F/p)\,dy/L_E$。不能把 $L_E$ 的点态 $o(1)$ 乘未经控制的 $\int B_y\,dE$。如果另有 $L_E\ge c>0$，该乘法才可由 (9) 控制。直接估计 $k_E B_y|\Phi|$ 则至多 $C k_E M/(mg)$，积分为 $O(\sum h_j)$，不需要这样的下界。

下面是 (8) 中各区域可做的删减。宏观坐标取 $w=(y_{\rm pos}-1/2)/\sqrt3$，$D=\max_K |w|$、$R=\max_K(|x_{\rm pos}-1/2|+|w|)$，$K$ 为孔。在每翼 $x$ 从近墙计。有限网按格步中点、任意固定 $d>0$ 先分 $|w|>D+d$、$||w|-D|\le d$、$|w|<D-d$，第三部分再分翼和剩余内区，逐个计入 $U$，非格邻项一直另计。有临界线时只归入一块。取序列极限的局部结论均指 $y=o(1)$ 的起始损失，或 AllClean 定理 2 的支撑点。对固定块及正误差可先取足够小的固定 $z$ 反证转用，因为
$\mathfrak l(E)-\mathfrak l^+(E-m^{-\kappa})\le y+C m^{\xi-\kappa}$。
不能由此在一个固定 $z$ 上同时使用无穷多个趋零的误差。

* 断排翼上 [WingAtoms (2)](WingAtoms.md) 限制真实水平功只在 $x\le 1/2-R-|w|$，上下两半分别至多 $C M_b,C M_t$，合计至多 $C\min(M_b+L_b,M_t+L_t)$，其中 $M_i$ 是接口同点竖力原子与横移跳差的乘积和，$L_i$ 是斜切线入口原子。常数随固定极限及局部位移界。假设 $0<x<D-|w|$ 内两三角形和中央线均无水平功，仍留外侧区域、边界线、斜功和孔侧端。若假设整个中央水平线也无功，或加强至全断排开翼无水平功，(8) 中都是删掉 $U$ 的一个**非负减项**。这本身不减小 (8) 的上界。它可以改进别的约束，例如 [CentralCut (2)](CentralCut.md) 中若整条中央线无功，得 $A_m=1+o(1)$，原下界为 $2/(1+\sqrt{1+8(G/\sqrt3)(1-2R)})$。这是该截口向两端的加权量，不是对 $B_y$ 的上界。
* 完整排带还留有整条 (5)。若 $a_e$ 是横步水平增量，则 (3) 的格邻功为 $\widehat l_e b_e^2/[g(1+a_e)]$，故完整带内其横步和是 [ForwardWork (2)](ForwardWork.md) 的 $H/2+o(1)$。以带内右墙力 $\widehat B$ 及穿口竖力加权高度差 $A$ 记，[PairedRows (2)](PairedRows.md) 和 ForwardWork 给 $H\le A+o(1)\le Eg\widehat B+o(1)$，$2A=Eg\widehat B+H+o(1)$。这些常数允许 $H=A=Eg\widehat B+o(1)$，并允许上下各付一半。完整带以外的过渡排不可用此式任意延拓。孔侧 (6) 只管链功，未给出必须由孔侧承担的正量。$L_E\to0$ 的另一极端涉及 [StrictTables (2)](StrictTables.md) 的集中条件，不能假定已被排除。

**总量关系的取值检验。** 即使将 $\rho,U,P_{\rm bad},\Phi$ 全设为零，(3)–(8) 仍容许 $Eg\widehat B_x\to1,\ P_c\to1/2,\ L_E\to1$。更精确地，每条形式链取两步 $a_0=1-\sigma/2$，竖分量相反、模 $\sqrt{1-a_0^2}$，其余全水平。取
$$
 R_c=\widehat B_x=\frac{1-\theta}{\theta(1+1/a_0)},\qquad
 P_c=\theta R_c/a_0,\qquad H_c=(1+a_0)P_c=1-\theta .
$$
分上下两条链各一半，单步竖力为
$R_c\sqrt{1-a_0^2}/(2a_0)\to 1/(2\sqrt{2E_0})<1$，
式中 $E\to E_0$。每条链的水平亏长恰为 $\sigma$。按 $A=H_c/2$ 分配两带端口量，符合上列带功关系至 $O(g)$。可让这些步远离孔尖。给定任意一窗中正的 $Z$，令 $B_y=(Z/c_E+s_F)/(1+R_c)$，则 (8) 精确成立。取 [ScalarBridges (1)](ScalarBridges.md) 的任意窄连续段，符号上可付全额损失；九窗间的网格关系不涉及链力。在 $L_E=1+O(g)$ 的这种情形，若每窗付全额且沿子列 $b\to b_\infty,\ E\to E_0$，则
$$
 \int_{\mathcal G} B_y\,dE
       =(z+o(1))\frac{16\alpha E_0}{(1-b_\infty)N}.                \tag{11}
$$
这里只检验列出的**合计量**，没有造出将竖力送进、送出这些步的斜边。尤其不能把 $\rho=0$ 当作一张已满足横向逐点平衡的真实网。下一层检验见 LayerStress。

## 5. 与第七宽度分开

[NormWork (1),(6)](NormWork.md) 在 $R_7=T-2/7$ 附近及 $E_7=1+((7-\sqrt{13})/6)^2$，对其另外选出的开窗，给出以 $C'_7=16\alpha E_7/(1-b_7)$ 计的
$$
 \sum\int B_y^*\,dE
 \le (1+\epsilon)C'_7\sum(z-H_z)/N + O(n^{-(\xi-\nu)/2}).
$$
先固定 $\epsilon$、所需邻域及孔带，再固定 $G_\pm,z$。该处有 $Eg B_{\rm far}/B_y\ge1-\epsilon$，这里没有调用。即使在第七宽度处取 $Eg B_x/B_y\to1$，反向系数也是 $N/C'_7$。第一深窗的 (11) 则直接由 (8) 算出。两处公共的 $N$ 都不能凭网格数相加省去。固定 $r$ 时，若能使每组 (9) 右边为正，物理分离即给 $J(n)\ge r$。尚缺的是对**正则下降**能用、在跳点自应力上不适用的估计。
