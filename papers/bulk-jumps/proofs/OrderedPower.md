# 按高度把几乎全部横压力配给孔尖障碍

[InnerGate](InnerGate.md) 给出一批互不相交的强障碍。以下保留全部相邻带，允许相邻带共用端链，把总量的固定正比例提高到渐近全部，并在**每一个高度前缀**控制误差。配给的是非负数值，未假设有从端链逐份沿接触走到指定障碍的流。

## 1. 命题

使用 InnerGate 定理 1 所有假设及记号，$P_*=X/m^2>0$，$M\le C m^{.889}P_*$，$Y\le C m^{.945}P_*$。按真实高度从下向上排列全部最短左右贯穿链 $P_1,\ldots,P_s$，含零荷载链。置 $r_i=r_{P_i}$ 为 [IntegerPaths (1)](IntegerPaths.md) 的最小横流，$R_i=\sum_{j\le i}r_j$。在每对 $P_i,P_{i+1}$ 之间，沿用 [InnerGate §5](InnerGate.md) 的整宽竖功 $G_1^V$，孔尖截断竖功 $G_{\chi_0}^V$，端链向量功 $T$ 及体力费 $A$。这里 $A$ 用 $\chi=.10$，即 [SeparatedBands](SeparatedBands.md) 中的半径为 $m^{.10}e_i$。

只给下列相邻对分配容量。两链属于同一侧的第一组 $||w_P|-D|,||w_Q|-D|\le\rho_0$，是 InnerGate 保留的坏层，开带内左右贴墙点的最近格误差均 $\le m^{-1/2}$。置
$$
        c_i=\frac{[\min(G_1^V,G_{\chi_0}^V,T-2A)]_+}{2\sigma}.
$$
其余对及 $i=s$ 置 $c_i=0$。取 $\eta=1/10000$。

**定理 1**　存在非负 $s_i\le c_i$，使得
$$
 \boxed{\quad 0\le R_i-\sum_{j\le i}s_j\le C m^{-\eta}X
                    \quad(1\le i\le s),\qquad
                  \sum_i s_i=(1+O(m^{-\eta}))X .\quad}           \tag{1}
$$
且 $s_i\le C m^{-.063} X$。每个 $s_i>0$ 的带有 SeparatedBands §1 的全部嵌套障碍，且 [WorkRoutes 定理 1](WorkRoutes.md) 的路径量和嵌套量各至少 $2\sigma s_i$。在两尖第一组**以外**的链的 $r_i$ 之和至多 $C m^{-\eta}X$。

**正则红窗。** 在 [NineGrids §3](NineGrids.md) 的任一红色正则高压层，取任一实现红色的真实平衡，$p=-t F_n'(t)/n^2$。则
$$
 \begin{split}
       &\sum r_i=p(1+O(m^{-(\nu-\omega)})),\qquad
        \sum s_i=p(1+O(m^{-\eta})),\\
       &\sum_{\rm 两尖第一组}r_i=p(1+O(m^{-\eta})).
 \end{split}                                                       \tag{2}
$$
同样适用于任何满足定理反力假设的正则点，此时第一式用 $.055$ 代 $\nu-\omega$。第一组的归一化纵半径是固定倍的 $m^{-.254}$，截断横半径是 $2m^{-.127}$。障碍本身仍可伸出横向截断。

## 2. 连续一段链的费用

先证对任意 $1\le u\le v\le s$ 有
$$
                    \sum_{j=u}^v r_j\le
               \sum_{j=u}^{v-1}c_j+C m^{-\eta}X .                 \tag{3}
$$
用 [ChainTransport (4)](ChainTransport.md) 的竖平衡，改用 $V_P=y_P-\alpha j_P$。因链内常数试验也成立，改基准没有余项。每条链的左边至少 $2\sigma r_i$，来自 $b_e^2/a_e\ge2(1-a_e)$，$a_e>0$ 是朝右横步增量，$b_e$ 是竖增量。总链体力费至多 $C M/m$，碰上下墙的费至多 $C Y/m$，见 SeparatedBands §2。只在 $[u,v]$ 内相加，内部每一对产生一次带符号的 $G_1^V$，两头各多一个单口。由 [SinglePort (1)](SinglePort.md) 取 $\epsilon=.001$，每个完整单口的绝对值至多 $C m^{-.039}P_*$。事实上 $53/57-.889-.001>.039$ 且 $7/171-.001>.039$。

以下说明 [InnerGate §§2–5](InnerGate.md) 的费用在此截取后有统一余量。为避免把总和小误用为正部和小，分项说明。

1. 最外高度仍按 [ShellPressure (5)](ShellPressure.md) 使用。若所取链段在最外高度处截断，直接以该高度全部链的非负 $2\sigma r_i$ 上界计入，配对前先切断与内侧各组的接口。最外横段 $1-\chi_J$ 的估计 [ExteriorMesh (1)](ExteriorMesh.md) 本就允许任意子族。$\zeta=10^{-5}$，两项分别为 $C m^{-1+7\zeta}Y$ 与 $C m^{-1+16\zeta}P_*$，均为 $O(m^{-\eta}P_*)$。分组多出的 $O(\log m)$ 个单口可以直接用 SinglePort，毋须再分截断。
2. 所取完整好层按 [FirstUnit §2](FirstUnit.md) 的逐层不等式，合计至多 $C Y/m+C M(H_*a_0^3+\log^2(2m)/m)$。其中 $H_*=m^{-4/7}\log^{1/7}(2m)$，$a_0=m^{-.127}$。丢弃的 $O(\log m)$ 对用完整单口费。上述各项均为 $O(m^{-\eta}P_*)$。
3. 对余下坏对，非第一组的整带贡献，以及第一组每对的 $(G_1^V-G_{\chi_0}^V)_+$，各自总上界可取 $C m^{-\eta}P_*$。确实 [InnerGate (9)–(15)](InnerGate.md) 允许任意子族，故第一组取差为正的对。最坏指数至多 $-1/2000$，即使按平方根减半、加 $3\cdot10^{-6}$ 和固定次对数，仍有上述余量。最外横段已经由第 1 项计入。下尖反射时若使用相差 $O(g)$ 的共同高度原点，整带试验统一用原格反射后的位移即可。各次横截断使用同一基准。
4. 第一组开带内若有左右贴墙点误差 $>m^{-1/2}$，按 SeparatedBands §2 在固定外框用 [MovingDisks](MovingDisks.md) 的指数 $.001$，至多 $O(m^{.001})$ 个这样的带。用完整单口略去。余下的从 $G_1^V$ 换到 $2\sigma c_i$，除第 3 项外还需 $\sum |T-G_1^V|+2\sum A\le C(Y/m+m^{-.90} M)$，按 SeparatedBands §§2–3。这仍为 $O(m^{-\eta}P_*)$。这里只用
$$
       a\le [\min(a,b,c)]_+ +(a-b)_++(a-c)_+ .
$$

以上只涉及所取链段内部的带。得到 $2\sigma$ 乘 (3) 的形式，因 $\sigma\asymp m^{-2}$ 即证。特别地没有把位于段外的正功当作段内可用量。外部链至多分成三段，段内所有容量为零，故也得链最小流的高度定位。

## 3. 按序配给

令 $s_i=\min(c_i,R_i-\sum_{j<i}s_j)$，$D_i=R_i-\sum_{j\le i}s_j$。则 $D_0=0$，
$$
   D_i=(D_{i-1}+r_i-c_i)_+
          =\max\left(0,\max_{1\le u\le i}\sum_{j=u}^i(r_j-c_j)\right).
$$
(3) 给出 (1) 的前缀误差。$0\le X-\sum r_i\le2F+\ell Y\le C m^{-.055}X$，故有总量结论。每对 $2\sigma c_i\le C H_* Z_0$，由 InnerGate (2) 及 $4/7-.508>.063$ 得所述单项界。$s_i>0$ 时 WorkRoutes 的 $W-2\varepsilon\ge T-2A\ge2\sigma s_i$，按 SeparatedBands §3 得全部障碍和两种传功量。这里只要求严格正，不要求每个入选项先超过 $cP_*/m$。需要闭带互不相交时可按起链序号奇偶分两类，但 (1) 使用两类的全体。

最后 $|p-X|\le C(1+B_y)$ 对真实得分平衡成立。红窗有 $p>m^{1+\nu}$ 且 $Y\le C m^\omega$，故 InnerGate (1) 成立，$X/p=1+O(m^{-1-\nu+\omega})$。结合 IntegerPaths 及 (1) 得 (2)。若只知定理反力条件，因 $p=B_x+B_y-F_n/n^2$ 且 $F_n/n^2\le C F$（用坐标试验），有 $|p-X|\le C Y$，仍得所述改写。$\square$
