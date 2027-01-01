# 真实接触的上升低台与系数二

[SlowTrace](SlowTrace.md) 要求斜功来自慢路上的绝对连续升高。这里使这种升高由真正的单位接触传递。**只有完整带及两端的竖荷载**，不把端荷载说成方形的墙反力，不施加得分体力。下一篇 [ZigzagSwap](ZigzagSwap.md) 在同一点数同一间距作反向得分检验。

## 1. 参数与各排

用最小间距作长度单位。取偶数 $m\to\infty,\ mg\to G\in(0,\infty)$，固定 $1.28\le E\le1.34$。取宽 $\ell=m-2d$，其中 $d=Eg^2/4$。下文的奇数 $N\ge3$ 是每半长排的折数，与格网范数无关。取
$$
    E/(2N)<a^2<E/4,\quad a>0,\quad H_0=ag,\quad
    a_*=\tfrac12(a+\sqrt{E/(2N)}).
$$
固定 $\lambda>0$ 足够小，如
$$
    N\lambda<1/100,\qquad EG\lambda<a-a_*,\qquad
    8aG\lambda<1/10.
$$
令 $L=\lfloor\lambda m\rfloor,\ b_j=\lfloor m/4\rfloor-jN,\ r_j=b_j-N-1$。记
$$
 \delta(w)=1-\sqrt{1-w^2},\qquad
 \beta(u)=\sqrt{1-(1/2-u)^2}-\alpha,\qquad \alpha=\sqrt3/2.
$$
从 $p_0=0$ 开始，对 $0\le j<L$ 解
$$
 w_j=H_0-p_j-\beta_j,\qquad u_j=d-\delta(w_j),\qquad
 \beta_j=\beta(u_j),\qquad p_{j+1}=p_j+2\beta_j.                 \tag{1}
$$
充分大时 $p_L\le 2Ld<(a-a_*)g$。事实上，只要 $p_j\le2jd$，在 $0\le\beta_j\le d$ 上，右边的合成将区间映入自身，Lipschitz 常数 $O(g)$，且 $d/2<u_j<d$。这同时给出归纳。特别地
$$
    2\beta_j\ge .5d,\qquad
    \delta(H_0-p_j-2d)>d/N                                      \tag{2}
$$
（第二式也用于 $j=L$）。这里用 $\beta(u)/u\to1/\sqrt3$。

长排 $A_j,\ 0\le j\le L$ 和短排 $S_j,\ 0\le j<L$ 的参考位置分别是
$(i,2j\alpha)$、$(i+1/2,(2j+1)\alpha)$，$0\le i\le m$ 或 $0\le i<m$。下列各对表示在参考位置上加的实际 $(x,y)$ 位移。只列左半，右半按实际 $x\mapsto\ell-x$ 反射。

* $A_j$ 在 $i\le r_j+1$ 用 $(0,p_j)$，$i\ge b_j$ 用 $(-d,H_0)$。中间 $i=b_j-N+l,\ 1\le l<N$，用 $(-ld/N,H_0-2d)$（$l$ 奇）或 $(-ld/N,p_j)$（$l$ 偶）。
* $S_j$ 在 $i\le r_j$ 用 $(-u_j,p_j+\beta_j)$，其余用 $(-d,H_0)$。

长排在 $N$ 次变高处水平间距 $1-d/N$，由 (2) 严格分开，其他横步全长一。短排在 $r_j\to r_j+1$ 有倾斜横接触，水平跨度 $1-d+u_j=\sqrt{1-w_j^2}$，其他横步全水平接触。

下长排到短排的低接低边水平跨度至少 $1/2-u_j$，竖向正好 $\alpha+\beta_j$。长排孤立高点的两上邻都是高点，有 $2d$ 竖余量足以付横移差 $d$。中央高台的上邻同位移。短排高点的两个上邻必在 $A_{j+1}$ 中央高台，这是 $b_{j+1}=r_j+1$ 的作用。短排低点接上长排任一低点时，横移差模至多 $u_j$，因 $d\le2u_j$。全部低到高边有 $\Omega(g)$ 竖余量。其他点对的参考距至少 $\sqrt3$。因此整带可行，恰有长排两端触左右墙。

## 2. 平衡

令 $c_j=(1/2-u_j)/(\alpha+\beta_j),\ c_*=1/\sqrt3$，它们分别是受力低、高斜边的水平比竖直分力。每半从 $T_0=1/2$ 开始，令
$$
   t_j=w_j/\sqrt{1-w_j^2},\qquad
   R_j=\frac{2c_jt_j T_j}{1+c_jt_j},\qquad T_{j+1}=T_j-R_j,\qquad
   Q_j=c_j(2T_j-R_j)=R_j/t_j.                                    \tag{3}
$$
$R_j=O(g)$，且 $T_L\ge.4$，例如 $R_j\le 2ag$ 对充分大 $m$ 成立。

一条竖分力为 $r$ 的路在有向上行边 $e$ 上传递压力向量 $r e/e_y$。流向右上的力有正横分力。每半底端在 $A_{0,r_j}$ 输入纯竖力 $R_j$，在 $A_{0,1}$ 输入 $T_L$，各在顶端出路点取走相同纯竖力。右半取镜像。以下用第二下标表示列。

1. 未转换的竖分力在固定列 $i$ 沿 $A_{h,i}\to S_{h,i}\to A_{h+1,i}$ 锯齿上行。$T_L$ 一直如此。列 $i=r_j$ 的流到 $S_{j,r_j}$ 后沿倾斜横接触到 $S_{j,r_j+1}$，继而到 $A_{j+1,r_j+2}$。
2. 转换后固定 $k=r_j+2$，沿 $A_{h,k}\to S_{h,k-1}\to A_{h+1,k}$ 上行。上述接触均由 §1 的坐标取等，特别是转换以前的低流总能在所需长排找到横移为零的列。
3. 长排从左墙送入水平力，恰好付清所有低路的水平需求。每条低路需支付 $(c_{h-1}+c_h)$ 乘它的流量，首末缺失项取零。低路最后一列后水平力为零，故不需越过任何断开的横步。转换后的高路在中央高台释放水平力，每条为 $2c_*$ 乘其流量（顶排为 $c_*$ 倍）。这些力向右传至对称轴。
4. 短排从左以零水平力开始。每条继续的低流释放 $2c_j$ 倍，转换的低流在进倾斜步前释放 $c_j$ 倍。所以该步的横分力正是 $Q_j$，与 (3) 及竖分力 $R_j$ 相符。离开该步时支出 $c_*R_j$，其后还需支付 $2c_*(1/2-T_j)$。中央剩力非负，因为 $T_j\ge.4,\ c_j=c_*+O(g^2),\ R_j=O(g)$。

两半传至中央的水平力匹配。这逐点给出非负平衡，无其他体力。每面墙总反力
$$
                    B=\sum_j c_j(T_j+T_{j+1})=\sum_j Q_j .
$$
长排的最小横分力全为零，短排无墙，所列水平力不含整排贯穿项。

## 3. 功和反向检查

按 [ForwardWork](ForwardWork.md) 取竖直端部增高 $A$，横步功 $\mathcal H$ 和斜段净增高 $\mathcal R$，即高度使用物理位移除以 $g$ 的数值。端部输入输出按 §2。逐格得
$$
 \begin{split}
    A&=2\big(T_L p_L+\sum_j R_j H_0\big)/g
          =\mathcal H+\mathcal R,\\
    \mathcal H&=2\sum_j R_j w_j/g,\qquad
    \mathcal R=2\sum_j(2T_j-R_j)\beta_j/g .
 \end{split}                                                     \tag{4}
$$
低路走第一斜步总流 $T_j$，第二斜步总流 $T_j-R_j$，高路的斜增高为零。令下标 $j$ 表示和式的第 $j$ 项，则
$$
 \frac{\mathcal H_j}{EgQ_j}=\frac{2 w_j^2}{Eg^2\sqrt{1-w_j^2}},
 \qquad
 \frac{\mathcal R_j}{EgQ_j}=\frac{2\beta_j}{Eg^2 c_j}
      =\frac12-\frac{w_j^2}{Eg^2}+O(g^2).                         \tag{5}
$$
因而 $EgB=\Theta(1)$，$\mathcal R$ 也有正下界，$2A=EgB+\mathcal H+O(g^2)$，且
$$
     \liminf EgB/A\ge (1/2+a^2/E)^{-1}.
$$
对任意 $\epsilon>0$，先取 $N$ 大、$a^2=3E/(4N)$，再取固定小 $\lambda$，即可使比值下极限大于 $2-\epsilon$。这里不要求缩短带时功仍一致非零。

这给出有非零斜功的二维接触例子。低区的确是连续爬升的。在 $t=j/m$ 上 $p_j/g$ 一致趋向 $P$，其中
$$
      P(0)=0,\qquad P'=\frac{2G}{\sqrt3}
                       \left(\frac E4-\frac{(a-P)^2}2\right).
$$
由 (1) 的一致 Taylor 展开，这是步长 $1/m$ 的 Euler 格式加 $o(1/m)$ 的单步误差，右端在所用区间 Lipschitz。垂直的未转换路沿慢于晶向的曲线读取此增高。

故**只**在两截口之间检查真实接触、端部竖荷载和非负平衡，系数二没有一致改进。两端延拓到全方形、体力及最优性都没有得到。长排的孤立高点甚至可以有自由度。[ZigzagSwap](ZigzagSwap.md) 检查比单点松动强得多的整体得分排除。这里的 $A$ 不是连续得分下降，本例也不能作为九窗连续下降的实例。
