# 负横移出口不能直接用两条斜链支住

[ChannelSquare](ChannelSquare.md) 用得分比较排除有一定宽度的平移块。下面的几何检验没有那个宽度门槛，不需要最优性或平衡。末节再加上平衡，给出截力下界。

## 1. 只需有一边伸进完整排

用最小间距一的物理尺度。参考步为
$$
 R=(1/2,\alpha),\qquad L=(-1/2,\alpha),\qquad e=(1,0),
 \qquad s=\sqrt3,\quad\alpha=s/2 .
$$
本页 $R,L$ 表示上行格步。实际位置等于参考位置加 $gW$，$W=(su,v)$，$g\asymp 1/m$。取 $P=v+u,\ Q=v-u$。长排指带有竖墙整格标号的排。所有点距至少一。

取格点 $Z$，从它向右下走 $M$ 步到 $B$，反过来即从 $B$ 走 $L^M$ 到 $Z$。设 $M\asymp m$。要求以下范围都在完整、有统一位移界的区域。

1. 这条斜段及其一个固定宏观邻域完好。$B$ 在**整排贯通两墙**的开带内，带有固定宏观余量。横向两墙的参考间距 $m$，实际间距 $m+O(g^2)$。
2. $Z$ 附近一块固定宏观小矩形能沿各长排向左一直连到近墙，也有统一位移界。允许在反射后的右翼使用。

这些都是局部假设。例如第一深窗在 $w=0$、距近墙 $0<x<1/2-\max_K(|x-1/2|+|w|)$ 的出口，可将右下斜线延至 $w<-D$ 一小段，满足以上条件。这里 $x,w$ 用 [ChannelSquare §1](ChannelSquare.md) 的单位方形坐标。接触链是否真的存在另行检验。

对每个上行参考斜步 $f$，置
$$
              d_f=\frac{|f+g\Delta W|^2-1}{2\alpha g}\ge0 .
$$
真实接触给 $d_f=0$。取 $8\le k\le c m$，$c$ 充分小。记两条段的总余量
$$
    E_b=\sum_{B\ \to Z}d_L,\qquad
    E_t(k)=\sum_{j=0}^{k-1}d_R(Z+jR).
$$
上段不需要进入整排。也不要求它上面的任何点受力。

**定理 1。** 常数只依赖上述固定区域、位移界及尺度界，有
$$
 \boxed{\quad 2(-u_Z)_+\le E_b+E_t(k)+C(1/k+k/m).\quad}            \tag{1}
$$
上下互换也成立。特别地，若 $u_Z\le-\delta<0$，下面的斜链一直接触到完整带，上面就不可能有长度趋于无穷的连续右上接触。更定量地，对充分大的固定 $k=k(\delta)$ 和充分大的 $m$，这 $k$ 步中至少一步的真实长度超过一达 $c_\delta g$。该结论只用 $E_b=o(1)$ 也成立。若两侧都是接触且各有足够的长度用 $k=\lfloor\sqrt m\rfloor$，得到 $(-u_Z)_+=O(m^{-1/2})$。

## 2. 把转折改在另一排

上行斜步的精确恒等式是
$$
   \Delta P\ (R)\quad\text{或}\quad \Delta Q\ (L)
       =d_f-\frac{g}{2\alpha}|\Delta W|^2.                        \tag{2}
$$
在完好的固定矩形和固定斜带上，
$\sum|\Delta W|^2\le Cm$，由 [BoundarySquares (1)](../bulk-jumps/proofs/BoundarySquares.md) 对物理位移 $gW$ 应用后除以 $g^2$。近墙长排从左端出发，$u_{\rm left}\ge-O(g)$，每步负增量至多 $g|\Delta W|^2/(2s)$。故在第 1 节第二块中
$$
  \sum_{\rm 长排}\max_{\rm 本排}(-u)_+\le C.
$$
下方完整带上对长排从另一端反向使用，还有
$$
                  \sum_{\rm 长排}\max_{\rm 本排}|u|\le C.         \tag{3}
$$
取稍大的规则矩形即可计入所需的整段，有限块覆盖只改常数。若 $Z$ 在长排，以下不用短排估计。

取整数 $i,j$，$k\le i\le2k,\ k/2\le j\le k$。先设 $Z$ 是长排点。让 $B+iL$ 在长排，$j$ 为偶数。从 $B$ 走
$$
                   L^i\,R^j\,L^{M-i}
$$
到 $Z_j=Z+jR$。中间的两个转点 $I=B+iL,\ J=I+jR$ 都在完整带的长排。到达点 $Z_j$ 也在长排。途经的 $L$ 长段只在原段右侧很近处，取 $c$ 小可保完好。临时用 $D_{ij}$ 记绕路各步 $g|\Delta W|^2/(2\alpha)$ 之和。由 (2) 沿路相加，
$$
                 Q(Z_j)\ge Q(B)+2u(I)-2u(J)-D_{ij}.               \tag{4}
$$
对两个允许的整数集合独立均匀平均。它们各有 $\gtrsim k$ 个元素。前两段长度至多 $3k$，费用 $O(k/m)$。最后一段随 $j$ 取相互不同的平行格线，按总平方界得平均费用 $O(1/k)$，即使它们的长度与 $m$ 同阶。由 (3)，$|u(I)|,|u(J)|,(-u(Z_j))_+$ 的均值均为 $O(1/k)$，其中 $J$ 可先固定 $j$ 再平均 $i$。所以
$$
         \mathbb E\,P(Z_j)\ge Q(B)-C(1/k+k/m).                    \tag{5}
$$

若 $Z$ 是短排点，改取 $j$ 奇数，仍取 $I$ 在长排，则 $J$ 在短排。只在完整带对 $J$ 用 [VerticalWork (4)](../bulk-jumps/proofs/VerticalWork.md) 的短排估计 $\sum\max |u|\le C$，如 [EmptyColumns §2](../bulk-jumps/proofs/EmptyColumns.md) 在完整带内的用法。它是定位几何估计，不用该文的平衡假设。两邻长排及其端柱都在带内。于是 (5) 不变。应用于三排模型中排时无需此段。

原格路用 (2) 的另一方向，
$$
                    Q(Z)\le Q(B)+E_b,\qquad
                    P(Z_j)\le P(Z)+E_t(k).
$$
与 (5) 合并即得 (1)。若要读一步的几何缝隙，对固定 $k$ 先使 $C/k<\delta/2$，再令 $m$ 充分大，$E_t(k)$ 至少为一个固定正数。用 $|f+g\Delta W|+1=2+O(g)$ 换算。$\square$

## 3. 应用到中排的出口

对 [ChannelForce (1)](https://github.com/RunxuanMa/dyadic-separation/blob/62978dba5df68d51938fcd3c8eda972608613be0/papers/bulk-jumps/proofs/ChannelForce.md) 中排取 $N/m\to l>0$，$h/g\to r>0$，$\epsilon=\lim Nh$ 固定正。令 $S=1+\epsilon/s$。则在第 $N$ 步
$$
                 u_{M_N}\to -\frac r2(1-S^{-1})<0 .               \tag{6}
$$
沿同一排向右继续走任何数目的真实水平接触，$u$ 都不会增加，由横步版本的 (2) 直接得出。因而若在某一处交给两条右斜链，该处仍满足 (6) 的负上界。只要出口和斜线有第 1 节的固定余量，(1) 就适用。即使把卸力点从第 $N$ 步挪到更靠里的某一格，也不能一路直通两片完整带。这里没有规定卸力一定发生在一个点。

对恰好擦过孔的斜线，没有绕路所需的固定缓冲。若先分给其他横排、斜段频繁转弯或通过多个点合力接走，(1) 逐条检验满足其假设的地方。不能把力测度在一条线上有质量直接当成一条从头到尾的实际接触链。

## 4. 不要求直斜链时，整翼还得接住多少力

回到 [ChannelSquare §1](ChannelSquare.md) 的归一化实际平衡。下面这项计算不需要得分比较 (1)。用 $\Lambda$ 表示中央截面的竖向力，$c(x)$ 是该水平线在 $x$ 处的全体水平线荷载密度，$a=1/2-\max_K(|x-1/2|+|w|)$。由 [StarTrace (2)](../bulk-jumps/proofs/StarTrace.md) 和 [WingTraces §2](../bulk-jumps/proofs/WingTraces.md)，
$$
          |Dc|\le\Lambda/\alpha,\qquad c=0\quad(a<x<a+\eta)
$$
其中 $\eta>0$ 可取充分小。若 $l>a$ 则该通道本身已矛盾。若 $l\le a$，承载 (6) 的正量中排按 ChannelForce 的荷载乘 $b>0$ 保留，允许再有其他非负份。于是
$$
 \begin{split}
 \Lambda((0,l))&\ge b\epsilon(1+\epsilon/(2s))=\alpha b(S^2-1),\\
 \Lambda([l,a])&\ge\alpha c(l-)\ge\alpha b S^2,\\
 \Lambda([0,a])&\ge\alpha b(2S^2-1).
 \end{split}                                                       \tag{7}
$$
第一行可用中排两侧的实际排隙极限，或对指定中排荷载精确等于模型时用 [WallSaturation (4)](../bulk-jumps/proofs/WallSaturation.md)。第二行将截力原子计入右段。两翼有这种通道时，最后一行的两笔下界相加至多为一。若只知某一路在第 $N$ 步仍有横力而没有前段的竖力或增长资料，则保留第二行即可。通道可以同比缩小，不能把局部例子中方便选取的 $b=1$ 固定为全局数值。

另有一个关于位置的必要条件。令
$$
               Y(x)=s\int(-z)_+\,d\gamma_x(z),\qquad K=4B G/s ,
$$
其中 $B>0$ 是整段稍大紧块的位移界。宏观两侧的横移均非负，故可在 [SideChords (1)](../bulk-jumps/proofs/SideChords.md) 第二式单独取阈值零，得到 $(DY)_{\rm na}\ge-KY\,dx$。[StarMarks (2)](../bulk-jumps/proofs/StarMarks.md) 给 $|DY|\le16B\Lambda$。对 $e^{K(x-l)}Y$ 从 $l-$ 积分到 $a+$，连续部分不能下降，而 $Y(a+)=0$，故
$$
 \boxed{\quad
 \sum_{l\le x\le a} e^{K(x-l)}\Lambda\{x\}
             \ge\frac{Y(l-)}{16B}\ge
               \frac{s b r\, S(S-1)}{32B}>0 .\quad}               \tag{8}
$$
这一步只需中排在左极限中有给定的负标记和荷载。即使竖力散布在密集的零长度集合上，只要每一点的质量都为零，仍无法消掉这个负标记。具体地，中央截面至少有一个位置，在宏观宽度趋零的竖列中接走不趋零的竖力。若有许多原子，(8) 是加权总和的下界，未指定其中最大的一个有多大。
