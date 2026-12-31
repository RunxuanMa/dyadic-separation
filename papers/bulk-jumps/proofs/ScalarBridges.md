# 多窗压力求和的一个标量反例

下面构造一个**值函数模型**。它可直接从任何有限点数的真实值函数出发，同时处理所有给定窗。它没有构造新的点集，不能据此断言真实问题无跳。它用于检查何种跨窗估计必须含有新的独立输入。

## 1. 保持窗端和任意有限采样

取 $n\ge5$，物理间距开窗 $(a_j,b_j)$ 的闭包两两不交，均在 $(0,T)$ 内。取任意正数 $\delta,A$，另指定任意有限多个采样间距。存在半代数函数 $\widehat F$，满足

1. 它在所有给定开窗内连续，仍全域严格递减，左连续，在有限个开段上解析、严格凸。除所取开窗内总长小于 $\delta$ 的一批开区间外，$\widehat F=F_n$。所有采样间距处闭值相同，且 $(a_j+,b_j)$ 的起始右迹和终止闭值不变。
2. $\widehat F\ge F_n$，且 $\widehat F(t)\le F_n(t-\delta)$ 若 $t\ge\delta$。两条补齐跳线的图在保持相同得分下的间距差至多 $\delta$。
3. 只在原真跳后的一小段插入新解析式。其上
$$
       \widehat p=-t\widehat F'(t)/n^2>A,\qquad
       \widehat F(t)=c+d/t,\quad d>0 .
$$
因此 $\ell\widehat F(1/\ell)$ 在新段上也严格凸。每个被抹去的跳点在模型中变成一个连续下折。各被抹去跳点处的左导数、未改动部分的所有正则压力不变。

**证明。** 所取开窗内的跳点有限。对每个跳点 $s$ 记 $d_s=F_n(s)-F_n(s+)>0$。取 $r=s+\varepsilon$ 在同一窗，$(s,r]$ 内无采样、无其他分割点，$F_n$ 在 $(s,r]$ 凸，且 $F_n(s+)-F_n(r)<d_s/2$。各段闭包互不交，总长度小于 $\delta$。在 $[s,r]$ 内用
$$
      \widehat F(t)=F_n(r)+\frac{s(r-t)}{t(r-s)}
                            \big(F_n(s)-F_n(r)\big) .              \tag{1}
$$
两端值准确。取 $r<3s/2$，由凸性对原右迹弧取弦，
$$
       F_n(t)-F_n(r)\le\frac{r-t}{r-s}(F_n(s+)-F_n(r))
                            \le\widehat F(t)-F_n(r),\quad s<t<r .
$$
导数为 $-sr(F_n(s)-F_n(r))/((r-s)t^2)$，可令整个新段压力大于任何预定有限值。原左导数有限，见 [FrontTrades §2](FrontTrades.md)，故可同时保证下折。还可令右端在接回原弧时斜率向上转，由凸性原弧在 $r$ 的左斜率绝对值至多 $(F_n(s+)-F_n(r))/(r-s)$。其余性质由单调性及图只在 $[s,r]$ 上同一得分范围内改变得到。$\square$

没有要求保留原跳点自己的右迹。若需要比较多组重叠的窗，可事先指定所有不许改的迹点，只在余下跳点作 (1)。若某个必须保留两迹的内点已有不同的两值，就已经知道该点真跳。

## 2. 同一批网格

现在取 [PowerLayers](PowerLayers.md) 的严格内窗，使用能量坐标。每个固定 $n$ 先选窗，允许 $\delta$ 任意快地趋于零。起点迹不变，故每个首单位都完整保留。可令新段上 $\widehat Z\ge A$（只指损失在首单位内），因为 $ng^2/(2\ell)$ 在各窗有正下界，有限多个窗可共同选择间距压力的下限。特别地，原来由 $\{p\le m^{1+\nu}\}$ 承担的连续损失不增加。

为同时检验壁力的标量关系，在新段取
$$
   \widehat B_y=\widehat p/(10m),\quad
   \widehat B_x=\widehat p+\widehat F/n^2-\widehat B_y,\quad
   \widehat B_{\rm path}=\widehat B_x .
$$
则 $\widehat p=\widehat B_x+\widehat B_y-\widehat F/n^2$，可要求 $\widehat B_y$ 超过任意给定门槛，
$$
           8m\widehat B_y\le \widehat B_{\rm path}
                    =\widehat B_x\le12m\widehat B_y .
$$
这适合 [EighthCut (2)](EighthCut.md) 的上界及 [ForcedFlow](ForcedFlow.md) 的整链比例**数值下界**。未改动处沿用旧读数。因而即使把密度一或逐点结论中对低反力部分的积分上界作为输入，也排除不了此模型。这里没有给出使这些数值成立的接触图、平衡或加载路径。

对该模型，每个给定窗都有 $\int\widehat Z=1$，
$$
       \sum_j\min(1,\widehat a_j^*)=r,\qquad
       \sum_j\min(1,\widehat M_j(\theta)/(1-\theta))=r
$$
由 [CommonLayers 定理 2](CommonLayers.md) 即得。所有窗可同时在除 $\sum_j h_j T_j$ 测度外的共同相对层上要求 $\widehat Z_j\ge T_j$。原有的不交性、网格数量、算术参数、缩窗宽度可求和性以及窗端损失在这一改动下完全不变。新的大压力没有从另一窗借取任何得分。

**所需信息。** 上述反例对 $\delta$ 没有下限。有限次对齐网格、取迹点外的有限差商、对已排除的小压力部分作更强的平均，均无法处理这种修改。须从真实构型排除连接段的实现，例如在 [OpenPatch](OpenPatch.md) 的反向最优者上构造正的同区余量，或用真实受力与接触方向限制高压段本身。
