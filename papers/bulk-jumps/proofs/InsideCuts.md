# 孔尖内截力必须超出局部体力尺度

对 [InnerGate](InnerGate.md) 的小上墙力情形，取截力**上界**的矩形和传功**下界**的矩形可以不同。这样能在面积小到使得分梯度单独不足的矩形上，仍然得到同阶的竖力下界。本篇不把较大矩形中进入较小矩形的内力当作小量。

## 1. 两个尺度

沿用 InnerGate §1 的全部参数及假设，尤其是 $X=B_x+F,\ Y=B_y+F,\ P_*=X/m^2$，
$$
                 M\le C m^{.889}P_*,\qquad
                 Y\le C m^{.945}P_*,\qquad P_*>0 .
$$
$M=m^2\max|f_i|$，$F=\sum|f_i|$。令 $L=\log(2m),\ l=\log(2L)$，$T_*=\sqrt{m/(Ll)}P_*$。以单位方形的 $\xi=x-1/2,\ w=(y-1/2)/\sqrt3$ 计位置，$D$ 是当前孔的半高。沿用 InnerGate 的小常数 $c_*$，
$$
 A=m^{-.127},\qquad b=A\,2^{-\lfloor .009\log_2 m\rfloor},
 \qquad \rho(a)=c_* a^2/4 .
$$
则 $m^{-.136}\le b<2m^{-.136}$。记 $Z(a)$ 为在 $||w|-D|\le4\rho(a)$ 内、$|\xi|\le4a$ 横段的实际竖力上确界，取两尖较大者。

**定理 1**　在上述全部平衡上，
$$
   \boxed{\quad c T_* \le Z(b)\le Z(A)\le C L m^{.508}P_*,
       \qquad M b^3=o(T_*).\quad}                                  \tag{1}
$$
[OrderedPower (1)](OrderedPower.md) 的全部前缀配给也可以只用 $\rho(b)$ 内的链和相应 $G_{\chi_b}^V$。特别是两组之外最小横流的总和只有 $O(m^{-1/10000}X)$。这一断言仍允许带内障碍伸出横截段。

## 2. 向内继续分层

对 $a\ge A$ 不改 InnerGate 的估计。在原第一组逐次对半缩小 $a$，直至 $b$，高度按 $\rho(a)$ 成组，截断乘 $\chi_a$ 或 $\chi_a-\chi_{a/2}$。旧层中需在更内各组的并上估计的项取原子族，或按新分组分别估计。分组处切断的 $O(L)$ 对均可按 [SinglePort (1)](SinglePort.md) 的整口费处理。新各组内的好层仍作整宽比较。对 $a>b$ 且 $a\le A$ 的组，离孔余量 $\gtrsim a^2$，各付 $C M L/m$。最内组的体力项为 $C M (H_*b^3+L/m)$，$H_*=m^{-4/7}L^{1/7}$，按 [ShellPressure §3](ShellPressure.md)。这里 $m b^2\to\infty$ 且 $mH_*^2=o(b)$。

只核查新增中间尺度 $a=m^{-z},\ .127\le z\le.136$。InnerGate (6) 的工作横宽参数取 $a$ 本身，故 $w_0=z,\ u=0$。每环只需常数个块，物理宽 $8U$，$U=c_1ma$，排数上界 $R=Cma^2\le U/10$。在高组靠高度、低组靠与中轴的横距，块及缓冲均有 $c a^2$ 余量。按 InnerGate §3，几何数据仍服从该文 (8)。特别是
$$
       6z+2\kappa<1,\quad 5z<1,\quad
       7z<1,\qquad\kappa=10^{-6}.
$$
它们分别保证 $B_j^2=o(R)$、$(mQ_j)^{2/3}=o(U)$ 及 $H_*^2=O(U\sigma)$。其余条件 $UA_j\gtrsim1,\ \sigma B_j=O(A_j^2),\ Q_j=o(1)$ 也不变，$A_j$ 此处指块位移上界 $C m^{-1+4z}$。

**截力改动。** 各块的实际截力加局部体力统一用
$$
                        Z'\le C L m^{.508} P_* .                 \tag{2}
$$
直接用 $A$ 尺度的 [SinglePort (3)](SinglePort.md)，其两个半径均取 $A$，横宽和上侧高度可取固定倍，底边只需到尖下 $O(1/m)$。局部体力为 $O(M a^3)$，而 $.889-3\cdot.127=.508$。这一步没有在更小尺度使用 $a^{-4}$。

## 3. 端口求和

按 InnerGate §4 的分层段，短层门槛改用 $m^t,\ t=.081$。高组全部用 ColumnCollapse 和 SparseGaps。低组只在工作区及缓冲都干净且 $h\le m^t$ 时用 SignedShort，其余同高组。短层高度和 $\le C m^{(1+t)/2}\sqrt L$，长层数 $\le C m^{(1-t)/2}\sqrt L$，由 InnerGate (4)。再计 $O(m^{2z+\kappa})$ 个遇盘层仍可用后者，高组的计数也不超过它。短层体力用 ReverseHeights (1)。其斜步截断费用中
$$
                   -1+4z+(1+t)/2-1+z\le-4/7 ,
$$
足以并入振幅项。

把 (2) 的 $k=.508$ 代入 InnerGate (9)、(11)、(13)、(15)。相对于 $P_*$，去掉对数及 $3\kappa$，根号两项的平方指数为
$$
                    -1+4z-.055+k,\quad -1+7z-.055.
$$
其余指数有下列上界清单
$$
 \begin{gathered}
  -4/7+k,\quad -1+3z+t+k,\quad -1-2z+k,\quad
                  -2+9z+(1+t)/2-.055,\\
  -1+3z+k,\quad -4/3+16z/3+k,\quad
                   -8/9+8z/9+5(1-t)/18+k .
 \end{gathered}
$$
其中 $A_0$ 项用 $\max(-4/7,-1+3z)=-4/7$。所有项均 $\le-.003$，见[有理数证书](../certificates/inside_cuts.py)。故全部新段费用仍为 $O(m^{-1/10000}P_*)$，允许任意子族。旧段在这个误差内已由 OrderedPower §2 核对。

最终只余 $b$ 内的未丢弃坏层。照 OrderedPower §§2–3 得配给，因 $Z(b)\le Z(A)$，其单项界仍成立。对全部这些层中 $G_{\chi_b}^V>0$ 的一批，合计 $\ge cP_*$，按 [SignedPorts (1)](SignedPorts.md) 和 [InnerGate (17)](InnerGate.md)，得到
$$
        cP_*\le C\left[\sqrt{\frac{Ll}{m}}\,(Z(b)+H_*Y)
                 +Z(b)/m+ H_* M b^3\right].
$$
这里 $\sqrt{Ll/m}\ H_*Y=o(P_*)$，且 $M b^3\lesssim m^{.481}P_*=o(T_*)$。即得 (1)。$\square$

**含义。** 由分离，即使取固定倍扩大的小矩形，全部真实体力绝对值之和也只有 $O(Mb^3)$。横截力大于这项并不违反平衡，因为还可以从两侧或下方送入力。
