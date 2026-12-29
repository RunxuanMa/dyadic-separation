# 在换接触的得分比较中扣去左右贯穿流

取两个不同间距上的点集。将后一组点代入前一组的实际平衡时，可以扣去由左墙到右墙的**所有纯接触路径的水平分量**。这样即使在第一深窗中 $B_x/B_y$ 为 $m$ 阶，边长差的系数也只用上墙力加体力。代价中仍包含受力边在另一点集中的部分投影变化。特别地，即使一条斜边始终是接触，扣除后它也可以产生费用。

## 1. 物理点集上的分流

取 $g>0,\ \ell(E)=m-Eg^2/2>0$，使用物理坐标 $X_i\in[0,\ell(E)]^2$，接触步长一。记 $S$ 为物理无序对距离和。记墙外法向为 $\nu$，对右、上墙有 $c_\nu(L)=L$，左、下墙有 $c_\nu(L)=0$。在点集 $X$ 上取非负平衡
$$
       f_i+\sum_j l_{ij}(X_i-X_j)=\sum_\nu b_{i\nu}\nu .
$$
只在实际接触和贴墙上给荷载。$B_x,B_y$ 是右、上反力，$F=\sum_i|f_i|,\ B=B_x+B_y$。以下力的尺度可任取，应用于得分梯度时将指定归一化。

在每条接触 $e=ij$ 上选 $d_e=X_j-X_i$ 使 $d_{e,x}\ge0$，写 $D_e Z=Z_j-Z_i$，$q_e=l_e d_{e,x}$。取一批从左向右、只走 $d_{e,x}>0$ 接触的左右墙贯穿路，给它们非负流量，合计 $Q$。令每边、墙端用掉的流量分别为 $q^*_e,b^*_{i\nu}$，要求不超过 $q_e,b_{i\nu}$，上下墙 $b^*=0$。这样的选择满足
$$
 \sum_e q_e^* D_e v_x=\sum_{i,\nu} b^*_{i\nu}\nu\cdot v_i
                       \quad\text{对所有向量组 }v .               \tag{1}
$$
从一条路的两端相减即可。

**引理 1**　可以取到
$$
                    B_x-F\le Q\le B_x .                          \tag{2}
$$
可以先扣除任一允许的左右墙路流，再把它补到 (2)。例如可先扣除 [IntegerPaths](IntegerPaths.md) 的全部整链最小流。

**证明。** 剩余边仍按 $x$ 严格增加定向，竖边没有横流。每点的流量差由 $f_{i,x}$ 及余下的左右墙力补足。按有向无环图分流。到达右墙的余流中，起点不在左墙的部分至多 $\sum_i|f_{i,x}|\le F$。先取的路和其余左右贯穿路一起即满足 (2)。特别在 $B_y+F=1$ 时有 $0\le B-Q\le1$。$\square$

## 2. 同时测试许多构型

令 $Y$ 是一个有限分布中的有标号物理点集，边长 $\ell(E_Y)$，只要求在相应方形内。无论是否有分离，均可在下式使用。置
$$
 Z=\mathbb E Y,\quad \bar E=\mathbb E E_Y,\quad v=Z-X,\qquad
          L_{i\nu}=c_\nu(\ell(\bar E))-\nu\cdot Z_i\ge0 .
$$
这里计算的是位置的平均。$Z$ 通常没有原来的分离下界。选取每条接触上的任意比例 $0\le\theta_e\le1$，定义
$$
 \begin{split}
 R_e&=(q_e-q_e^*,\ (1-\theta_e)l_e d_{e,y}),\\
 P_X(Z)&=\frac2g\sum_e \theta_e l_e d_{e,y}(d_{e,y}-D_e Z_y),\\
 A_X(Z)&=\frac2g\left[\sum_e (R_e\cdot D_e v)_+
                      +\sum_{i,\nu}(b_{i\nu}-b^*_{i\nu})L_{i\nu}\right],
       \qquad U_X(Z)=-\frac2g\sum_i f_i\cdot v_i .
 \end{split}                                                       \tag{3}
$$
正部在取构型平均**之后**计算。既可逐边取正部，也可把任意分组中 $R_e\cdot D_e v$ 的和取正部以减小费用。下文默认逐边计算。

**定理 2**　对于每一组这样的数据，
$$
 \boxed{\qquad
            P_X(Z)+U_X(Z)-A_X(Z)\le g(B-Q)(\bar E-E).
           \qquad}                                                \tag{4}
$$
若用 $R_e\cdot D_e v$ 代替正部则恒为等式。

**证明。** 原平衡用 $v$ 测试，再扣除 (1)，得
$$
 \begin{split}
 \sum_e(l_e d_e-q_e^*(1,0))\cdot D_e v+\sum_i f_i\cdot v_i
   &=\sum_{i,\nu}(b_{i\nu}-b^*_{i\nu})\nu\cdot v_i\\
   &=-\frac{g^2}2(B-Q)(\bar E-E)
                            -\sum_{i,\nu}(b_{i\nu}-b^*_{i\nu})L_{i\nu}.
 \end{split}
$$
最后一步用 $X$ 的贴墙等式和 $\ell$ 的仿射性。左端第一项为 $\sum_e R_e\cdot D_e v-g P_X(Z)/2$。整理并把余向量投影换成正部即得 (4)。$\square$

### 可读出的增高

沿实际竖力路径取从低到高的方向，令 $h_e=|d_{e,y}|/g$，$h_e(Z)$ 为 $Z$ 中两端沿这个**原方向**的有符号增高除以 $g$。一条竖力路径可以任意分解，体力端点也包括在内。以 $\mathfrak p$ 表示各路径按竖流量计的测度。由定义
$$
       P_X(Z)=2\int\sum_{e\in\pi}\theta_e(h_e-h_e(Z))
                                                 \,d\mathfrak p . \tag{5}
$$
不需要 $Z$ 的接触或高度次序和 $X$ 一致。给任一部分路径及其中任意步作记号时，取 $\theta_e$ 为该边上所计流量与全部竖流量之比。零竖流边可取零。这样 (5) 只计算被标记的步。其余力相应留在 $R_e$ 中。

在 [RowRelay](RowRelay.md) 的整链 $P$ 上也可取 $\theta_e=r_P/l_e$，$l_e=0$ 时取零。分离保证不同整链没有公共边。用向右的有符号数组 $H_P(X)=(D_e X_y/g)_{e\in P}$，在 $Z$ 上用同一标号，则该链贡献
$$
   2g r_P\langle H_P(X),H_P(X)-H_P(Z)\rangle .                     \tag{6}
$$
当只计超出固定截断 $W B_y$ 的最小流时，用 $(r_P-W B_y)_+$ 代替 $r_P$。即使选定的链在 $Z$ 中断开了，(6) 仍是原式，水平荷载的剩余费用必须在 (3) 另计。

## 3. 得分的用法

设 $\chi>0,\ f_i=\chi\nabla_i S(X)/n^2$，$z(X)=-S(X)/(mn)$。由凸性，
$$
                 U_X(Z)\ge\frac{2m\chi}{gn}
                                [\,\mathbb E z(Y)-z(X)\,].        \tag{7}
$$
因此取上下两个得分水平的平均且 $\mathbb E z(Y)=z(X)$ 时，(4) 可以直接删去 $U_X$。也可以保留它来计算实际的凸性余量。有体力时不能在现有受力图上擅自指定 $\chi=0$。

取 $B_y+F=1$，并用 (2)。当第一深窗的高压估计给出 $B_x\asymp m B_y,\ B_y=1-o(1)$ 时，原平衡式所给的边长差系数 $gB$ 为常数量级，(4) 的 $g(B-Q)$ 至多 $g$。比较的代价也同时变了。比如一条斜接触 $d=(1/2,\sqrt3/2)$ 完全付出横流且 $\theta=0$，若改为角度稍大的单位步，$d\cdot(D_eY-d)<0$，但 $R_e\cdot(D_eY-d)>0$。不能继续只按变成非接触的步计算费用。下篇 [ScoreScales](ScoreScales.md) 将 (4) 在整个开窗积分。
