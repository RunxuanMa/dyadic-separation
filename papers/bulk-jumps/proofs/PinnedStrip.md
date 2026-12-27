# 整数边长处的精确贴墙带

在[外部比较](BulkComparison.md)给出的 $o(1/m)$ 位移和[尾段功](SlitWork.md)给出的竖力上界之上，下面把一整个固定比例的墙带**精确**还原为三角格。证明并不假设零温极限中的接触在有限构型里仍是接触。它先用分离，再用实际接触的力学平衡。

## 1. 局部命题

设物理方形边长为整数 $m\to\infty$，分离至少为一。在底墙起的 $0\le j\le h_*m$ 排有完整标号、无其他点，其中 $h_*>0$ 固定，$\alpha=\sqrt3/2,\ s=2\alpha$，
$$
    P_{ij}=(i/2,\alpha j),\qquad X_{ij}=P_{ij}+Z_{ij},\qquad
            Z=(u,v),\qquad \sup|Z|=o(1/m).                         \tag{1}
$$
$0\le i\le2m$，$i+j$ 取任意固定奇偶性。偶数 $i$ 的排称为长排，另一种称为短排。以下只使用有固定缓冲的内带和底墙。

用 [VerticalWork 第 1 节](VerticalWork.md) 的平衡记号，假定有非负接触荷载及墙反力，体力 $f_p$ 满足
$$
  B_y+\sum_p |f_p|\le C,\qquad
  f_p=m^{-2}(b_p,-d_p),\qquad
  0<c\le d_p\le C,\qquad |b_p|\le \lambda d_p,\qquad
                   1<\lambda<2/s.                                 \tag{2}
$$
第一个界计整个方形，其余条件只在所取墙带内要求。再假定 $d_p/d_q=1+o(1)$ 对墙带中任意格近邻一致成立。

**定理 1**　存在固定 $h_0>0$，当 $m$ 充分大时，$0\le j\le h_0m$ 的所有 $Z_{ij}$ 都为零。底排允许是短排。顶墙可反射后使用。

## 2. 位移的单边传播

用 $P$ 中最近邻称呼格边，无须接触。取从底墙直到某一长排为止的整段，含终排。终排上面再留至少两排的已知缓冲。段中按从下到上的次序编号长排 $0,1,\ldots,H$。若最底是短排，长排 0 仍指第一个长排。令
$$
   M_H=\max_{\rm segment}|Z|,\qquad
   E_H=\sum_{\rm internal\ grid\ edges}|\Delta Z|^2 .
$$
下文常数与段长无关。取 $H\ge1$，第 3 节起另要求 $H$ 至少为某个固定常数。

**长排的水平位移。** 沿向右的格边，分离给 $\Delta u\ge-|\Delta Z|^2/2$。长排两端 $u_{\rm left}\ge0,\ u_{\rm right}\le0$，故
$$
  \max_{\rm long\ row\ }|u|\le B_r:=
                 \tfrac12\sum_{\rm row\ } |\Delta Z|^2,
             \qquad \sum_{r=0}^H B_r\le E_H/2 .                 \tag{3}
$$

**斜向传播。** 对相邻两长排记下排值为 $A_i$、上排值为 $B_i'$，中间短排为 $S_i$，水平坐标依次为 $i,i,i+1/2$。这些字母代表顶点，分量写成 $v(A_i)$ 等。向上格步的横向符号若为 $\varepsilon\in\{-1,1\}$，则
$$
       s\,\Delta v\ge-\varepsilon\Delta u-|\Delta Z|^2.            \tag{4}
$$
所以存在 $e_r\ge0$，取为 $C$ 乘两长排的 $B_r+B_{r+1}$ 加上同一处全部斜边的平方差和，使 $\sum e_r\le C E_H$，且有
$$
\begin{split}
 v(B_{i\pm1}')&\ge v(A_i)-e_r
                       &&\text{（凡目标存在）},\\
 v(S_i)&\ge \min(v(A_i),v(A_{i+1}))+|u(S_i)|/s-e_r,\\
 v(B'_{\iota(i)})&\ge v(S_i)+|u(S_i)|/s-e_r
                       &&\text{对某个 }\iota(i)\in\{i,i+1\}.
\end{split}                                                        \tag{5}
$$
第一式沿两步同号格向相加，短排的 $u$ 恰相消。其余两式各在两种方向中选有利的一个。若底排是短排，$v\ge0$，可直接用最后一式接到长排 0，额外费用同样在 $C E_H$ 内。每个选中后继的重数至多二。

由底墙逐排使用 (5)，在全段有
$$
     v\ge-C E_H,\qquad
     v(S_i)\ge |u(S_i)|/s-C E_H,\qquad
     v(B'_{\iota(i)})\ge2|u(S_i)|/s-C E_H .                         \tag{6}
$$
后两式只用于夹在两长排之间的短排。第一式对全部顶点成立，因每个长排顶点在上一长排有至少一个可用的同号两步前驱。首短排则有 $v(B'_{\iota(i)})\ge |u(S_i)|/s-C E_H$。

## 3. 体力的严格代价

以下不等式的左边是相对于理想标号的线性得分损失。选择 $\lambda<\lambda_1<2/s$，有
$$
   \sum_{\rm segment}(d_p v_p-b_p u_p)
                \ge c_1\sum_{\rm segment}|Z_p|-C m^2 E_H .        \tag{7}
$$
证明如下。置 $w_p=v_p+C_0 E_H\ge0$，$C_0$ 固定充分大，吸收 (6) 中的所有误差。对所有夹在两长排之间的短排一起用 (6)，给每个短排点计它本身和上方所选后继的一半。后继至多重二，邻点 $d$ 之比趋一，故
$$
       \sum d_p w_p\ge (2/s-o(1))
                       \sum_{\rm intermediate\ short} d_p |u_p| .
$$
因此只需用左边小于一的固定比例，就能支付这些短排上的 $\lambda_1 d_p |u_p|$。长排水平量总共至多 $(m+1) E_H$，由 (3)。

若底排是短排，另付该排的水平量。由 (5)，其每个点均有长排 0 中的后继，且沿长排间的同号两步，每次到相邻列，重复任意固定次数。各步的误差总和至多 $C E_H$。选择后继后在长排 0 与下一排长排之间的列号上来回交替，即从 $i$ 到相邻列再到 $i$，边界选向内的一步。于是对每个长排，出自底排的这些后继重数至多四，且 $w$ 至少为原点 $|u|/s$，只需把 $C_0$ 一次取大。用 $c\le d_p\le C$，前 $N$ 个长排给
$$
       \sum d_p w_p\ge c_2 N\sum_{\rm bottom\ short} d_p|u_p|
$$
其中 $c_2>0$ 不依赖 $N$。先固定 $N$ 足够大，取 $H\ge N$。这样只需上述剩余比例的一半即可多付底排的 $\lambda_1 d_p |u_p|$。留出的 $w$ 的正比例与 $\lambda_1-\lambda>0$ 一起控制总位移，恢复 $v$ 的费用为 $O(m^2E_H)$。证得 (7)。

## 4. 同一段上的功

穿过任意相邻两排之间横截线的斜接触荷载和有界。事实上平衡给所传竖力至多 $B_y+\sum|f_p|$，且这些接触的竖分量有固定正下界。对每排的水平接触，从左到右依次列出左墙反力、各边水平分力、右墙反力，缺边或缺墙写零。由水平平衡，相邻项差的绝对和至多本排体力与上下斜接触的荷载之和，故有界。若最小项为正，该排两端贴墙且每步接触。在整数宽度 $m$ 内只能是长排，$m$ 个单位步的总水平投影正好为 $m$，每步严格水平。此时可将整排各项都减去最小值，仍有非负平衡。在这些调整后，段内所有接触的荷载均有界。此论证也适用于最底排。

用 $Z_p$ 测试段内平衡。内部接触的方向 $d_{pq}=X_q-X_p$ 满足精确式 $d_{pq}\cdot(Z_q-Z_p)=|Z_q-Z_p|^2/2$。左、右、底墙处活跃法向分量为零。上口只有由长排向上的斜接触，以向外方向计，因 (3)、(6) 及竖分量为正，每条边有 $d_{pq}\cdot Z_p\ge-C E_H$。故
$$
 \begin{split}
   -\sum_{\rm segment} f_p\cdot Z_p
     &= \tfrac12\sum_{\rm internal\ contacts} l_{pq}|\Delta Z|^2
            -\sum_{\rm top\ cut}l_{pq}\,d_{pq}\cdot Z_p\le C E_H .
 \end{split}
$$
结合 (7) 得到两个估计中的第一个，
$$
         \sum_{\rm segment}|Z_p|\le C m^2 E_H,\qquad
                         E_H\le C m M_H^2.                         \tag{8}
$$
第二个由 [NoBubbles](NoBubbles.md) 中的行列式估计得到。具体地，在整段外补零，边界涉及 $O(m)$ 条格边，切边成本 $O(mM_H)$。分离使三向投影的负部和至多 $E_H/2+O(mM_H)$，正负和相等。三角形上线性插值的对称梯度积分受上述和的常数倍控制，梯度逐点为 $O(M_H)$。由 $\int|\nabla Z|^2\le2\int|\operatorname{sym}\nabla Z|^2$，
$$
                  E_H\le C M_H(E_H+mM_H).
$$
吸收即得。还总有 $E_H\le C M_H\sum |Z_p|$，每个点的度至多六。因此只要 $m^2M_H$ 足够小，(8) 的第一式就强制整段 $Z=0$。

## 5. 二次递推

取 $N\le h<H$。达到 $M_h$ 的顶点若在长排，由 (3)、(6)，该点的 $v\ge c M_h-C E_H$。若在短排，则由 (5)、(6)，在长排 $h$ 或更早处也有这样的点。由 (5) 第一式，它在往上第 $j$ 个长排上有至少 $(j+1)/2$ 个后继满足同一估计，调整绝对常数即可，这里 $0\le j\le H-h\le m/2$。确实可朝较远的一侧行走，取位移 $j,j-2,\ldots\ge0$，用往返两步补齐长度。路径费用沿各层相加至多 $C E_H$。于是
$$
      (H-h)^2 M_h\le C\sum_{\rm segment}|Z_p|+ C(H-h)^2 E_H .
$$
由 (8)，取 $z_H=m M_H$，
$$
                  z_h\le C\left(\frac m{H-h}\right)^2 z_H^2.     \tag{9}
$$

固定 $0<\beta<\min(h_*/8,1/8)$，令 $H_j=\lfloor\beta m(1+2^{-j})\rfloor$。取 $J=\lceil\log_2(4\log_2 m)\rceil$。直到 $j=J-1$，各差 $H_j-H_{j+1}\ge c_\beta m 2^{-j}$。于是 $z_{H_{j+1}}\le C_3 4^j z_{H_j}^2$。令 $a_j=C_3 4^{j+1} z_{H_j}$，则 $a_{j+1}\le a_j^2$。由 (1)，$a_0\le1/2$ 对充分大的 $m$ 成立，故 $a_J\le2^{-2^J}\le m^{-4}$。此时 $m^2 M_{H_J}\to0$，第 4 节末的吸收给出这一整段精确为零。可取 $h_0=\beta$。证毕。

## 6. 对全局最优者的应用

**推论 2**　取 [ContinuousTurns 定理 B](ContinuousTurns.md) 的参数，在 $t=1/m$ 每个闭约束全局最优者选取该文的轴序后，都有底墙和顶墙各一个固定比例的精确三角格带，充分大时统一成立。每个这样的构型都有水平贯通直排以及相应非负自应力。

事实上 [BulkComparison 定理 1](BulkComparison.md) 给完整匹配和 (1)。用单位坐标 $x_p=X_p/m$，取 $f_p=\nabla_p S(x)/n^2$。按[论文 II](../../polytopes/SeparationPolytopes.tex) 的切锥及极性，存在非负平衡。方向采用物理单位接触向量，无须把 $f_p$ 再缩放。由 $\sum|f_p|\le1$ 以及 [SlitWork 定理 1](SlitWork.md)，$B_y\le C$。沿任意收敛子列，$\nabla_p S/n$ 一致逼近 $\nabla V_{a_*}(x_p)$，用 [BoundaryStress 第 2 节](../../paths/BoundaryStress.md) 的截断力核证明即可。底边 $-\partial_y V_{a_*}$ 有正下界，且
$$
               |\partial_x V_{a_*}|\le-\partial_y V_{a_*}.
$$
后式由关于中心两轴和对角线的对称性与凸性得到，反射后在第一象限用交换两坐标的两点作梯度单调性比较。由连续性，在足够薄的固定下带内可用 (2) 的任意固定 $1<\lambda<2/s$。因 $m^2/n$ 在正紧区间，邻点比值也符合要求。顶墙先反射即可。固定紧参数带上一致性由反例子列紧性。逐点套用定理 1 即证。
