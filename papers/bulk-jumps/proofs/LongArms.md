# 在远大于交叉区的尺度读原臂，建立六个外部截面

[ArmExtension](ArmExtension.md) 延长原力臂至交叉区半径的任意**固定**倍。本篇把平均读数放得更远，以便在同一截面两侧都能读到宏观迹。困难在原臂很窄，沿臂走过的距离与宽度之比可以趋于无穷。这里先固定读数距离，再缩小原臂的截取尺度。只用孔外内区。

## 1. 尺度和极限

取 [StarMarks](StarMarks.md) 的任意内点 $P$。以最靠近 $mP$ 的参考格点为原点，使用格距一坐标。对每个朝外单位晶向 $d$ 取横向 $x$，逆时针直角旋转得到法向，格排为 $y=\alpha j$。用 $W_i$ 表实际位移除以 $g$，写 $W$ 为宏观场。略去宏观自变量的原点 $P$。各格步满足
$$
                    d\cdot(W_{i+d}-W_i)\ge-Cg .                  \tag{1}
$$
取非负光滑单位质量函数 $\chi$，支撑紧含在 $(1,2)$ 内，记 $\chi_\eta(x)=\chi(x/\eta)/\eta$。选择尺度
$$
          R=\lfloor rm\rfloor,\qquad T=\eta m,\qquad
             1\ll R\ll T\ll m .
$$
顺序先在固定 $0<r\ll\eta$ 下取 $m\to\infty$，再取 $r\downarrow0$，最后 $\eta\downarrow0$。可取充分慢的对角序列，文中 $o(1)$ 均如此。沿第 $j$ 排设
$$
             Z_{d,j}=\frac1T\sum_{i\text{ 在此排}}\chi(x_i/T) W_i .
$$
权和为 $1+O(1/T)$。这个向量按真实格排计算，不按压力平均。

在 $d$ 方向按 [ArmExtension §1](ArmExtension.md) 在距离 $[R,1.1R]$ 处取好截线，通道 $|y|\le\delta R$，$\delta>0$ 固定充分小，记该口本向边的力 $l_j$，右端点 $i_j$。$d$ 向宏观线上的正、负法向迹记作 $W_d^\pm(x)$，在侧面读**完整向量**。令
$$
               V_d^\pm(\eta)=\int \chi_\eta(x) W_d^\pm(x)\,dx .
$$
迹由其余两个晶向的投影沿各自斜向单调而存在，见 [LinePower §1](LinePower.md)。本向分量 $d\cdot W_d^\pm(x)$ 沿 $x$ 非减，有单侧端值。没有要求另一分量有端值。

**定理 1。** 上述尺度可同时用于六臂，有
$$
        \boxed{\quad
        \sum_{|y_j|\le\delta R}l_j
              |d\cdot(Z_{d,j}-W_{i_j})|=o(1).\quad}              \tag{2}
$$
另外对于任意固定有限批正数 $a<b$，在 $aR\le\pm y_j\le bR$ 中各能选一排使
$$
                       |Z_{d,j}-V_d^\pm(\eta)|=o(1).              \tag{3}
$$
在 $|y_j|\le bR$ 中，对每个向上横穿此排的晶向 $f$（即 $f\cdot n_d=\alpha$），有
$$
                f\cdot(Z_{d,j+1}-Z_{d,j})\ge-C(g+1/T).           \tag{4}
$$
这里 $n_d$ 为本排正法向。对角选择允许有限批区间的数目及其最大比例逐级增大。

先核对 (3)–(4)。在 (3) 所用各排上先按标号均匀平均绝对差，固定 $r,\eta$ 用格胞强 $L^1$ 收敛，将格点读数换成宏观格胞平均。法向宽度是固定正量，切向权的平移误差趋零。再令 $r\downarrow0$，按切向 $L^1$ 强迹，平均绝对差趋零，故可选排。若使用斜格胞，只引入 $O(1/m)$ 的切向坐标误差及区间边缘误差。(4) 直接沿每条对应格步用 (1) 再求和，半格平移使光滑权的总变化至多 $C/T$。以下证 (2)。

## 2. 窄而长的通道

在 $|y|\le 2\delta R$ 内，取任一参考排隙。所关心的是截口与未来平均段之间全部横穿接触的力。具体有
$$
   \sup_{\text{这些排隙}}
        \sum_{\substack{\text{穿隙的斜接触}\\ .9R\le x\le 3T}} l_f=o(1).
                                                                    \tag{5}
$$
用隙中部的实际平行截线，只有斜边通过，其法向投影模至少 $\alpha/2$。固定 $r,\eta$ 时，对于任何随 $m$ 移动的这种线，抽取宏观高度极限 $y_*$，则实际法向截力弱收敛到 $\Lambda_{y_*}$，见 [LinePower (4)](LinePower.md)。用稍宽闭段，再由 [StarTrace (6)](StarTrace.md) 得这段的极限质量上界
$$
   \Lambda_{y_*}([.8r,4\eta])\le
        \Lambda_0([.8r-|y_*|/s,\,4\eta+|y_*|/s])
        \le\Lambda_0((0,5\eta]) .
$$
取 $\delta$ 充分小，$|y_*|\le2\delta r$。最后的区间**不含零**，故 (5) 成立，允许 $\Lambda_0$ 在原点有大原子。按取上确界的坏排隙作此论证即可得到一致性。

在同一通道，记 $z_i=d\cdot W_i$，以横向本向接触左端作权点。另有
$$
       \frac1T\sum_{\substack{\text{本向接触}\\|y|\le\delta R}}
               l_f\chi(x_{i(f)}/T) z_{i(f)}
                    \longrightarrow s\int z\,d\gamma_d^P(z).      \tag{6}
$$
右端按 [StarMarks](StarMarks.md) 的约定除过 $s$，故需乘回。确实在固定尺度对带标记测度取弱极限，再缩宽度到零，得到 $\int\chi_\eta(x)s\int z\,d\gamma_x(z)\,dx$。可避开边线带正质量的可数多个宽度，或用正负部分及内外带夹逼。最后用该文的单侧值。无需把缩窄带上的格点当成二维均匀样本。

## 3. 横穿测试的总变化

用 $d B_i$ 测试从原截口到 $3T$、$|y|\le\delta R$ 的真实平衡，置
$$
              B_i=\frac1T\sum_{k\ge0}\chi((x_i+k)/T)\,z_{i+kd} .
$$
在左端 $B_{i_j}=d\cdot Z_{d,j}$，右端为零。每一横步
$B_{i+d}-B_i=-\chi(x_i/T)z_i/T$。有
$$
                \sum_{\text{隙}}\sup_{\text{跨隙格步}}|\Delta B|
                      \le C .                                    \tag{7}
$$
补充核对常数不随长宽比增加。把所有格步放入边长 $O(T)$ 的稍大内块，每条格线本向投影变差为 $O(1+gT)$，由 (1) 和有界性。于是两个斜向的本向投影绝对增量，按排隙求和为 $O(T)$，分别记每隙的合计为 $A_j$。由 [ArmExtension (4)](ArmExtension.md) 的格恒等式，任一隙的斜格步上 $z$ 差沿任一连续横段相加，和的模至多 $C(1+A_j)$，因另一分量的横差望远镜，$z$ 的本排变差有界。对上面 $B_i$ 的截断光滑权分部求和，得 $\sup|\Delta B|\le C(1+A_j)/T$，半格偏移只多付 $C/T$。即得 (7)。

斜内边总费用由 (5)、(7) 为 $o(1)$，通道的两条长边也由 (5) 控制。左截口非本向力为 $o(1)$，体力同样。把本向接触实际方向换成本向，误差至多 $O(gT)=o(1)$，因为每根垂直截线的本向荷载有共同界。故平衡式说明
$$
            \sum l_j d\cdot Z_{d,j}
                  =\frac1T\sum_{\text{式 (6)}}l_f\chi(x_{i(f)}/T) z_{i(f)}
                       +o(1).
$$
由 (6) 和 ArmExtension 的原口标记收敛，得到 (2) 的有号版本。每一项投影的负向差至多 $C(gT+1/T)$，由 (1)，故可取绝对值。$\square$

## 4. 相邻两臂之间的三个符号

设 $f$ 为 $d$ 逆时针转 $60^\circ$，$k=f-d$ 是第三条单位晶向。令 $V=V_f^-(\eta)-V_d^+(\eta)$。则
$$
                   d\cdot V\le o(1),\qquad
                   f\cdot V\ge-o(1),\qquad k\cdot V\ge0 .         \tag{8}
$$
第三个符号对固定充分小的 $\eta$ 即成立。事实上从 $x d+\epsilon f$ 至 $x f+\epsilon d$ 沿 $k$ 正向，$0<\epsilon<x$。沿 $k$ 的投影非减，对几乎处处的 $(x,\epsilon)$ 比较，乘 $\chi_\eta(x)$ 积分后沿好 $\epsilon$ 取迹即可。

对首式，取固定小 $h$，从 $x f$ 朝 $d$ 方向走，起值取 $f$ 线朝 $d$ 的那一侧，即 $W_f^-(x)$。故
$$
        d\cdot V_f^-(\eta)
               \le \iint\chi_\eta(x)\chi_h(t)
                            d\cdot W(x f+t d)\,dx\,dt .
$$
起值比较先对 $x f+\epsilon d$ 使用单调性，再取迹。固定 $h$，令 $\eta\downarrow0$，右端趋于 $d\cdot V_d^+(h)$。再令 $h\downarrow0$，此值与 $d\cdot V_d^+(\eta)$ 具有同一端值。次式从 $x d$ 朝 $f$ 走同理。这证 (8)。注意未把相邻两臂的完整向量迹认成相同。
