# 一条穿过第一层深窗的连续增距路径

本文给出固定正孔中**同一批带标号的点**穿过第一层分界的连续运动。每一帧的最小间距恰为指定值，原始两两距离和严格递减。整条路径的损失与同一窗的全局损失同阶。四个斜切点处开启的位移有平方根首项，并在指定的局部平移问题上达到相对误差趋零。所用接缝可连续扫过 $O(m)$ 排，只用一份预留高度。

这证明了竞争者能连续支付这一级损失。**没有证明全局最优值连续。** 尤其是，允许先付出得分以打开四个小片，以下还给出在一个固定阶段内候选路径已经落后于全局最优的严格证据。

## 1. 定理

用 [SlitTables](SlitTables.md) 的参数。固定充分小的正孔面积 $b$，记 $R=R_0(b)$，$E_c=\Theta(R)$。取
$$
 m\to\infty,\qquad g=m-\tfrac{\sqrt3}2 k>0,\quad
             0<c_0\le mg\le C_0'<\infty,\qquad
                         1-\alpha n/m^2\to b .
$$
$k,n$ 为整数。先固定充分小的 $\delta>0$，设可取
$$
               E_c<E_+<\Theta(R+\delta).
$$
取 [TwoBridges (1)](TwoBridges.md) 的固定常数 $C_0$，令
$$
 E_-=E_c-C_0\sqrt\delta,\quad E(z)=E_-+(E_+-E_-)z,\quad
     t(z)=(m-E(z)g^2/2)^{-1},\qquad 0\le z\le1 .
$$

**定理 1**　对充分大的每个网格，有单位正方形内带标号 $n$ 点的连续路径 $\mathcal X(z)$。记其两两距离和为 $S(z)$。有以下结论。

1. 每个 $z$ 的最小点距恰为 $t(z)$，在中心留有固定正半径的空洞。$S$ 绝对连续、严格递减，在有限个分段内光滑。
2. 在起点 $|S(0)-\mathcal B_n(m)|\le Cn$。对全部 $z$ 同时有
$$
  \boxed{\quad
     c\,\delta^2 m\sqrt{g z}\ \le\
        \frac{S(0)-S(z)}n\ \le\
                      C\,\delta^2 m\sqrt{g z} .\quad}              \tag{1}
$$
$c,C>0$ 可依赖固定孔及 $mg$ 的界，可与 $\delta,E_+$ 无关，网格门槛可依赖它们。每个固定的充分大网格，在 $z=0$ 有**实际候选得分**的展开
$$
      S(0)-S(z)=a_{mn}\sqrt z+O_{mn}(z),\qquad
                 a_{mn}\asymp n\delta^2 m\sqrt g .                \tag{2}
$$
3. 搜索范围为四个斜切点旁的四个小片，各用固定法向单独平移。位移长度为 $\Theta(\sqrt{g z})$（物理格单位），其余点全程距原标号 $O(g)$。在固定各片内部和外部的未平移资料后，每片的平移长度与最低可行长度之比在 $0<z\le1$ 一致为 $1+O_\delta(\sqrt g)$。
4. 固定以上参数后，同一**开窗** $I=(t(0),t(1))$ 中
$$
    \begin{split}
     F_n^+(t(0))-F_n(t(1))
         &= C_n(I)+H_n(I)\asymp_{\delta,E_+} n\sqrt m,\\
                  S(0)-S(1)&\asymp_{\delta,E_+} n\sqrt m.
    \end{split}                                                   \tag{3}
$$
第一行只计开窗的连续损失与内部真跳幅。对每个固定 $0<z\le3/4$，路径在该点比全局最优低 $\asymp_{\delta,E_+,z} n\sqrt m$。因此这条具体路径不能逐点解释 $F_n$ 的全部下降。

**适用的固定正孔。** 若 $\Theta(R+\delta)>\Theta(R)$ 对任意充分小的正 $\delta$ 成立，就能取上述窗口任意窄。无条件的例子是
$$
                    1.2958203125<E_c<1.29600 .
$$
对该开区间内每一个数，[ExplicitHole 定理 1](ExplicitHole.md) 证明在原孔就能取到这样的 $R$ 和 $b>0$。这里需要显式的表面估计范围，[CapOpening §4](CapOpening.md) 原来的高层结论不能直接用在第零轮。于是可把整条路径放在 $1.29130<E<1.29600$ 内。并未用 $E_*$ 代替 $E_c$。对某个尚未确立严格右增长的 $R$，定理只在存在所述 $E_+$ 的 $\delta$ 上使用。

## 2. 运动及有限点数得分

在原网按 [CapMotion §1](CapMotion.md) 固定选取最高势的 $n$ 个标号。用 [TwoBridges §§1–4](TwoBridges.md) 构造其未平移物理位置 $P_i+u_i^0(z)$，其中 $P_i$ 为原格点。按 [CapMotion (5)](CapMotion.md) 给四片 $A$ 分别加 $\rho_A(z)n_A$，$n_A$ 是相应的固定内法向单位向量。将所得物理位置除以 $\ell=m-E(z)g^2/2$，即为 $\mathcal X$。常数 $K_1$ 稍后选定。CapMotion 定理 2 和 TwoBridges §4 给出最小间距、墙和位移结论。原来回避一个固定缩孔，故中心仍有固定半径空洞。每片标号彼此分离于其他片，**始终不更换选中的点**。由 (5) 中的分段仿射函数开平方，及 [RowSweep](RowSweep.md) 的有限段运动，$\mathcal X$ 及 $S$ 均绝对连续。起点用 [OuterResonance §4](../../paths/OuterResonance.md) 的原格求积及能量展开，得原格距离和为 $\mathcal B_n(m)+O(n)$。由 $O(g)$ 物理位移及 $\ell-m=O(g^2)$，附加误差为 $O(nmg)=O(n)$。

对处在四片内的每个标号 $i$，令 $G_i(z)=n^{-1}\nabla_{\mathcal X_i} S$，梯度按单位坐标。对任一固定 $K_1$，充分大时在全部 $z$ 上
$$
                   c_1\le -G_i(z)\cdot n_A\le1 .                \tag{4}
$$
事实上，未移动点的经验概率趋于连续最优概率 $\rho_{1-b}$，由 OuterResonance §4 的凸集计数或基本单元铺排得到。全部位移除以 $m$ 一致趋零，故任取 $z=z_m$ 仍有该弱收敛。求势梯度时删去观察点本身，单位方向核有界。半径 $\epsilon$ 内的点只占 $O(\epsilon^2+1/n)$，由分离及 $n\asymp m^2$。在外部用连续截断及弱收敛，遂有 $G_i(z)-\nabla V_{1-b}(\mathcal X_i(z))\to0$ 一致。四个切点处梯度的方向是 $-n_A$，模有正下界，先取 $\delta$ 充分小即得 (4)。

在可微点逐项求导，定义
$$
      b_A(z)=-\ell^{-1}\sum_{i\in A\ {\rm 选中}} G_i(z)\cdot n_A .
$$
由每片实际选中点数及 (4)，
$$
     c_2\delta^2m\le b_A(z)\le C_2\delta^2m,\qquad
       -\frac{S'(z)}n=\sum_A b_A(z)\rho_A'(z)+\mathcal R(z),
       \qquad |\mathcal R(z)|\le C_\delta m g .                   \tag{5}
$$
这里 $c_2,C_2$ 可与 $\delta$ 无关，$C_\delta$ 还可依赖表及固定参数，但可与 $K_1$ 无关。具体地，未平移部分的导数和用 TwoBridges (6) 再除以 $\ell$。分母变化另付 $C n|\ell'|/\ell\le C m g^2$，只用实际点仍在方形内。没有对单个正在扫过的排假设全程速度有统一上界。

取 $K_1$ 至少为 CapMotion 的 $K_0$ 及 $2C_\delta/(c_2\delta^2)+1$。由 CapMotion 引理 1，$\rho_A'\ge K_1g$ 几乎处处。所以 (5) 的右端在主和的 $1/2$ 到 $3/2$ 倍之间，严格为正。先选 $K_1$ 再放大网格，上述常数的取法没有循环。积分并用 $\rho_A(0)=0$ 及
$$
      c\sqrt{gz}\le \rho_A(z)\le C\sqrt{gz}+K_1gz
                                  \le (C+1)\sqrt{gz}
$$
即得 (1)。最后一式只要 $K_1\sqrt g\le1$。对每个固定网格，$L_A(z)$ 在零的右邻域为 $l_A z$，$c\le l_A\le C$。未平移资料在零附近光滑。所有点对均不重合，因此对 $\sqrt z$ 作 Taylor 展开，(2) 的首项为
$$
                        a_{mn}=n\sum_A b_A(0)\sqrt{2g l_A}.
$$
这个平方根来自切向边被迫打开。在固定的未平移资料下，改选其他非负法向平移也不能把每片的根号幅度降到低阶，见 CapMotion (6)。

## 3. 与全局损失的比较及严格界限

[SlitTables 定理 1](SlitTables.md) 对固定 $E_-<E_c<E_+$ 给出
$$
       F_n^+(t(0))\ge\mathcal B_n(m)-C n,\qquad
       F_n(t(1))\le\mathcal B_n(m)-c_{\delta,E_+}n\sqrt m .
$$
又由 [OuterResonance (5)](../../paths/OuterResonance.md) 的上界及该文 §5 的参考值比较，$F_n(t(0))\le\mathcal B_n(m)+Cn$。终点 $F_n(t(1))\ge S(1)$，故 (1) 给出反向量级。按 [WindowSum](WindowSum.md) 的开窗分解，得到 (3)。同理对 $0<z\le3/4$，TwoBridges (1) 的选择给 $E(z)\le E_c-500\sqrt\delta$，仍有 $F_n^+(t(z))\ge\mathcal B_n(m)-Cn$。由 (1) 即得所称路径与最优值之间的正差，右迹也一样。这里的 $\delta$ 和正 $z$ 都先固定。

取一列 $\delta_j\downarrow0$ 且每个都有上述严格增长时，可以对相应的 $E_{+,j}$ 作充分慢的对角选取。令每个门槛足够大，使 $\delta_j^2\sqrt m$ 和 (3) 第一行除以 $n$ 的下界都至少为 $j$。于是存在收缩到 $E_c$ 的开窗及连续路径，路径和全局在各窗的下降除以 $n$ 都趋于无穷，且两者均为 $o(n\sqrt m)$ 的未归一化下降。没有断言收缩时两者比值仍有一致正上下界，也没有把这些窗指定成 WindowSum 以表宽选出的开窗。对每个固定 $\delta$，经过起点的最优构型是否可以如此打开，仍然未定。

## 4. 可以和不能作的推断

对固定 $E_\pm$，单看“保持有界亏损的构型存在于左边，右边所有构型必须损失 $\gtrsim n\sqrt m$”以及同一组格标号，无法断定这些量级之间不可连续到达。甚至限制绝大多数站点全程只用 $O(g)$ 物理位移，四个小片仅可各自刚性平移其当前内部放置，也存在上述路径。若要由构型变化迫使真跳，必须利用比这两种量级及连通性更强的条件。可能的条件包括实际的最优得分、约束压力、换桥之前能否保持最优及高分值域。本文既未证明 $H_n(I)>0$，也未证明 $H_n(I)=0$。
