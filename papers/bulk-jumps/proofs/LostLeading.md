# 参数 47 删一点后，原真跳的整个首项消失

## 1. 结果

用 [Full47](Full47.md) 的 $(-1,4)$ 轨道，精确间距 $t_4$。仍取 [SignedFour](SignedFour.md) 定理 2 的单空位匹配类。令 $\eta_k=\sqrt{\log k/k}$。

**定理 1**　有
$$
 \begin{split}
     F_n(t_4)-F_n(t_4+)
          &=\frac{47c_1(2-\sqrt3)}{16 k}
                               +O\!\left(\frac{\sqrt{\log k}}{k^{3/2}}\right),\\
     0\le F^{\rm mat}(t_4)-F^{\rm mat}(t_4+)
          &\le O\!\left(\frac{\sqrt{\log k}}{k^{3/2}}\right).
 \end{split}                                                       \tag{1}
$$
第一行对真实全局值无条件成立。若 [VacancyLocation](../../square/VacancyLocation.md) 的全平面单缺口性质成立，第二行对 $F_{n-1}$ 成立。特别地，只要少一点后的真实跳幅除以 $\sqrt{\log k}/k^{3/2}$ 无界，即产生该性质的反例。仍未排除第二行范围内的真跳。

这改进了 Full47 (2) 的比例上界。对 (1) 的第一行也给出独立的相位证明，无须调用 TwoLimits 的返回分类。与之相对，[ExactFour](ExactFour.md) 在参数 23 的 $t_4$ 上，单空位匹配类保留了跳幅的整个首项。

## 2. 正侧最小者的位置

用 [ThreeMinima (1)](ThreeMinima.md) 的 $p_m,u(m),\delta_k,W_j$。特别地
$$
 t_m=(m+1/2)/N,\quad u(m)=t_m-a_k,\quad
 a_k=(1-z_k)/4,\qquad z_k=Z/N,\qquad \delta_k=7z_k/2-1 .
$$
取 $z=(12+\sqrt3)/47,\ a=(1-z)/4,\ \delta_*=7z/2-1$。本篇 $H=Z/2$ 是 [UnitShift](UnitShift.md) 的一格水平步。半周期平移及关于零反射不改变 $p_m$。

**引理 2**　对 $j=0,4,8,12$，在 $0<u(m)\le\delta_k/2$ 上达到 $W_j+o(1)$ 的任意序列均满足
$$
                         u(m)=O(\eta_k).                           \tag{2}
$$
因此 $W_0-W_{12}=O(\eta_k)$，特别地 $0\le2W_4-W_0-W_8=O(\eta_k)$。

**证明。** 由 ThreeMinima 第 2 节，$p_m=O(1)$。故可用 UnitShift (2)，且物理位置远离墙和方心。用 $f(y)=\{y\}-1/2$，写
$$
 G(v)=f((1-z)/2+2v)+f((1+z)/2+2v).
$$
在不遇断点时 $G$ 为奇函数，以半周为周期，在 $|v|\le .04$ 时 $G(v)=4v$。因 $t_m+z_k/2=1/2-a_k+u(m)$，平移 $H$ 步再作半周反射将 $u$ **精确**换成 $-u$，代价
$$
                    p_{N/2-1-m-H}-p_m=4u+O(\eta_k)
                                        \quad (|u|\le .04).        \tag{3}
$$
此式也适用于从 $m$ 平移 $O(\sqrt k)$ 格后的点，只要合并计算 (2) 式的有向和，或用 UnitShift (7) 从原点估计该处一步的余项为 $O(\eta_k+|j'|\eta_k^2)$，$j'$ 为已走格数。下文总取 $|j'|\le\eta_k^{-1}$。

### 一列无断点的区间

定义整数对 $(q_l,p_l')$，以 $(7,2),(24,7)$ 起始，两坐标都满足 $v_{l+1}=4v_l-v_{l-1}$。令
$$
 \lambda=2+\sqrt3,\qquad
            \epsilon_l=(q_l z-p_l')/2=\delta_*\,\lambda^{-l}.
$$
等式从前两项及递推直接得到。相邻对的行列式为一，奇偶性一奇一偶并交替。对 $l\ge1$，
$$
    q_{l-1}/q_l<.3,\qquad
        q_l\epsilon_l=\frac1{2(\lambda-q_{l-1}/q_l)} .
$$
取 $q=q_l,\ \epsilon=\epsilon_l$，则
$$
               \sum_{i=1}^q G(v-iz/2)
      \quad\text{在 }0\le v\le .55\lambda\epsilon
                 \text{ 上没有断点}.                             \tag{4}
$$
事实上断点需有
$$
        h z-n'=4v,\qquad h,n'\text{ 都奇},\quad1\le h\le2q+1 .
$$
将 $(h,n')$ 按当前及前一对整数基展开，记系数 $A,B$。两者都奇，且
$$
          0\le A+\lambda B\le 1.1\lambda,\qquad
              0<A+(q_{l-1}/q)B\le2+1/q.
$$
$B=1$ 时 $A\le .1\lambda<1$，故 $A\le-1$，违反后式。$B\ge3$ 时后式左边至多 $1.1\lambda-3(\lambda-.3)<0$。$B\le-1$ 时至少为 $\lambda-.3>2+1/q$。这证明 (4)。

在 $v=\epsilon/2$，前 $q-1$ 项由 $i\leftrightarrow q-i$ 和奇性相消，末项是 $G(-\epsilon/2)=-2\epsilon$。每项斜率四，故整个 (4) 的区间上都有
$$
               -\sum_{i=1}^q G(v-iz/2)
                           =2\epsilon-4q(v-\epsilon/2).            \tag{5}
$$

### 统一的严格改善

反设有子列 $u/\eta_k\to\infty$。选择 $l\ge1$ 使
$$
                     .55\epsilon_l\le u\le.55\epsilon_{l-1}.
$$
存在性由 $u\le\delta_k/2$。此时 $q\asymp1/u=o(\eta_k^{-1})$。先走 $-qH$，再取半周代表，参数变为 $r=u-\epsilon+O(q/k^2)$，其中 $\epsilon$ 的精确有限替代为 $(q z_k-p_l')/2$。若 $r<0$ 再用 (3)。新参数 $|r|$ 在 $(0,\delta_k/2)$ 内。上界由 $\epsilon\le\epsilon_1<\delta_*/2$ 和步长余量，下界由新位置物理上仍远离方心。确实 $u=0$ 的标称位置到某个空标号仅有 $O(1)$ 指标步，而平移 $o(\sqrt k)$ 个水平格在模一物理方形上只走 $o(1)$。

由 UnitShift (2)、(3)、(5)，目标 $p_m-j u$ 的变化为
$$
       2\epsilon-4q(u-\epsilon/2)+4\min(0,u-\epsilon)
                    +j(u-|u-\epsilon|)+o(1)
       \ \le\ -4(q-1-j/2)(u-\epsilon/2)+o(1).                     \tag{6}
$$
这里 $a_k$ 与 $a$ 的区别不会引入断点。对实际位置，UnitShift 证明给出到断点 $\gg1/k$ 的距离，初值替换只差 $O(1/k^2)$。当 $u\le\epsilon$，上界是等式。其余情形用 $\epsilon\le2(u-\epsilon/2)$。因为 $q\ge24$，$u-\epsilon/2\ge.05\epsilon$，$q\epsilon>1/(2\lambda)$，(6) 的主项小于 $-.018$，与趋于最小值矛盾。这证明 (2)。在 $W_{12}$ 的极小者上用 (2) 即得各差值界。$\square$

## 3. 两个原点数最小值的独立核验

用 [Full47 (3)](Full47.md) 的 $U_r,\ r=0,4$，$l_0=1/4-z/2,\ l_1=z/2$。取对应最小者，坐标为 $t=t_m$。设 $c_k=z_k-a_k,\ c=z-a$。取 $m'=Z-1-m$，则 $u=u(m')=c_k-t$。由 UnitShift (2) 正走两个水平格，$p_{m'}=O(1)$。有
$$
       -(1-3z)/4-O(k^{-2})<u<\delta_k/2
$$
其中右端用到离 $l_0$ 的墙回避。由 ThreeMinima (4) 的一步计算，
$$
 p_m+r(t-l_0)= C_*+r\delta_*/2+p_{m'}-(8+r)u+O(\eta_k).            \tag{7}
$$
这里需把仿射式稍延长到负 $u$。确实 $p_m=p_{m'-Z}$，$t\in(l_0,l_1)$，故 $-v(-t)=C_*-8u+O(k^{-2})$，其中 $v(t)=f(2t)+2f(2t+z)+f(2t+2z)$。直接代入 $2t\in(1/2-z,z)$ 即可，断点侧别由墙回避确定。

若 $u<0$，先按 (3) 换为 $v_1=-u$，目标 $p_{m'}-(8+r)u$ 改变 $(4+2(8+r))u+O(\eta_k)$。若 $v_1>\delta_k/2$，再用 (5)–(6) 的 $q=7,\epsilon=\delta_*$。此处需要的区间仅为 $0\le v_1\le .031$，因为 $(1-3z)/4<.031$。直接枚举奇数 $h=1,3,\ldots,15$，$h z$ 减去较小的最近奇数的最小值超过 $.20$，所以 (5) 在这里也成立。新参数为 $|v_1-\delta_k|$，属于 $(0,\delta_k/2]$。$q=7,\ j=8+r\le12$，(6) 右边的主项至多 $O(k^{-2})$，这次步数固定，余项为 $O(\eta_k)$。零位置仍由物理方心回避排除。故 (7) 的右端至少是
$$
                 C_*+r\delta_*/2+W_{8+r}-O(\eta_k).
$$
反向取 $W_{8+r}$ 的极小者，由引理 2 它给出 $t=c_k-u$ 严格在 $(l_0,l_1)$ 内。因此
$$
               U_r=C_*+r\delta_*/2+W_{8+r}+O(\eta_k),\qquad
                        U_4-U_0=2\delta_*+O(\eta_k).              \tag{8}
$$
同一论证还给出 Full47 引理 3 的独立证明。对 $o(1)$ 近最小者，若 $u<0$ 且不趋于零，则 (3) 的严格改善与 (7) 矛盾。若 $u>0$，用引理 2。对真正最小者有 $|t-c|=O(\eta_k)$。

## 4. 把相位误差转回距离和

要在 (1) 中保留误差阶，还须核对 [ThreeMinima (12)](ThreeMinima.md) 和 Full47 的有限得分项。以下所有误差均在**得分乘 $k$ 后**计算。先按原有 $o(1)$ 证明，让逼近闭值或严格右迹的序列具有有界的归一化代价。这一步确保各中心 $p_m=O(1)$ 及有界的一阶矩常数。

**集中到中心的误差。** 对正位置群中任一步 $i$，由 UnitShift (3) 和 $p_m=O(1)$，
$$
               P_i-P_m\ge-C |i-m|_N/\sqrt k .
$$
距离超过 $\sqrt k$ 时只用 $P_i\ge\min P$。由 [SignedLinks (14)](SignedLinks.md) 和该文推论 3，正群移到中心在上界方向的费用误差至多 $O(1/\sqrt k)$。完整格用 StrictLinks (1) 给出同样界。两种情形总质量调整的误差为 $O(k/N)$。压缩空位周围有界步的误差为 $O(1/k)$，因为空位物理上离方心有界，方向平均在该处是 $O(1/k)$，由 UnitShift (4) 的黎曼和误差和中心对称即知。有界整数步的正中心调整用 UnitShift (3) 也只有 $O(1/\sqrt k)$。这些都是控制原函数加权和所需的精度。系数 $C_k=2knBAc_1/(4\ell)=47Kc_1/32+O(1/k)$。

**删除辅助点的费用。** 精细删除的线性项见 [FourTransfer §3](FourTransfer.md)，乘 $k$ 后只需估计
$$
          \frac1n\sum_{b\ne q_0}
             \mathcal K(p_b-p_{q_0})\cdot(w_b-w_{q_0}),
$$
此处 $p_b$ 暂为物理位置除以 $\ell$，$w_b$ 为放大后的物理位移除以 $B$。$w_{q_0}$ 的系数为 $O(1/k)$，如上。墙点贡献为 $O(1/k)$。对内部点 $w_i=J f_i+\bar J f_{Ti}$，两个原函数在指标圆上均使用同一有界、总变差有界、均值零的 $f$。沿每一条实际水平格行，按同棋盘色连续取点，两种指标都走 $Z$ 步，因为 $TZ\equiv Z$。每条子行上 $f$ 之和为 $O(\log k)$，由 $Z/N=z+O(k^{-2})$ 的计数差异和分部求和。核 $\mathcal K$ 在每一行上总变差一致有界，穿过原点时取零也如此。再作分部求和，合计除以 $n$ 得 $O(\log k/k)$。删去一个指标的影响为 $O(1/n)$。删除项二次误差和完整构型二次误差分别至多为 $O(knB^2/\ell^2)$ 和 $O(kn^2 B^2/\ell^2)$，后者为 $O(1/k)$。

**其余比较。** 在 (8)、ThreeMinima (4)、(10) 和 Full47 (6)–(7) 中有界水平平移的误差均为 $O(\eta_k)$，由 UnitShift (2)。有限间隔的 $O(1/N)$ 变动只产生有界个斜步。用严格序列逼近右迹可取任意精度，接触解开后的得分损失也可任意小。若有任一所需的统一 $O$ 界不成立，可取违反倍数趋于无穷的近最优序列，再按原证明抽取子列，该子列的有界常数即给出矛盾。因此 ThreeMinima (12) 的两式及 Full47 第 2 节的最终比较，$o(1)$ 均可取 $O(\eta_k)$。

用 (8) 和引理 2，
$$
 \begin{split}
 k[F_n(t_4)-F_n(t_4+)]
       &=2C_k(U_4-U_0)+O(\eta_k)=\frac{47c_1d}{16}+O(\eta_k),\\
 k[F^{\rm mat}(t_4)-F^{\rm mat}(t_4+)]
       &=C_k(2W_4-W_0-W_8)+O(\eta_k)=O(\eta_k).
 \end{split}
$$
全平面单缺口条件下，任一可竞争的全局序列经抽取都进入相同的固定容差匹配类，见 SignedFour 推论 5 与 Eleven 第 6 节。严格逼近仍可取任意精度。故条件推广和反例推论也成立。$\square$
