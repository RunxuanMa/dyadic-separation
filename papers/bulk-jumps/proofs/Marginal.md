# 跨点数交换与同一间距上的跳幅传递

令 $t=1/\ell$，采用 [BoundaryDerivative](BoundaryDerivative.md) 的假设，$a=\alpha n/\ell^2$ 在固定且充分接近一的内闭区间。$\mathcal B_n$ 是 [UniformWindows](UniformWindows.md) 的体项与表面项之和。用 $\diamond$ 指闭约束或严格右迹之一，
$$
       D_n^\diamond=\mathcal B_n(\ell)-F_n^\diamond(t),\qquad
       h_n(t)=F_n(t)-F_n(t+).
$$
本篇对 $n$ 作加减时保持 $t$ 不变。假设 $m,k$ 为给定整数，$|\ell-m|+|\ell-\alpha k|=O(1/\ell)$。

## 1. 有界亏损时的增量

**定理 1**　若 $D_n^\diamond=O(n)$，则对任意固定 $C_0$，一致地有
$$
      D_{n+q}^\diamond-D_n^\diamond=o(\ell |q|),
                  \qquad |q|\to\infty,\quad |q|\le C_0\ell.        \tag{1}
$$
特别地，当 $|q|\to\infty,\ |q|=o(\ell)$ 时，
$$
 F_{n+q}^\diamond(t)-F_n^\diamond(t)
       =q\left(n\tau_a+\frac n\ell\lambda(a)\right)
                             +o(\ell |q|),                       \tag{2}
$$
其中
$$
                \lambda(a)=\frac\alpha a(1+1/\sqrt3)(B_a+aB'_a).
$$
对有界整数 $q$，本篇只给 (1) 右侧换成 $O(\ell |q|)$ 的估计。在固定正孔下，[PopulationThreshold (3)](../../square/PopulationThreshold.md) 原有的普遍界为相邻差 $n\tau_a+O(\ell\log\ell)$。这里利用了额外的有界亏损条件。

**第一步，粗传递。** 在 $|q|\le C_0\ell$ 上都有
$$
       D_{n+q}^\diamond=O_{C_0}(n).
$$
事实上，用经验势 $U$，由 [BoundaryStress (8)](../../paths/BoundaryStress.md) 知 $\ell\|U-V_a\|_\infty\le C$。在固定物理距离 $-2A<x<-A$ 的孔内带可插入至少 $C_0\ell$ 个严格分离的新点。在 $x\le A$ 的位置可以删去至少同样多个点，且被删站点皆有 $U\le\tau_a+O_A(1/\ell)$。这里 $A$ 取足够大，证明是 [BulkComparison 第 3.3 节](BulkComparison.md) 的面积与单位圆盘估计，负深度总和 $O(\ell)$，孔边长 $\asymp\ell$。插入点有 $U\ge\tau_a-O_A(1/\ell)$。只要求涉及所插新点的距离严格，故也保持右迹可行性。

用未归一化的增删测度 $\xi$，即新增的点质量减所删的点质量，有精确式
$$
       S_{\rm new}-S_{\rm old}
               = n\int U\,d\xi+\tfrac12\mathcal E(\xi).           \tag{3}
$$
上述操作的二次项为 $O(q^2)$，故
$$
      F_{n+q}^\diamond(t)\ge F_n^\diamond(t)+qn\tau_a
                                     -C_{C_0}(\ell|q|+q^2).
$$
连续参照项之差是 $qn\tau_a+O_{C_0}(\ell |q|+q^2)$，由 BoundaryDerivative 末式。结合带权普遍上界便得粗传递。于是也能反过来作上述比较，得到所有 $|q|\le C_0\ell$ 的 $O_{C_0}(\ell |q|)$ 双向误差。

**第二步，很多次小交换。** 先取 $|q|\to\infty$ 且 $|q|=o(\ell)$。对任意子列再作抽取，使 $a\to a_*$、$q$ 的符号确定，取原点数的全局最优者并形成 BoundaryDerivative 的联合局部律。固定任意 $\epsilon>0$。对原位置在孔边上的几乎每个根，局部平衡的奖励为 $x-h$。由 [FreeMass 定理 1](FreeMass.md) 可选一个在联合律支撑中的有限窗口图案和净增删数 $r$，$r$ 与 $q$ 同号，$|r|\ge1$，使该变换的奖励损失小于 $\epsilon |r|$，且所有新点有严格分离余量。这里用到条件律几乎处处支撑于联合律支撑在相应根的截面，取可数拓扑基即可。$r$ 和窗口大小可依赖 $\epsilon$ 与极限律。

按 [BoundaryStress (13)](../../paths/BoundaryStress.md)，在该变换及足够小的开邻域内，
$$
       \ell\int(U-\tau_a)\,d\xi_{\rm patch}
                    \ge \lambda(a_*) r-C\epsilon |r| .             \tag{4}
$$
因为 $\ell(U-\tau_a)=A x+b+o(1)=A(x-h)+\lambda(a_*)+o(1)$，$A$ 有界。位置、根及势的误差先对这个固定有限变换取得足够小。联合律的支撑性和弱收敛的开集下界给出正比例的可用弧长。先固定一足够大的观察矩形，带有宽度大于二的缓冲，逐个选择根，每次至多删去有界物理长度，故可在相互远离的窗口上重复 $\lfloor |q|/|r|\rfloor$ 次。无需独立性。严格分离涉及的都是有限新旧对，在右迹上先逼近保留构型即可。

余下有界个点按第一步处理，取远离已用窗口的位置即可，因这些窗口总长度 $o(\ell)$，每个宽度和深度固定。对所有变化一起用 (3)。总变差为 $O_\epsilon(|q|)$，二次项 $O_\epsilon(q^2)=o_\epsilon(\ell |q|)$。$\lambda$ 连续，以 $\lambda(a)$ 替换 $\lambda(a_*)$。于是 (2) 的下界成立，先取序列极限再令 $\epsilon\downarrow0$。用第一步允许的反向应用，得上界，因
$$
    (n+q)\tau_{a+\alpha q/\ell^2}-n\tau_a=O(|q|),\qquad
    \frac{n+q}\ell\lambda(a+\alpha q/\ell^2)-\frac n\ell\lambda(a)
                                                      =o(\ell).
$$
这证明了 (2)。参照项的导数公式给出此范围的 (1)。

**第三步，达到一个边长量级。** 若 $|q|$ 至少为 $\sqrt\ell$，把它同号拆成若干块，每块绝对值在 $\sqrt\ell/3$ 与 $2\sqrt\ell$ 之间。各中间点数的亏损一致有界于 $C n$，故第二步给 (1) 对所有块一致成立。否则从坏块另取子列再用第二步即可。按块相加。较小的 $|q|\to\infty$ 已由第二步覆盖。证毕。

## 2. 真跳传递

**推论 2**　同一间距上若 $D_n^+=O(n)$，则两种亏损均满足定理 1，且
$$
       |h_{n+q}(t)-h_n(t)|=o(\ell |q|)
             \quad (|q|\to\infty,\ |q|=O(\ell)).
$$
若在这样的序列上 $h_n(t)/\ell\to\infty$，则以 $n$ 为中心，有**半宽远大于** $h_n(t)/\ell$ 的一段连续整数，全都在同一 $t$ 有跳幅至少 $h_n(t)/2$ 的真跳。这里“远大于”指比值趋于无穷，允许增大的因子任意慢。

**证明**　对两个亏损的增量相减即可。由有界亏损 $h_n/\ell=O(\ell)$。固定任意 $L$，若在 $|q|\le Lh_n/\ell$ 内有违例，沿子列分成 $q$ 有界或 $|q|\to\infty$。前者的跳幅差为 $O(\ell)=o(h_n)$，后者由 (1) 得 $o_L(h_n)$，均矛盾。对 $L$ 对角取值即可，半宽还可限制在 $o(n)$。由固定的面积缓冲，所取 $t$ 对全部点数均在可行域内部。证毕。

特别地，若在这种窗口里能证明有无穷多个 $h_n\ge c n$ 的起始点，则 $\limsup_{X\to\infty} A(X)/\sqrt X=\infty$。只取其中一个点数序列，不能把上极限换成全局下界。若每个充分大的 Pell 网格都存在这样的起始点，则相邻网格的有界倍比会给出 $A(X)/\sqrt X\to\infty$。尚未得到起始点。

## 3. 在何处适用

在 [TableThreshold 定理 3](TableThreshold.md) 中，当 $mg$ 保持在正紧区间且 $E\le E_0<E_*$ 时，右迹亏损 $O(n)$，以上结论对整带一致。它也适用于更深层的任意单个起始点，只要其右迹亏损仍为 $O(n)$。若只有闭约束亏损有界，不能擅自把第二节的未截断差值公式套在一次跳到大亏损区域的点上。下节改用截断。

## 4. 只有跳前有界时仍能传递的量

**推论 3**　在相同几何参数下，若只知道 $D_n=O(n)$，仍有
$$
 \left|\min\{h_{n+q}(t),Mn\}-\min\{h_n(t),Mn\}\right|
                 =o(\ell |q|)
      \quad (|q|\to\infty,\ |q|=O(\ell))                          \tag{5}
$$
对每个固定 $M>0$ 成立，截断用同一个 $Mn$。有界 $q$ 对应 $O(\ell |q|)$。若 $h_n/\ell\to\infty$，则一段连续整数上的跳幅都不小于 $\min\{h_n,n\}/2$，半宽除以 $\min\{h_n,n\}/\ell$ 可趋于无穷。因而推论 2 的两个关于 $A$ 的条件结论中，$h_n\ge c n$ 时只需检查**跳前**亏损。若 $h_n/n\to\infty$，还可使带上最小跳幅除以 $n$ 和半宽除以 $\ell$ 同时趋于无穷。

事实上，对 (5) 如有任一幅度未达截断值，定理 1 第一步含闭约束的双向粗传递，故该处右迹亏损也是 $O(n)$，再用一次粗传递，两个右迹亏损均为 $O(n)$。应用推论 2 并取截断即可。若两端都达到截断值则左边为零。半宽取法与推论 2 相同，最后一项可对固定 $M$ 和固定倍数的 $\ell$ 取对角列。注意，未经截断的差值公式仍需右迹条件。

另一个适用范围不同的估计直接用 [PopulationThreshold (3)](../../square/PopulationThreshold.md)。在任何固定正孔的内闭面积带上，$h_n\gg\ell\log\ell$ 的起始跳幅可维持至少一半，半宽至少
$$
                        c\,h_n/(\ell\log\ell).
$$
这里不要求任何一侧亏损有界，逐个点数相加即可。单跳为 $O(n^{3/2})$ 由 [NeckBudget (3)](NeckBudget.md)，所以这些点数始终可放在稍宽的内闭区间上。特别是若有单次真跳达到 [UniformWindows](UniformWindows.md) 的 $c n m^{1-\epsilon}$ 量级，便能传给 $\gg m^{2-\epsilon}/\log m$ 个点数。累计下降、全部跳幅的总和、其中最大的一次仍须分别估计。
