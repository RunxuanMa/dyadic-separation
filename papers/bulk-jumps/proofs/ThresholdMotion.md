# 同一网格上第一层门槛随点数移动的上界

[ShiftWindow](ShiftWindow.md) 的平均窗宽用朝较大孔的一次平移。这里把两半的接头放得再向孔心靠一些，允许向**任一方向**改变目标孔。它给出同一网格上、真实亏损门槛横过一段能量时的取值间隔。没有把单个跳点从一个点数转移到另一个点数。

## 1. 固定正孔带

取 $\alpha=\sqrt3/2,\ g=m-\alpha k,\ c_0\le mg\le .51,\ b_n=1-\alpha n/m^2$。本篇取任一固定闭孔面积带 $B$，满足
$$
       0<\sqrt{b/\pi}<.0013,\qquad
             1.28<\Theta(R_0(b))<1.31\qquad(b\in B).
$$
记 $N_m=\{n:b_n\in B\}$。允许先稍微扩大 $B$，仍然满足两式。由 [ExplicitHole §4](ExplicitHole.md) 和 [SlitCapacity](SlitCapacity.md)，**存在**一条这样的带，使整带的 $\Theta$ 都在 $(1.29130,1.29600)$ 内且取值包含
$$
                       [1.29584,1.29597] .                                  \tag{1}
$$
例如取上述两值略外侧的两个原像作端点，使用连续单调性。这里用的是固定正孔临界值，不是零孔极限。

以 [PowerWindow](PowerWindow.md) 的 $D_n(E)=(\mathcal B_n(m)-F_n(t_m(E)))/n$ 记非减亏损，$D_n^+$ 为右极限。给定 $0<\beta\le .001$，定义
$$
       e_n=\sup\{E\in[1.28,1.31]:D_n(E)\le m^\beta/2\}.
$$

**定理 1**　对充分大的 $m$，有 $e_n=\Theta(R_0(b_n))+o(1)$ 一致成立。存在固定 $C,C_1>0$ 使
$$
 \boxed{\begin{split}
      |e_n-e_j|&\le C\big(m^{-1/10}+\sqrt{|n-j|}/m\big)
                                          &&(n,j\in N_m),\\
      D_n^+(e_n-\epsilon_m)&\le C,\quad
      D_n(e_n+\epsilon_m)>m^\beta/2,\quad
                              \epsilon_m=C_1m^{-1/10}.
 \end{split}}                                                               \tag{2}
$$
因而可以用开能量窗
$$
                            I_n=(e_n-2\epsilon_m,e_n+\epsilon_m).            \tag{3}
$$
在原 [WindowSum](WindowSum.md) 的孔带上，(3) 严格包含在该文 (4) 的开窗内部，外窗端点亏损幂次选得大于 $\beta$。在 (1) 的特殊孔带上，下面的证明独立给出 (3) 和两端估计，不需要在这条带上预设 WindowSum 的所有结论。

## 2. 显式孔带的输入核对

先说明为何能在本篇的 $B$ 上工作。由 ExplicitHole，带权表面估计和 [SlitTables](SlitTables.md) 的第一层定理均适用。连续孔的 Hausdorff 距离有关于面积差的 Lipschitz 界。具体地，在 ExplicitHole §1 的两孔比较中，嵌套性给 $D_*=b_2-b_1$。将该文 $H$ 的径向导数上下界 $1.7r,1.8r$ 沿两半径间积分，两孔边界值差 $t_2-t_1$ 满足
$$
  .85(R_2(\omega)^2-R_1(\omega)^2)-.00164 D_*
         \le t_2-t_1\le
  .9(R_2(\omega)^2-R_1(\omega)^2)+.00164 D_* .
$$
方向平均的平方差为 $D_*/\pi$。先平均再代回得各方向平方差 $O(D_*)$，半径在紧带上有正下界。故孔的支撑值也是 Lipschitz。密度的 $L^1$ 差为 $O(D_*)$，势及能量的差同阶，阈值用边界点比较同样成立。因此 [UniformWindows (3)](UniformWindows.md) 的参照值误差除以 $n$ 为 $O(1/m)$。由 SlitTables 在分界两边的 $O(1)$ 和 $\gtrsim\sqrt m$ 亏损估计，取收敛子列即得 $e_n$ 一致趋近分界，且离能量范围两端有固定余量。闭值左连续，有 $D_n(e_n)\le m^\beta/2$。

还要用 [RowIslands](RowIslands.md) 的实际排。列出该文中涉及孔大小的输入。

* [MovingDisks §§2–3](MovingDisks.md) 先用 [ChainBlocks §2](ChainBlocks.md) 的方块链。固定外框可以直接用各孔中心半径 $.10$ 圆外的区域，反射处和应用小方块的加宽缓冲仍可离孔 $.02$。外框共同轴及周期只用该处权下界、带权误差和 $|m-\alpha k|=O(1/m)$。靠近连续孔时用凸性的外法线延伸，固定紧带的孔边法向导数有正下界，所以在余量 $\rho$ 处费用仍为 $O(d/\rho)$。后续的密度检验、转向树和实际墙点恢复均为局部估计，终段长度取 $\rho m$ 的充分小固定倍数。没有使用多轮孔传播。
* 在 $(\xi,w)$ 坐标，$D_{\rm hole}=\max_K|w|,\ R=\max_K(|\xi|+|w|)$ 满足 $2D_{\rm hole}<R<.002$，第一个不等式在紧带上有正余量。RowIslands §2 的固定带和 §4 的近墙直斜段可以取 $D_{\rm hole}<D_0<R/2$，再在 $(D_0,R/2)$ 中取一个小闭区间，余量固定。近墙路径的横向行程至多 $2R+o(1)$，远离各中心。通常的折线路径只用 $|\xi|+|w|\le R$ 保护孔。其余切口、奇偶和列平方和估计不含新的小孔要求。
* [RowRepair](RowRepair.md) 的接头矩形来自支撑点 $(p,q)$，$p,q>0$ 且有固定余量。确实在原坐标中斜法向与两坐标轴均有正夹角，由两个半径界任何支撑点的方向与斜法向的夹角至多 $\arccos(.999/1.001)$。矩形可缩入孔，最高势标号的 $O(1/m)$ 计数误差和得分比较按 ExplicitHole §4。$mg$ 的上限保持不变。
* 后文用到 [WeightedKorn](WeightedKorn.md) 时，其 §2 和 §6 用带权表面界及上述势比较，§3–4 只需经验孔在中央半径 $.11\ell$ 的圆盘内及孔外覆盖。固定紧带给出这两项。因此 [GapIntegral](GapIntegral.md) 与 [LocalPoles](LocalPoles.md) 用到的局部速度结论也适用。

这些说明仅涉及所用的局部输入。

## 3. 两种目标孔共用的接头

给定源点数 $j$ 及一个 $d_{{\rm cl},j}(E)\le m^{.001}$ 的见证，目标点数为 $n$。记 $R$ 为源孔按当前 $\ell$ 计算的支撑值，$R'$ 为目标孔按 $m$ 计算的支撑值。设
$$
            \delta=m^{-1/5},\quad \rho=\delta+|R'-R|,\quad
            a_*=\min(R,R')-2\rho,\qquad \lambda=10^5\sqrt\rho .
$$
只需考虑充分小的 $\rho$。先核实在 $\rho\to0$ 的任意序列上的一致比较
$$
                     D_n^+(E-5\cdot10^5\sqrt\rho)\le C .                    \tag{4}
$$
源构型按 RowIslands 提取，所有余量仍用 $\delta$。每半保留的长排数 $N$ 满足
$$
            (T-R-20\delta)m\le N\le(T-R-10\delta)m,\qquad T=1/(2\sqrt3).
$$
按 RowRepair §§2–3 用新的 $\lambda$ 修补两半，位移缩放 $1-\lambda$，压缩量改为原来的 $1-3\lambda$ 倍。该文 (2)–(8) 的系数估计照用，因 $m^{-.15+.024}=o(\lambda)$，$3\cdot.59\cdot.51<.91$。同段和新短排间的全部接头费用仍至多 $.91\lambda g$。

将各半最后的保留排放在最接近 $2m(T-a_*)$ 的同奇偶长排。新的前缀排数为
$$
      P=2m(T-a_*)-2N+O(1),\qquad 3\rho m\le P\le48\rho m .
$$
这里 $2\rho\le R-a_*\le3\rho$。用 RowRepair §4 的 $4P+20$ 周期和幅度 $100g\sqrt\rho$，各排至少有 $1/(200\rho)$ 个跳步，足以付扣宽。全部前缀竖漂移 $O(\rho g)$，两半的总平移仍至多 $.92\lambda g$。所有外排都在目标孔的竖向范围之外，因 $a_*>D'_{\rm hole}$ 有固定余量。

中带按**目标孔**取支撑矩形的同心缩本，使半宽与半高之和为 $R'-\rho$。它与孔外有 $\gtrsim\rho$ 余量。两接头离中线为 $a_*+O(1/m)$，比矩形半宽和半高之和小至少 $\rho-O(1/m)$，且大于其半高。按 RowRepair §5 删去稍小于目标孔的同心缩本中的标号，任何有向贯穿路的两端必在中线同侧，横距至多 $2a_*+O(1/m)<2R$。这里最后的 $R$ 是**源孔**的支撑值。故可用源排的 RowIslands (4)，误差 $O(m^{-.14})=o(\lambda)$。这就核实了两端的高度相容性。中带最大值及锥形修正用目标矩形，最后取最高势的 $n$ 个标号，因 $1/m=o(\rho)$，所取点都保留，得到 (4)。这不要求源点直接成为目标构型的一部分。

在 $E=e_j$ 用 (4)，左端是严格右迹，故 $e_n\ge e_j-5\cdot10^5\sqrt\rho$。代入 $|R-R'|\le C(|n-j|/m^2+m^{-3})$，再对调 $j,n$ 得 (2) 第一行。上述沿序列的证明足够，因为若该界无一致常数，反例比值无界将迫使 $|n-j|/m^2\to0$。同点数的 (4) 及 $e_n$ 定义即给第二行，$C_1$ 可取 $10^6$。若使用原 WindowSum 的开窗，按 PowerWindow §1，$e_n$ 离两端至少 $\tfrac12\log^{-3}(2m)$，只需在外窗的 FiniteBridge (1) 中选 $1/2-\beta_{\rm out}>\beta$。故 (3) 在其严格内部。$\square$
