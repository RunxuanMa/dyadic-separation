# 纵深收益可同时支付全部实际配距

下面是 [BlockedDepth](BlockedDepth.md) 的加强。现在可以直接处理**固定小角**的读数偏差。格位选择和配对一次作出，排数和直径不限，绝对配距不截断。配给一个原点的格位可以由另一个原点挡住。

## 1. 点团运输定理

在任意单位三角格 $\Lambda$ 中选一组横向，物理位置写作 $(x,\alpha y)$，$\alpha=\sqrt3/2$。任选纵深正方向。$A$ 是非空有限单位分离点集。$0\le h\le10^{-5}$，
$$
 \begin{split}
 B&=\{p\in\Lambda:\operatorname{dist}(p,A)<1-h\},\qquad
 e(P)=\operatorname{dist}(P,\Lambda),\\
 N&=\#A,\qquad R_A=10+\operatorname{diam} A .
 \end{split}
$$

**定理 1。** 存在绝对常数 $c,C>0$。若 $h N\le c$，则有单射 $\pi:A\longrightarrow B$ 满足
$$
 \boxed{\qquad
          \sum_{P\in A}(y_P-y_{\pi(P)})
           \ \ge\ c\sum_{P\in A}|P-\pi(P)|-C h N R_A .
              \qquad}                                            \tag{1}
$$
特别在 $h=0$ 时，代价中没有尺度参数。选择的这一组格位和配对同时适用于所有 $|\delta_P|\le c\alpha/2$ 的二维向量扰动，
$$
      \sum_P ((0,-1)+\delta_P)\cdot(\pi(P)-P)
                         \ge (c\alpha/2)\sum_P e(P)-C h N R_A .    \tag{2}
$$
允许按原点分别选择扰动，不需要这些向量是同一个势的梯度。六个格法向可各自用 (1)，一般对应不同配对。

**证明。** 以高于 $A,B$ 的整数 $j$ 及 $\psi=1$ 用 [LocalFlux (2)](LocalFlux.md)。改变的三角形至多 $O(N)$，得 $\# B-N\ge-ChN$，用整数性即有足够格位。

在 $A\cup B$ 给任意实函数 $\varphi$，Lipschitz 常数至多 [ConeDepth (8)](ConeDepth.md) 所允许的 $\epsilon>0$。延至全平面保持 Lipschitz 常数，例如取 $\min_Z(\varphi(Z)+\epsilon|\cdot-Z|)$。令 $\tau$ 是 $B$ 中 $-y+\varphi$ 的第 $N$ 大值。对 $V=-y+\varphi-\tau$ 用 ConeDepth (8)，则
$$
 \max_{\substack{D\subset B\\ \#D=N}}
       \Big[\sum_D(-y+\varphi)-\sum_A(-y+\varphi)\Big]
            \ge c_1\sum_A e(P)-C h N R_A .                       \tag{3}
$$
同值可任取，正部的总和正是前 $N$ 个值减 $N\tau$。$V$ 在 $B$ 一点为零，读数图 $r$ 在该处通过，斜率有界，所以该文 $M\le C h N R_A$，因为 $\mathcal U$ 中格点数 $O(N)$。这里无需对 $A$ 或 $B$ 假定矩形轮廓。

给出有限对偶的细节。将 $D$ 放宽到 $0\le w_p\le1,\ \sum_B w_p=N$。线性最大值不变。把 $\varphi$ 在一个点归零，有限集上的许可函数构成紧凸多面体。对 (3) 先取 $\varphi$ 的最小值，用有限线性规划对偶交换极大极小。固定 $w$ 后
$$
  \min_{\operatorname{Lip}\varphi\le\epsilon}
         (\sum_B w_p\varphi(p)-\sum_A\varphi)
          =-\epsilon\min_{\gamma}
                  \sum_{P,p}\gamma_{Pp}|P-p| ,
$$
其中 $\gamma\ge0$，行和一，列和 $w$。这就是距离费用的运输对偶，也可在 $A\cup B$ 完全有向图上送流，去环及由三角不等式直接缩路，再写出对偶的边约束。相同位置的供需可原地抵消。于是左边 (3) 的最小值等于
$$
 \max_{\gamma\ge0,\ \sum_p\gamma_{Pp}=1,\ \sum_P\gamma_{Pp}\le1}
                \sum_{P,p}\gamma_{Pp}(y_P-y_p-\epsilon|P-p|).
$$
最大值有整数解。补 $\# B-N$ 条虚行至双随机矩阵，按置换矩阵分解即可。故得 (1)，甚至右端还可加 $c_1\sum_A e(P)$。由 $e(P)\le|P-\pi(P)|$ 得 (2)。$\square$

证明使用的局部估计依次为 [LocalFlux](LocalFlux.md) 的三角形边界相消，[FreeLayers](FreeLayers.md) 的带权格位恢复和 [ConeDepth](ConeDepth.md) 的平面扰动。底层输入为 [RampPacking](RampPacking.md) 的计算机辅助引理及 [PhaseRigidity](../../paths/PhaseRigidity.md) 的方块比较。无需将局部格位分配写成逐点重心权。

## 2. 固定小角内的受方竞争者

取 [ReachReset §1](ReachReset.md) 的有向关系，$S$ 为含非锚的闭合集，$A$ 为非锚。距墙至少三，$n\asymp m^2,\ell\asymp m$。若 $\#A=N,\ hN\le c$，且在 $A$ 上有同一 $F\ge c_0>0$ 使实际归一化得分力满足
$$
        f_i=\frac1n\sum_{k\ne i}\frac{X_i-X_k}{|X_i-X_k|},
               \qquad |f_i+(0,F)|\le c' F                         \tag{4}
$$
（$c'$ 为充分小的固定常数），则有一次同点数、同原间距的可行替换 $Y$，使
$$
 \boxed{\quad
 \frac{\ell}{n}(S_\ell(Y)-S_\ell(X))
       \ge c'' \sum_{i\in S} e_i
                       - C(h N R_A+\sqrt h\,\# S).\quad}          \tag{5}
$$
这里的 $e_i$ 参照同一张格。实际上按 (1) 的单射选择格位，锚取自身参考位，全体平移 $(0,5\sqrt h)$。可行性由 ReachReset §2。按这次配对直接用距离和的凸性和 (2)，$F\le2$，锚的费用和统一平移费用总计至多 $C\sqrt h\,\#S$。即得 (5)。没有将距离和替换成外部势，也没有按连续极限改变受方间距。

若 $S$ 只是从一个固定离格点出发的可达集，$\operatorname{diam} S\le c_2 m$ 且起点距当前晶向切点的单位坐标距离 $\rho\le c_2$，则 [ReachReset (5)](ReachReset.md) 的孔带上对全局最优者有 (4)。确实，力振幅至多 $C(\operatorname{diam} S)/m$，选 $c_2$ 小于由固定孔和 (4) 确定的常数即可。**允许固定、非零的 $\rho$**。不要求孔边在物理坐标下为直线。

**推论 2。** 仍在上述孔带，固定 $\zeta>0,\ \rho\le c_2$。若闭值全局最优者的起点离格 $e_*\ge\zeta$，则任意充分小 $0\le h<\zeta$ 下，其可达集满足
$$
                10+\operatorname{diam} S
                           \ge c_\zeta\min(h^{-1/4},m).            \tag{6}
$$
更精确地，若可达集局限于上述小宏观邻域，则必有
$$
             h N\ge c\quad\text{或}\quad
                 h N R_A+\sqrt h\,\#S\ge c_\zeta .                \tag{7}
$$
证明取反用 (5)，再以 $\# S\le C(10+\operatorname{diam} S)^2$ 得 (6)。在 $h=0$ 时哪怕只有任意小的非零离格，(5) 已排除停止在这个邻域内。

令 $r$ 为 (6) 右边的充分小固定倍。若 $r$ 趋于无穷，且起点距当前连续孔边的物理距离至多 $r/100$，则在 $2r$ 内有一条简单有向路含至少 $c_3 r$ 个 $e_i>h$ 的不同点。仍按 [ReachReset (7)](ReachReset.md) 计净高度，选 $c_2$ 和 $r/m$ 足够小使转角项 $C(\rho r+r^2/m)<r/100$ 即可。此结论对同一点数的多个受方同时有效，可对每个受方独立选取格相位和方向。没有证明有向路上的站点相互接触，或其余边必须承受压力。因而 (5) 是全局最优性排除条件，还不是全局真跳判据。

## 3. 有限核验和常数反例

[tilt_transport.py](../certificates/tilt_transport.py) 在两条夹角六十度的格边坐标 $(u,v)/d$ 上工作。每一步的 $\max(|u|,|v|,|u+v|)/d$ 不小于欧氏距离。用按可用格位逐个更新的子集动态规划检验
$$
                 \max_\pi\sum(2\Delta y-\text{上述距离})\ge0 .
$$
同 [BlockedDepth §3](BlockedDepth.md) 的三个有理族，$(d,r)=(2,7),(3,13),(4,20)$，其中 $u^2+uv+v^2\le r$。全部单位分离非空子集数依次为 $8938,25683,22528$，非全格而等于零的个数依次为 $0,65,121$。枚举族有六重对称，所以只需一法向。核验只用于检查方向和匹配约束。

即使这样，(1) 中的系数也**不能取 $1/2$**。单点 $X=(.5,\alpha/6)$ 挡住恰好 $(0,0),(1,0),(.5,\alpha)$ 三个位。下方最近格位的物理距离为 $7\alpha/6>1$。最大纵深收益 $1/6$，配距至少 $.5$。更精确地取 $X=(.5,1-\alpha)$，下方最近格位距离恰为一，严格挡位时仍不算。故 (1) 对 $h=0$ 的通用常数不超过
$$
          \frac{1/\alpha-1}{\sqrt{1/4+(1-\alpha)^2}} .
$$
本证明只需要固定正系数，不靠样本选择该系数。
