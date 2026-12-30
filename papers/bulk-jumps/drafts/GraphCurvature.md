# 暂存推导，按接触图估计反压力曲率

**状态**　2026-12-30 暂停时的工作草案。以下计算尚未独立核验，未列入 Results。只研究固定正孔的第一深窗，不预设有跳。

## 1. 一个电导选择

沿用 [PressureDrift (3)](../proofs/PressureDrift.md) 的正则点和归一化荷载 $\pi=l/B$，$\ell=m-Eg^2/2$。固定全部当前贴墙标记。对当前接触上任意非零权重 $\omega\ge0$ 写
$$
 L=\sum_e\omega_e,\qquad
 C=\min_{Z\ \text{满足边长一的墙等式}}\mathcal E_\omega(Z),\qquad
 H=L-\ell^2 C .
$$
这里墙等式只固定法向坐标，不限制点对。$C$ 是 [ScoreCapacity (4)](../proofs/ScoreCapacity.md) 的两方向电导和。取极小元 $Z$，则 $X-\ell Z$ 的能量为 $H$。设 $V=dX/d\ell$，$V-Z$ 在各墙标记的对应法向坐标为零，故
$$
 0=\mathcal E_\omega(X,V)=\ell C+
                  \mathcal E_\omega(X-\ell Z,V-Z).
$$
左端用正则开段内活跃行不变。预期 $C>0$ 时必有 $H>0$，并有
$$
        \mathcal E_\omega(V)\ge C+\ell^2 C^2/H=LC/H .
$$
$C=0$ 只给零下界。考虑在 $\sum_j\omega_j\le\pi$ 下取有限族 $\sum_j L_j C_j/H_j$ 的上确界 $\Gamma$。由 [InversePressure (1)](../proofs/InversePressure.md) 应有 $T\ge g^2s^2\Gamma/2$，其中 $s=e'(y)$，$T=ds/dy$，$y=-S/(mn)$。

## 2. 两个待查的等价或有限尺度公式

* 用 $LC/H=\sup_{a>0}((\ell+a)^2 C-L)/a^2$。猜测 $\Gamma$ 等于非负 $\tau_e$ 的最小费用 $\sum\pi_e\tau_e$，要求对每个 $a>0$ 都存在一组边长 $\ell+a$ 的墙等式位置，且每条所用边满足 $|\Delta Z_e|^2\le1+a^2\tau_e$。应先去掉 $\pi_e=0$ 的点对行，再核查有限维凸对偶、退化和可达性。不同 $a$ 允许不同位置。
* 对较小物理边长 $\ell-\eta$ 的任意可行 $Y$，外推 $(1+r)X-rY$，$r>0$，墙标记向外，逐轴截断后不会增长边长。记 $P=\mathcal E_\omega(Y)-L\ge0$。候选界为
$$
 \mathcal E_\omega(Y-X)\ \ge\
 \sup_{r>0}\frac{(\ell+r\eta)^2C-L+rP}{r(1+r)} .
$$
需检查墙松开量怎样与 PressureDrift (4) 中的 $J_Y$ 一起付费，特别是最优构型更换、重标号和跳点右迹。不要把正则开段上的导数当成跨越换支的积分公式。

## 3. 恢复核验的重点

先用一条折链、两条长度不同的平行链和有公共边的链检验。再看能否对 [DeepProjection (11)](../proofs/DeepProjection.md) 中余下的正则得分给不乘折点数的损失上界。只对完整 $m$ 步链代入电导，预计只能给常数量级的对数压力衰减，尚不足以证明开窗内部存在真跳。
