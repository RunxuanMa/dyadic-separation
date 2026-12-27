# 边中点相接时的形状导数与单侧平方根项

用 $Q=[-1/2,1/2]^2$，$M=(1/2,0)$，$a=s^2\in(0,1)$。沿用 [MidpointTransition](../../square/MidpointTransition.md) 的面积阈值 $a_*$。这里有两套归一化，
$$
 R_a=\mathbf1_{H_a}dx,\quad W_a=V_{R_a},\quad \lambda_a=a\tau_a,
 \qquad \rho_a=R_a/a,\quad V_a=W_a/a,\quad
 f(s)=\tfrac12\mathcal E(\rho_a).
$$
记 $V_\xi(x)=\int |x-y|d\xi(y)$，$\mathcal E(\xi)=\int V_\xi\,d\xi$。定义
$$
 \Pi_a=(W_a-\lambda_a)_+/a^2,\qquad
 D(s)=\int_{-1/2}^{1/2}\Pi_a(0,y)\,dy .
$$
$D$ 是 [ContactFlow](../../square/ContactFlow.md) 的中线积分。这里的平方根项出现在**连续极限的二阶导数**中，与有限点数的竖直下折是两个现象。

## 1. 形状导数

令 $\Gamma_a=\{W_a=\lambda_a\}\cap Q$，$d\chi_a=dS/|\nabla W_a|$ 在这段弧上。点号表示对 $a$ 求导。对每个 $0<a<1$，$R_a$ 对连续测试函数可微，$\lambda_a$ 可微，且
$$
 \dot R_a=v_a\chi_a,\qquad v_a=\dot W_a-\dot\lambda_a,\qquad
 \dot W_a=V_{\dot R_a},\qquad
 \int v_a\,d\chi_a=1 .                                             \tag{1}
$$
测度导数弱连续，势导数在 $Q$ 上一致连续依赖于 $a$。不需要事先有 $H_a$ 按面积嵌套。特别地，对任意 $a,b\in(0,1)$，
$$
       \dot\lambda_b-\dot\lambda_a
                =\int v_b v_a\,d(\chi_b-\chi_a) .                 \tag{2}
$$
若水平曲线延伸到 $Q$ 外，$W_a,\dot W_a,v_a$ 仍按同一公式在全平面定义。

**证明。** 在任一内闭区间，$W_a$ 在 $Q$ 的固定邻域内一致强凸，二阶导数连续有界，梯度 Lipschitz。可用 [PopulationThreshold 第 2 节](../../square/PopulationThreshold.md) 的窄条带证明，二阶核在半径 $r$ 内的积分为 $O(r)$。中心是唯一极小点，$\Gamma_a$ 距中心一致为正，梯度有正下界。严格凸性使整条等势线与四边相交于有限多个点。

先证 $L=\|R_b-R_a\|_{\rm TV}=O(|b-a|)$。有 $\|W_b-W_a\|_\infty\le\sqrt2 L$，并且
$$
                    |\lambda_b-\lambda_a|\le C(L+|b-a|).
$$
后者先只换势，用一致范数控制等面积分位数，再只换面积，用正反势带面积估计，见 PopulationThreshold (5)、(10)。也可从达到更高势区域的一族射线积分得到所需下界，内闭区间使这些射线的总角宽有正下界。令 $\xi=R_b-R_a,\ d=b-a$。两边阈值的符号及势带面积上界给
$$
      c L^2\le\int[(W_b-\lambda_b)-(W_a-\lambda_a)]\,d\xi
                 =\mathcal E(\xi)-d(\lambda_b-\lambda_a).
$$
对 $\xi-d\delta_0$ 用距离核条件负定性，有 $\mathcal E(\xi)\le C|d|L$。这证明所需的 Lipschitz 界，梯度差也至多 $L$。

取差商收敛子列，测度用弱拓扑，势在有界集上一致。写 $z_a(\theta)=r_a(\theta)e_\theta$ 表示**未裁到方形的**水平曲线，$e_\theta=(\cos\theta,\sin\theta)$。在每条射线上，$r_b-r_a=O(|d|)$，以 $d$ 除后沿子列一致趋于 $-v_a(z_a)/\partial_r W_a(z_a)$。这是水平集方程和径向导数正下界的直接结果。整条曲线有界，前述正则性可在包含它的固定大圆盘上使用。极坐标下在 $r_a$ 到方形边界之间取非负长度的积分，逐射线取导并用支配收敛，对几乎每个角都没有边界并列，故
$$
             d\chi_a=\mathbf1_{\{z_a\in Q\}}
                     \frac{r_a\,d\theta}{\partial_r W_a(z_a)} .
$$
这就给出 (1)。如有两个解，取差 $\zeta=w\chi_a$，总质量为零，且 $V_\zeta=w+$ 常数。于是 $0\ge\mathcal E(\zeta)=\int w^2d\chi_a$，得到唯一性。对 $a$ 变化的序列由相同支配收敛得 $\chi_b\to\chi_a$，差商界给导数有界，任何极限仍解 (1)，故连续。最后在 $\int\dot W_b\,d\dot R_a=\int\dot W_a\,d\dot R_b$ 中用 (1)，即得 (2)。

## 2. 接触时的两种量级

下标 $*$ 表示 $a=a_*$，$s_*=\sqrt{a_*}$。令
$$
   A=\partial_1 W_*(M)>0,\qquad B=\tfrac12\partial_{22} W_*(M)>0,
             \qquad v=v_*(M)>0 .
$$
$v$ 的严格正性来自 [MidpointTransition (2)](../../square/MidpointTransition.md) 的左侧线性界与 (1) 的双侧可微性。设 $d=a-a_*$。则
$$
 \begin{split}
 D(s)&=0\quad(d\le0),\qquad
 D(s)=\frac{v^2}{A a_*^2}d^2+o(d^2)\quad(d\downarrow0),            \tag{3}\\
 \dot\lambda_a-\dot\lambda_*
     &=-\frac{8v^2}{A}\sqrt{\frac vB}\sqrt{-d}
                      +o(\sqrt{-d})\quad(d\uparrow0),              \tag{4}\\
 \dot\lambda_a-\dot\lambda_*&=O(d)\quad(d\downarrow0).
 \end{split}
$$

**证明。** 在边中点附近，用向内深度 $u=1/2-x_1$ 和切向坐标 $y=x_2$，
$$
 W_a(x)-\lambda_a=v d-Au+By^2+o(|d|+|u|+y^2).
$$
沿中线在两个端点积分正部，正部的长度各为 $(v/A)d+o(d)$，得到 (3)。应用 (2)，先暂时把 $\chi$ 的两条曲线都延伸到方形外。这个未裁差只给 $O(|d|)$，因为半径、梯度在对应点处差为 $O(|d|)$，$v_a,v_*$ 一致有界且对空间变量一致 Lipschitz，后者由 $\dot R$ 的总变差界得到。$a\ge a_*$ 时曲线都在方形中。$a<a_*$ 时，除四个边中点邻域外也无需裁掉。每处删去的弧之切向投影长度为 $2\sqrt{-vd/B}+o(\sqrt{-d})$，由局部展开和墙上严格凸性。这里 $dS/dy\to1$，$v_a v_*/|\nabla W_a|\to v^2/A$ 一致成立。四段相加得 (4)。

## 3. 最优值二阶导数

$f$ 在 $0<s<1$ 为 $C^2$，而且
$$
  f'(s)=\frac2s(\lambda_a/a-2f(s)),\qquad
  f''(s)=4\dot\lambda_a/a-4\lambda_a/a^2-5 f'(s)/s .              \tag{5}
$$
第一式用 $\frac d{da}\mathcal E(R_a)=2\lambda_a$，因 $\dot R_a$ 在水平线上且总质量一，第二式直接微分。因此
$$
 f''(s)-f''(s_*)=
 \begin{cases}
 -\dfrac{32v^2}{A a_*}\sqrt{v/B}\sqrt{a_*-s^2}
                       +o(\sqrt{a_*-s^2}), &s\uparrow s_*,\\
 O(s^2-a_*), &s\downarrow s_* .
 \end{cases}
$$
特别地，$f$ 在此处不具有有限三阶导数。

由 [CornerConvexity](CornerConvexity.md) 和离散最优值收敛，$f''(s_*)>0$，故极限的强凸区间实际延伸到中线已有正过流的一侧。这一点并不排除该侧离散最优值出现真跳或下折。
