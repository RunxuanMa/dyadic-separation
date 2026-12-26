# 有限和给出的权重二阶差分

下述证明对应 [Curvature.lean](lean/Curvature.lean) 的 `weightBound`。记号取自[有限格方程](FiniteFour.md)。这里使用 $M,k,N=2Mk,X=2Lk,h=N/2,\alpha=Lk,\beta=1-\alpha$。令 $a=39/(8k)$，$b=(1+2t/N)k/M$。对 $j\ge3$ 有 $0<b<0.58$。

## 1. 未经可行性筛选的权重

在任意相位 $m$ 计算试算构型关于参考格的一阶得分，乘以 $-k$ 后记为 $W_1(m)$。[余项估计](lean/TaylorScore.lean)在所有 $m$ 上一致给出
$$
               W(m)\le W_1(m)\le W(m)+o(1).
$$
设 $\phi(x,y)=\alpha x+\beta y$，$\omega(u)=(2((u-1)\bmod h)+1-h)/N$。取
$$
 g(i,l)=\mathbf1_{i-l\equiv0\bmod 2}
   \frac{i/M+b l/k}{\sqrt{(i/M)^2+(l/k)^2}}, \qquad g(0,0)=0 .
$$
[同时反射两层](lean/RectScore.lean)得到精确公式
$$
 W_1(m)=-kS(X_{\rm ref})+\lambda F(m),\quad
 \lambda=2kaA/(Mk),\quad
 F(m)=\sum_{x,r=0}^M\sum_{y,d=0}^k
 g(x-r,y-d)\omega(\phi(x,y)-m).
$$
矩形包含两端。墙和角点已按反射重数计算。

## 2. 二步消去与余项

[平移公式](lean/Boundary.lean)用到
$$
 \sum_{i=0}^{w}(f(i-2)-f(i))=f(-2)+f(-1)-f(w-1)-f(w).
$$
把 $x,r$ 同时减二，波的参数等价于 $m$ 加 $X$。把 $y,d$ 同时减二，等价于 $m$ 加 $2-X$。对负混合差分分别先消目标、再消源，得到四项。仅一项同时固定两个目标坐标，记为 $C(m)$，含下文的十六个角项。

[横向二阶差分](lean/Mixed.lean)多出的修正来自 $\omega(u-2)-\omega(u)$。常数 $-4/N$ 恰被消去。余下的两个剩余类在 $D_M(m),D_k(m)\ge40$ 时至多给出两个目标，且不碰目标边界。[修正项](lean/Sparse.lean)绝对值至多 $16(k+1)$。

对其余三项各取一个自由的目标指标。沿线投影的[隔步变差](lean/Variation.lean)至多为 $12$。把系数加二后和常数二分别求和，利用[波的均值和二步平移](lean/WaveLine.lean)，每一和在相位加两倍方向步长时改变量至多为 $28$。当 $M,k\ge10^{55}$ 时，对 $s=\alpha,\beta$ 均存在整数 $q,p,r$ 满足
$$
 |q|\le10^{17},\quad 2qs=hp+r,\quad 10^{-16}h\le r\le10^{-15}h .
$$
[整数证明](lean/Rotation.lean)由 $M^2+39=3k^2$ 与 $3784796725797431^2-3\cdot2185153408467161^2=-2$ 给出。故任意正向相位差模 $h$ 可用至多 $10^{33}$ 步带符号平移和小于 $r$ 的正余量表示。利用波的单侧斜率和整周期均值，得到[长度 $w+1$ 的行和](lean/Oscillation.lean)绝对值至多 $2(10^{35}+(w+1)/10^{14})$。于是[合计](lean/BorderError.lean)
$$
 |F(m+X)+F(m-X)-2F(m)-C(m)|\le10^{-10}n .
$$

## 3. 角项的符号与大小

置
$$
 H(w,v)=\frac w2\sum_{i=0}^v(\sqrt{1+(i/v)^2}-i/v),\qquad
 C_x=H(M,k),\quad C_y=H(k,M),\quad D=C_x-b C_y .
$$
[逐条线](lean/Radial.lean)对径向函数用切线不等式，把隔点投影和夹在两个端点差之间。相邻两个端点恰有一个满足奇偶条件。目标在任一角附近两步内时，单线误差至多为 $8$。因此 [角上的系数](lean/Corner.lean)以误差至多 $8(M+k+2)$ 等于 $\pm C_x\pm b C_y$，左和下取负。对 $0\le u\le1$ 用
$$
 .9-.6u\le\sqrt{1+u^2}-u\le1-u/2
$$
配对 $u$ 与 $1-u$ 后得 $0.59n\le C_x,C_y\le0.75n$，从而 $D\ge0.15n$。见 [Mass](lean/Mass.lean)。

把每个角项的目标写成墙坐标加 $(t',u')\in\{-2,-1,0\}^2$。在离墙条件下，波可精确写成 $\omega(\alpha(t'-u')-m)+2u'/N$。[合并十六项](lean/Pulse.lean)后，主项为
$$
 D\left(\omega(X-m)-\omega(-X-m)+
 2(\omega(\alpha-m)-\omega(-\alpha-m))\right)-16C_x/N .
$$
最后一项非正。由[剩余类计算](lean/LabelBound.lean)，对允许的标签 $d$，括号中的值至多为 $8X/N-d\le2.2015-d$。角项和其余项的误差可以吸收到 $0.0003D$。因此
$$
 W_1(m+X)+W_1(m-X)-2W_1(m)\le(2.2018-d)\lambda D,\qquad \lambda D\ge4 .
$$
再用第 1 节的一致余项得到 $W$ 的常数 $2.202$。[无限性归约](lean/Curvature.lean)现只要求严格竞争者的相邻两项比较。该比较仍是前提。
