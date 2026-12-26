# 用矩形内的交错格改进多点删点界

沿用[多点删点判据](MedianGain.md)的记号。$Q$ 是单位正方形，$T_{n+1}\le t<T_n$，严格间距大于 $t$ 的容量为 $n$。点数为 $n$ 的构型 $Y$ 按到几何中位点 $m_Y$ 的距离从小到大编号，写 $d_i=|y_i-m_Y|/t$，$\alpha=\sqrt3/2$。令
$$
 B_1=1,\qquad B_2=2.4198,\qquad
 B_r=4.6698+\sum_{i=4}^r\left(1+\sqrt{\alpha(i-1)/\pi}\right)^2
 \quad(r\ge3).
$$
以下结论对前三项的任意固定改动均成立。

## 1. 结论

**定理。** 设 $r\to\infty$ 且 $r\le K/t$，其中 $K$ 为任意固定常数。若 $Y$ 是闭约束构型，且间距至少为 $t$ 的最大点数为 $n+b$，$b=o(\sqrt r)$，则充分大时
$$
 \boxed{\qquad \sum_{i\le r} d_i^2\le B_r-\frac{r^{3/2}}{200}.\qquad} \tag{1}
$$
若 $Y$ 属于右迹，则 (1) 无须任何闭容量假设。更一般地，当 $b=O(\sqrt r)$ 时，(1) 右端只需加上 $(\alpha/\pi)br$。因此要让平方和达到 $B_r$，充分大时必须有 $b>0.018\sqrt r$。这几条几何结论甚至允许 $r=o(t^{-2})$，此时仍有 $t\sqrt r\to0$。

特别地，在闭容量为 $n+O(1)$ 的端点上，[多点判据](MedianGain.md)式 (3) 在 $r\to\infty$ 时不会给出正下界，即使候选删去最近 $r$ 点后恰好取到 $G_r(t)$，使得分亏损 $e_r$ 为零。事实上其余误差 $O_K(r^2 t\log(1/t))=o(r^{3/2})$。这也给出对严格竞争者更强的上界，令 $\kappa=\log(1+\sqrt2)$，$c_D$ 如该文，则
$$
 F_n(t+)\le G_r(t)+\frac{\kappa}{\alpha}
 \left(B_r-\frac{r^{3/2}}{200}\right)+c_D t r^{5/2}
 +O_K(r^2t\log(1/t)).
$$
这里排除的是原有判据在大 $r$ 时的充分条件。固定 $r$ 的检验和实际得分是否跳跃仍待判断。

## 2. 矩形内缩后的点数

把 $m_Y$ 平移到原点，长度除以 $t$。记 $R=\sqrt{\alpha r/\pi}$。由[中位点估计](CrossScore.md)，原单位下 $m_Y=O(t)$，因此所用的半径 $O(R)$ 的区域都在方形内。

对任意 $0\le s\le1$，取中心矩形，两个边长为 $2R\sqrt{s},2R\sqrt{1-s}$。沿较长边作为横轴，以下只写 $s\in[1/2,1]$ 的情形，另一半交换两轴。记
$$
 w=2\sqrt{s},\quad h=2\sqrt{1-s},\quad
 W=Rw-2,\quad H=Rh-2 .
$$
取闭矩形，删去其中全部旧点，再把新点放在四边各内缩一的矩形中。所有外部旧点与新点的距离都严格大于一。因此若内缩后能放入 $P$ 点，原矩形中的点数 $N(s)$ 至少为 $P-b$。先对闭容量证明。严格容量的情形将在本节末处理。

忽略 $H\le2$ 的区间，它的长度为 $O(R^{-2})$，在最终的矩形点数积分中可造成的误差为 $O(1)$。令
$$
 M=\lfloor2W\rfloor,\quad k=\lfloor H/\alpha\rfloor,\quad
 u=\{2W\},\quad f=1-\{H/\alpha\},\quad
 q=\frac1{2\alpha},\qquad c=\frac1{8\alpha^3}=\frac1{3\sqrt3}.
$$

**基本排布。** 在 $0\le i\le M,\ 0\le j\le k$ 中取 $i+j$ 为偶数的格点 $(i/2,j\alpha)$。其点数至少为
$$
 \frac{(M+1)(k+1)}2
 =\left(W+\tfrac{1-u}2\right)(H/\alpha+f)
 \ge WH/\alpha+R\big(wf+qh(1-u)\big)-O(1).
 \tag{2}
$$

**多放一排。** 对 $j=0,1,2$，改用 $M-j$ 个水平步、$k+1$ 个竖直步。水平步长 $v=W/(M-j)$，竖直步长 $\sqrt{1-v^2}$，仍取下标和为偶数的点。这里 $v=1/2+O(1/R)\ge1/2$，两种步长均至少为 $1/2$。斜边长为一，同排和同列也满足间距。由平方根函数的切线界，
$$
 \alpha-\sqrt{1-v^2}
 \ \ge\ \frac{v-1/2}{2\alpha}
 =\frac{u+j}{4\alpha(M-j)}
 \ \ge\ \frac{u+j}{8\alpha W}.
$$
因 $k+1\ge H/\alpha$，故
$$
 f<c\frac{H}{W}(u+j)
 \quad\Longrightarrow\quad (k+1)\sqrt{1-v^2}<H . \tag{3}
$$
与 (2) 最左端的下界相比，新点数至少多出
$$
 \frac{(M-j+1)(k+2)-(M+1)(k+1)}2
 = R(w-jqh)+O(1).
$$

按 (3) 取第一个可行的 $j$。$j=0,1$ 都有正的主项。$j=2$ 只在 $s\ge3/4$ 时使用，此时 $h/w\le1/\sqrt3$，所以 $w-2qh\ge w/3$。记 $\theta=cH/W$，上述选择保证
$$
 \begin{aligned}
 N(s)&\ge WH/\alpha+R\big(wf+qh(1-u)+L(s,u,f)\big)-b-O(1),\\
 L(s,u,f)&=w\mathbf1_{\{f<\theta u\}}
  +(w-qh)\mathbf1_{\{\theta u\le f<\theta(u+1)\}}\\
 &\hspace{15mm}+\frac{w}{3}\mathbf1_{\{s\ge3/4,\ \theta(u+1)\le f<\theta(u+2)\}} .
 \end{aligned} \tag{4}
$$

对严格可行的 $Y$，除去有限个 $s$ 使 $2W$ 或 $H/\alpha$ 为整数。基本排布横纵都有余量，可以略微同时放大。多放一排时 (3) 的结论严格，且 $v>1/2$，可以先略减 $v$ 并相应增加竖直步长，再同时略微放大。这样新点间距也严格大于一，故 (4) 对几乎所有 $s$ 成立并可取 $b=0$。

## 3. 联合取整相位的积分

在 $[1/2,1]$ 上，当 $R\to\infty$ 时，$(s,u,f)$ 的积分趋于对 $s$ 和两个独立的 $[0,1]$ 均匀变量的乘积积分。这里 $s$ 用原来的长度测度。事实上，对任意非零整数频率对 $(p,l)$，指数相位去掉常数和 $2\pi R$ 后为
$$
 4p\sqrt{s}-\frac{2l}{\alpha}\sqrt{1-s}.
$$
其导数在内部至多有一个零点。先去掉端点和零点的任意小邻域，在余下区间上对任意光滑权作分部积分，积分趋于零。用三角多项式逼近连续周期函数，再以连续函数夹逼不连续集测度为零的有界分段连续函数，得到所需结论。$H/W=h/w+O(1/R)$ 一致成立，故 (4) 的阈值可在极限中换成 $\theta_0=ch/w$。确实，先把各分界面加厚固定的 $\varepsilon$，使用刚证的积分极限，再令 $\varepsilon\downarrow0$ 即可。$H\le2$ 的端点区间不影响极限。

因 $3c<1$，(4) 中关于 $f$ 的三个区间长度依次是 $\theta_0 u,\theta_0,\theta_0$，第三个还须有 $s\ge3/4$。对 $u,f$ 平均，再将两半区间相加，得到 (4) 中乘 $R$ 的系数的积分下界
$$
 \begin{aligned}
 J&=\int_{1/2}^1\left(w+qh+c\left(3h-2q\frac{h^2}{w}\right)\right)\,ds
       +\frac{2c}{3}\int_{3/4}^1 h\,ds\\
 &=I_0+q I_1+c(3 I_1-2q I_2)+c/9,\\
 I_0&=\tfrac43(1-2^{-3/2}),\quad I_1=\tfrac43\,2^{-3/2},
 \quad I_2=4(1-1/\sqrt2)-I_0 .
 \end{aligned} \tag{5}
$$
这里 $I_0,I_1,I_2$ 分别是 $w,h,h^2/w$ 在半区间上的积分。由
$I_0>0.8619,\ I_1>0.4714,\ I_2<0.3097,\ 0.577<q<0.578,\ c>0.192$
直接得到 $J>1.358$。又 $\int_0^1 wh\,ds=\pi/2$，$\int_0^1(w+h)\,ds=8/3$，其中在另一半交换两轴。代入 (4) 得
$$
 \int_0^1 N(s)\,ds\ \ge\
 \frac{\pi R^2}{2\alpha}
 -\left(\frac{16}{3\alpha}-J+o(1)\right)R-b . \tag{6}
$$

## 4. 从矩形计数到半径平方和

对坐标为 $(x,y)$ 的每个点，有精确恒等式
$$
 (R^2-x^2-y^2)_+
 =R^2\int_0^1
 \mathbf1_{\{|x|\le R\sqrt s,\ |y|\le R\sqrt{1-s}\}}\,ds .
$$
故 (6) 乘 $R^2$ 就是 $\sum_i (R^2-d_i^2)_+$ 的下界。另一方面，半径 $D$ 内的点数至多为 $\pi(D+1)^2/\alpha$，由[子胞元面积](SurfaceExchange.md)即得。下界为 $\pi(D-1)^2/\alpha-b$，由删去盘内点并在内缩一的盘中用平移三角格取平均得到，这里取 $D$ 在 $R$ 附近。严格情形取 $b=0$ 并令格距从上方趋于一。因此
$$
 d_r=R+O(1),\qquad \#\{i:d_i\le R\}=r+O(R).
$$
把正部求和换成前 $r$ 项的带符号求和，涉及 $O(R)$ 个半径在 $R+O(1)$ 内的点，总误差为 $O(R^2)$。由 $r=\pi R^2/\alpha$ 得
$$
 \sum_{i\le r} d_i^2\le
 \frac{\alpha r^2}{2\pi}
 +\left(\frac{16}{3\alpha}-J+o(1)\right)R^3+bR^2 .
$$
而直接累加定义中的 $B_r$ 给出
$$
 B_r=\frac{\alpha r^2}{2\pi}+\frac{4\pi}{3\alpha}R^3+O(r).
$$
利用 $0.866<\alpha$ 和 $3.14159<\pi<22/7$，有
$$
 \left(J-\frac{16-4\pi}{3\alpha}\right)
 \left(\frac{\alpha}{\pi}\right)^{3/2}
 >(1.358-1.322)\cdot0.144>1/200 .
$$
[有理数核验](../../scripts/check_median_gain.py)给出上述数值界。这里 $bR^2=(\alpha/\pi)br$，当 $b=o(\sqrt r)$ 时可吸收到余项中。这证明了 (1) 及其推广。若平方和达到 $B_r$ 而 $b\le0.018\sqrt r$，就与 $\pi/(200\alpha)>0.018$ 矛盾。对于右迹构型，由严格可行逼近和几何中位点的连续性取极限即可。中位点的连续性来自紧性、距离和的一致收敛和极小点的唯一性。
