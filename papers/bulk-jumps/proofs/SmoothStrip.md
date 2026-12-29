# 保留位移积分的中带修正

用 [MovingTest](MovingTest.md) 的记号和公共参考格。在与方形水平墙有固定正间隔的中带，构造一个满足三向投影的平滑场，同时保留总位移积分。孔的空间余量为 $\delta=m^{-\gamma}$，平滑尺度取 $\rho=\delta^2$。实际保留排的水平扣宽另行处理。

设 $1/10<\gamma<1/6$，取
$$
 0<\eta<\min(.001,(1-6\gamma)/10),\quad
 P_0=m^\eta\delta^{-3},\quad w=(y-1/2)/s,\quad \xi=x-1/2,
 \quad D=\max_K|w|.
$$
在标号上用 $w=j/(2m)-k/(4m)$，与 $P/m$ 差 $O(m^{-2})$。选一个非负光滑的单位质量核 $\phi$，支撑在单位圆盘，关于两轴均偶。下文的核对 $(x,y)$ 使用，在 $(x,w)$ 中按线性变换改写。

**引理 1**　对 MovingTest 定理 1 的源构型，在
$$
     \mathcal D=\{0\le x\le1,\ |w|\le .04,\
                  \operatorname{dist}((x,y),K)\ge 60\delta\}
$$
及相对稍大邻域存在场 $(U_c,V_c)$。有
$$
 \begin{gathered}
  \partial_x U_c\ge0,\qquad
              (\partial_w\pm\partial_x)(V_c\pm U_c/s)\ge0,\\
  U_c(0,w)=U_c(1,w)=0,\qquad U_c=0\quad(|w|\ge D+12\delta).
                                                                    \tag{1}
 \end{gathered}
$$
投影沿整段积分即可使用。该场上确界 $O(\delta^{-2})$，一阶导数上界 $O(\delta^{-2}/\rho)=o(m)$，且
$$
        \|(U_c,V_c)-\phi_\rho*W\|_{L^1(\mathcal D)}=o(1).
                                                                    \tag{2}
$$
更精确地，竖分量是在下述反射网插值的卷积上加了一个只依赖 $w$ 的函数，单调不减，介于零与
$$
                   C P_0/(m\rho)=o(\delta)                         \tag{3}
$$
之间。任取固定 $\omega>0$，可要求 $|w|\ge D+\omega/2$ 的竖分量由 $C_\omega$ 控制，常数依赖 $\omega$。

## 1. 只用长排的网

先在离 $K$ 至少 $\delta/20$ 的区域用 MovingDisks 的标号与估计，所用邻域预留缓冲。另在 $|w|\ge D+\omega/3$ 和靠竖墙固定宽度内用固定余量估计，两套标号一致，遇额外固定余量盘也填零。所有例外盘可先增厚十。由 [MovingTest (4)](MovingTest.md)、[RowIslands (5)](RowIslands.md)，令 $W=(U,V)$ 指以 $g$ 为单位的实际位移。任一良好格步 $e$ 的负投影损失满足
$$
     (-e\cdot\Delta W)_+\le g|\Delta W|^2/2,\qquad
                   \sum_{\rm good} g|\Delta W|^2
                     \le C\delta^{-3}\log(2m).
$$
改成跨盘填零时，边界步共有 $O(m^\eta/\delta)$，每步 $O(\delta^{-2})$。故总负投影损失为 $O(P_0)$。

墙上的横向约束只在**长排**上使用。先把两竖墙标号 $i=0,2m$ 的 $U$ 置零，保留其 $V$。对从左墙指向内部的步，这使横投影增加或不变，由原 $U\ge0$。右墙同理，原 $U\le-\sigma/g$。有填零时墙符号仍成立。然后关于竖墙令 $U$ 奇延拓、$V$ 偶延拓，短排也按此反射。用固定多个镜像。斜步至多在墙上有一个端点，保持上述负投影和界。水平步只计长排，长排横步经过镜面时有墙标号可用。这里**不对短排跨镜横步使用分离**。

在长排标号中再固定 $i+j$ 的一个允许的模四余类。相邻的三角网步为 $(4,0),(\pm2,2)$ 及其反向，按半步标号书写。每步拆成两个原同向步，前者用长排，后者经过短排。故对这个二倍网，负投影和仍为 $O(P_0)$，不需中间点也留在子网内。子网关于 $x=0,1$ 对称，因为 $i$ 为偶数。分片仿射插值为 $(U_a,V_a)$，下标 $a$ 在本篇仅表仿射。两墙上的 $U_a$ 为零，包含墙切过水平边中点的情形。在离孔 $\ge\delta/10$ 的可用带中
$$
 \int f\le C P_0/m,\qquad
 f=(-\partial_x U_a)_++
           \sum_{\pm}\big[-(\partial_w\pm\partial_x)
                                         (V_a\pm U_a/s)\big]_+ .  \tag{4}
$$
每块三角形的上述三个导数就是各自边投影差乘 $O(m)$ 的正系数，面积 $O(m^{-2})$。镜面置零的横移积分成本为 $O(1/m)$，因靠墙用固定余量。子网插值与原格基本胞在内部相差的 $L^1$ 范数为 $o(1)$，用有界步数的邻点路径及 MovingTest §2 的总变差。固定余量处额外填零的盘数也满足同一误差界。

## 2. 沿高度积分的修正

在所需带的稍大邻域工作，$f$ 从 (4) 的可用处向外填零。令 $(U_0,V_0)=\phi_\rho*(U_a,V_a)$，$F=\phi_\rho*f$。需要的导数不等式在距 $K$ 至少 $\delta$ 处成立到负误差 $F$。记 $J(w)=\int f(x,w)\,dx$，横向积分含镜像。存在非负函数 $d(w)$，满足
$$
 \begin{split}
  d(w)&=C\rho^{-2}\int_{|v-w|\le2\rho} J(v)\,dv,\qquad
       \int d(w)\,dw\le C' P_0/(m\rho),\\
 \sup_x F(x,w)&\le d(w),\quad
      \int F(x,w)\,dx\le \rho d(w),\quad
      \int|\partial_w F(x,w)|\,dx\le d(w).
 \end{split}                                                       \tag{5}
$$
这里用的是**横向积分**的核导数界 $O(\rho^{-2})$。若要光滑可用固定光滑函数放大示性核。

在 $|w|\ge D+10\delta$ 处，卷积所用的每个水平全截面都在可用范围内。由两端 $U_a=0$，这些截面上 $\sup_x|U_a(x,v)|\le C J(v)$。所以
$$
             \|U_0(\cdot,w)\|_\infty\le C\rho d(w),\qquad
             \|\nabla U_0(\cdot,w)\|_\infty\le C d(w) .           \tag{6}
$$
在 $|w|\le D+12\delta$ 处，$\mathcal D$ 不交 $x=1/2$，因为中线距孔至多 $12s\delta$。左右两侧分别令 $x_*=0,1$，取
$$
                U_1=U_0+\int_{x_*}^x F(u,w)\,du.
$$
$\partial_x U_1\ge0$，在相应的墙为零，因卷积保持反射。修正的模至多 $\rho d(w)$，两个导数由 $C d(w)$ 控制。取平滑截断 $\chi(w)$，在 $|w|\le D+10\delta$ 为一，$|w|\ge D+12\delta$ 为零，导数模至多 $C/\delta$。置 $U_c=\chi U_1$，截断为零处直接定义为零。由 (5)–(6) 有
$$
          |U_c-U_0|\le C\rho d(w),\qquad
                     |\nabla (U_c-U_0)|\le C d(w).
$$
两侧定义无需在孔中接合。取 $V_c=V_0+C_5\int_{-\infty}^w d(v)\,dv$，用足够大的固定 $C_5$ 即得 (1)。因为 $m^{\eta-1}\delta^{-6}\to0$，(3) 成立。由 $d(w)\le C P_0/(m\rho^2)$ 得一致上界和导数界。卷积与原延拓之间的误差已在 §1 处理，反射代替零延拓只涉及 $O(\rho)$ 宽度的墙带且用固定余量界。于是 (2) 成立。$\square$

**使用范围。** 在 $\mathcal D$ 内有端点时，要沿边积分还需整边在定义域内，下文实际取距孔至少 $80\delta$ 的端点。投影不等式不承担长排的全宽扣减，后者需另作离散弯折。
