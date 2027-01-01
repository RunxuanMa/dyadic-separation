# 全取项可以在真实接触网中由零转正

这里检验 [TailMotion (1)](TailMotion.md) 的全取项能否再用同向的 $X^*$ 吸收。取局部二维格片，所有点对分离，所有边力都在真正的单位接触上，所有内点精确平衡。下例有 $X^*=0$ 的一段，紧接着 $X^*$ 作线性增长。反例只针对**局部无体力平衡**。它使用外部传入的力，未实现整方形。更重要的是，[NormalSeams](NormalSeams.md) 将从真实得分排除它在任一斜晶向内段上的出现。

## 1. 结论

记 $s=\sqrt3,\ \alpha=s/2$。取任意 $mg\to G\in(0,\infty)$，任意固定振幅 $b>0$，取 $L>0$ 使 $GbL\le1/200$。$b$ 与孔面积无关。参考格点 $(q-j/2,\alpha j)$，实际点 $X_{q,j}$ 与它相差 $g(su,v)$，在固定的开平行四边形
$$
                0<q/m<L,\qquad -L<j/m<L
$$
及若干格缓冲内构造，所有 $|u|+|v|$ 一致有界。横向沿 $q$ 增加，称作 $H$，另外两个向上晶向记为 $A_0=(1/2,\alpha)$、$B_0=(-1/2,\alpha)$。力均非负，任意直线的法向截力局部一致有界。

在 $j/m=0$ 这条线上用 [OrderedMarks (4)](OrderedMarks.md) 的名次，$x=(q-j/2)/m$。令
$$
     \varepsilon=b/10,\qquad d=b/50,\qquad
     \theta=4/5,\qquad \rho=(4-3\theta)Gb,\qquad
     k=2Gb^2-\rho(b+2d)=.336\,Gb^2 .
$$
则可实现以下极限，按 [TailMotion §1](TailMotion.md) 的定义从下侧开始累计。
$$
 \begin{split}
   D&=3b/2+2\varepsilon/s-d,\qquad J=D+b+2d,\\
   m_+=m_-&=-1,\qquad d\Lambda=\rho\,dx,\qquad p=2Gb^2,\\
   K(x)&=k(x-L/2),\qquad X^*(x)=\max(0,K(x)).
 \end{split}                                                       \tag{1}
$$
因此就算没有截力原子，$\partial_x X^*\le f X^*\,dx$ 也未必对某个局部可积函数 $f$ 成立。事实上在 $L/2$ 右侧须有 $f\ge1/(x-L/2)$。而 $\partial_x X^*=p-\rho(J+m_+D)$ 在该半段精确取等。这里 $Y^*$ 始终为正，[TailFlux (1)](TailFlux.md) 中依赖两个方向累计量的界仍成立。

## 2. 点位及分离

设 $h=gb,\ c=\sqrt{1-h^2}$，在 $j=0,1,2,3$ 四排取
$$
 \begin{split}
     E_1&=(c,-h),\quad B_1=(-c/2+\alpha h,\alpha c+h/2),\\
     A_1&=E_1+B_1,\quad E_2=(c,h),\\
     X_{q,j}&=(qc,h\mathbf1_{q\ {\rm 奇}})+j B_1 .
 \end{split}
$$
$E_1,B_1,A_1$ 是参考的三向作同一旋转。横步交替为 $E_2,E_1$，均为单位。向上同号 $q$ 的边为 $B_1$。向上增一号的边从奇号起是 $A_1$，从偶号起是 $A_1+(0,2h)$，长度严格大于一。

取单位向量 $B(z)=(-1/2+z,\sqrt{1-(-1/2+z)^2})$，用两列小参数 $\delta_i,\delta'_i$，初值 $-\varepsilon g,\varepsilon g$。在两个接缝排上先指定
$$
 \begin{split}
   Y_i=X_{2i,-1}&=X_{2i,0}-B(-\delta_i),\\
   Z_i=X_{2i+1,4}&=X_{2i+1,3}+B(\delta'_i).
 \end{split}
$$
分别要求相邻的两个 $Y$、两个 $Z$ 相距二。其余格点为相应中点。两个递推都是
$$
          (2c+\Delta z)^2+\big(f(z+\Delta z)-f(z)\big)^2=4 ,
$$
下排用 $f(z)=\alpha-B(-z)_y$，上排用 $f(z)=B(z)_y-\alpha$。二者 $f'=1/s+O(g)$。在 $[0,2(1-c)]$ 上严格递增的是等式左边，端点值夹住四，故存在唯一这样的 $\Delta z$，且
$$
        \Delta z=h^2+O(g^4),\qquad
        \delta_i/g=-\varepsilon+i g b^2+O(g^2),\quad
        \delta'_i/g=\varepsilon+i g b^2+O(g^2).                   \tag{2}
$$
同理可向左补有限步。上述展开先在 $|z|\le 2\varepsilon g$ 使用，步长上界和 $GbL\le1/200$ 保证直至末端都在此范围。两个接缝排的横步均为单位，纵分量严格为正且 $O(g^2)$。

与四排核心相接的 $B$ 向边已各有一半取等。另一半的平方长分别是 $1+2\alpha h+O(g^2)$。下隙的 $A$ 向边到核心偶号时平方长为 $1-2\delta_i+O(g^2)$，到奇号时还要加 $2\alpha h$。上隙的 $A$ 向边自核心奇号时平方长为 $1+2\delta'_i+O(g^2)$，自偶号时还要加 $2\alpha h$。这里 $i$ 取最近的成对编号，由 (2) 不影响误差。故未取等的边均有至少常数倍 $g$ 的余量。

在下方再加入一排，
$$
       A_d=(1/2-sdg,\sqrt{1-(1/2-sdg)^2}),\qquad
       X_{q,-2}=X_{q+1,-1}-A_d .
$$
这道隙的 $A$ 边取等，$B$ 边为 $A_d$ 减接缝横步，平方长 $1+2sdg+O(g^2)>1$。从 $j=-2$ 往下及 $j=4$ 往上一律按 $B_0$ 平移整排，即 $X_{q,j+1}-X_{q,j}=B_0$。其间的 $A$ 边是 $B_0$ 加接缝横步，长度严格大于一。所有位移都是 $O(g)$，因为 $q(1-c)=O(g)$ 且重复平移使用原参考方向。参考非邻点的距离至少 $s$，故无其他分离条件或接触。

## 3. 四排的全部内点平衡

以下使每点出边的力向量和等于入边的力向量和，边向统一取向右或向上。写
$$
 E_2=\lambda E_1+\mu B_1,\qquad
       \mu=2ch/\alpha,\qquad \lambda=1-2h^2+\mu/2 .
$$
下隙 $B(-\delta_i)=\eta_i(R_i E_1+B_1)$，上隙 $B(\delta'_i)=\eta'_i(R'_i E_1+B_1)$。于是 $R_i,R'_i=O(g)$，$\eta_i,\eta'_i=1+O(g)$。

核心横边自 $2i,2i+1$ 起分别给轴力 $P_{ij},Q_{ij}$，所有三道内隙的 $A_1$ 单位边给力 $a=\theta\mu$。置 $P_{0j}=1$，$P_{i1}=P_{i2}=1$，规定
$$
 \begin{split}
       T_i&=\mu\sum_{j=0}^3P_{ij}-3a,\\
       \lambda(P_{i0}-P_{i-1,0})&=-a+R_i T_i,\\
       \lambda(P_{i3}-P_{i-1,3})&=a-R'_{i-1} T_{i-1}.
 \end{split}                                                       \tag{3}
$$
这是可解的递推。先用
$$
       T_i(1-\mu R_i/\lambda)
           =T_{i-1}(1-\mu R'_{i-1}/\lambda)
$$
求 $T_i$，再用 (3) 的末两行，首行由相减成立。每个比为 $1+O(g^2)$，故 $T_i=T_0+O(g^2)$，$T_0=(4-3\theta)\mu$。在 $2i/m\to x$ 处有
$$
    P_{i0}\to 1-\theta Gbx/\alpha,\qquad
    P_{i3}\to 1+\theta Gbx/\alpha .
$$
特别全部 $P_{ij}>\theta$，有一致余量。令
$$
    Q_{ij}=\lambda P_{ij}-a\quad(j<3),\qquad
    Q_{i3}=\lambda P_{i3}-R'_i T_i .
$$
下、上接缝的 $B$ 单位边分别给力 $T_i/\eta_i,T_i/\eta'_i$。三道内隙中从第 $j$ 排出发的 $B_1$ 轴力为
$$
   b_{2i,j}=T_i-\mu\sum_{k=0}^jP_{ik}+ja,\qquad
   b_{2i+1,j}=\mu\sum_{k=0}^jP_{ik}-(j+1)a,\qquad 0\le j\le2 .
$$
偶号式也等于 $\mu\sum_{k=j+1}^3(P_{ik}-\theta)$，故均为正。逐点在 $E_1,B_1$ 基底中核验。奇号点的第一分量正是 $Q$ 的定义，偶号点要求 $Q_{i-1,j}=\lambda P_{ij}-a$ 于 $j>0$ 及 $Q_{i-1,0}=\lambda P_{i0}-R_i T_i$，由 (3) 成立。第二分量按 $j$ 累加正是两条 $b$ 公式，末排用 $T_i$ 的定义。

## 4. 接缝与外部平衡

两接缝上的单位横步分别记为 $H_i=(Y_{i+1}-Y_i)/2$，$H'_i=(Z_{i+1}-Z_i)/2$。在 $j=-1,-2,4$ 上，同一对端点间两个连续横步取相同轴力，依次为 $S_i,W_i,N_i$。$-2$ 排的成对端点按 $Y_i-A_d$ 编号。再取
$$
     S_{-1}=S_0^{\rm in}>0,\qquad W_{-1}=1,\qquad N_{-1}=g^{19/20} .
$$
从 $i=0$ 递推，若需补左侧缓冲可反解。按次序解三个二元一次方程
$$
 \begin{split}
 S_iH_i-S_{i-1}H_{i-1}+(T_i/\eta_i)B(-\delta_i)-t_i A_d&=0,\\
 W_iH_i-W_{i-1}H_{i-1}+t_i A_d-r_i B_0&=0,\\
 N_iH'_i-N_{i-1}H'_{i-1}+r'_i B_0-(T_i/\eta'_i)B(\delta'_i)&=0 .
 \end{split}                                                       \tag{4}
$$
$r_i,r'_i$ 在相应格点沿 $B_0$ 直通外部。其余未指定接触取零力。中点只有两个相反等大的横力。

各行两未知量的系数行列式绝对值趋于 $\alpha$。先由第一行解得
$|S_i|\le(1+Cg^2)|S_{i-1}|+Cg$，因为 $H_i=(1,0)+O(g^2)$。因此 $S_i$ 一致有界，$t_i=O(g)$。另两行相同。再由纵分量得 $t_i,r_i,r'_i=T_0+O(g^2)$，从而
$$
   S_i-S_{i-1}=T_0+O(g^2),\qquad
   W_i-W_{i-1}=-T_0+O(g^2),\qquad N_i-N_{i-1}=O(g^2).
$$
累计误差为 $O(g)$。$W_i$ 的总下降不超过 $\rho L/\alpha+o(1)<1/2$。故所解各力为正，且 $N_i\to0$。边界横力只占有限排，外部斜力 $O(g)$ 只占 $O(m)$ 根直线，故格片周界输入的轴力和有界。对任意一条直线切割，向一侧的内点求和再取法向分量，所有穿线贡献同号，得所称法向截力界。

## 5. 对名次曲线直接读数

在 $2i/m\to x$ 时由 (2) 和 $c=1-h^2/2+O(h^4)$ 得两侧宏观迹及核心标记
$$
 \begin{split}
   U_{-1}&=-\varepsilon/s,\qquad C=U^-=U_{-1}+d,\quad
           V^-=U_{-1}+G b^2x/(2s)-d,\\
   U^+&=3b/2+\varepsilon/s,\qquad V^+=U^++b+G b^2x/(2s),\\
   U_j(x)&=jb/2-Gb^2x/(2s)\qquad(0\le j\le3).
 \end{split}                                                       \tag{5}
$$
此处外部是 $B_0$ 平移，故向界线取迹只须用末排极限。两侧的力全沿 $B_0$，每隔两格一根，法向密度为 $\lim m\alpha T_0/2=\rho$。功只有核心四排贡献，每排 $Gb^2P_j(x)/2$，$P_j(x)$ 为 $P_{ij}$ 的极限，其和为四。于是得到 (1) 前两行。

名次曲线先走一段零斜率，来自 $-2$ 排。随后 $-1$ 排给长度 $S_0^{\rm in}+\rho x/\alpha$、斜率 $-sd$ 的一段。接着四排的斜率 $s(U_j-C)$ 均严格为正，末排 $4$ 的横力趋零。故
$$
   K=s\left(\sum_{j=0}^3P_j(U_j-C)-d(S_0^{\rm in}+\rho x/\alpha)\right),
      \qquad X^*=\max(0,K),\qquad Y^*=sd(S_0^{\rm in}+\rho x/\alpha).
$$
直接求导给 $K'=(3\theta-2)Gb^2-2d\rho=k$。取
$$
       S_0^{\rm in}=\left(\sum_{j=0}^3(U_j(0)-C)+k L/(2s)\right)/d
$$
即得 (1)。所有力也可统一乘任一正常数，让输入总量任意小，$K,p,\rho,X^*,Y^*$ 一同缩放。$\square$

**核验。** [ordered_relay.py](../certificates/ordered_relay.py) 另从实际坐标重建各边，按笛卡尔分量逐点核对非负平衡、单位接触、所有格邻分离和两处可动中点。脚本仅作独立数值检查，证明使用上面的精确递推。
