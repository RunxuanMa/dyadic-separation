# 用累计截断计数比较真实孔尖片，宽度可到根号尺度

[CapReset](CapReset.md) 的第一次检验允许内部完全混乱，若任意配对，会把每一点收一次整块宽度。这里给出不同的比较，第一步只需要给末排挑出价值最高的若干个格位。累计计数使用 [FreeRamp](FreeRamp.md) 的无锚版本，特别是沿**任意子区间**切开后仍可用。

## 1. 结论和第一次比较的实际分差

沿用 CapReset 的全部记号及 (1)、(2)、三项接缝条件。取
$$
                       \omega=\eta+B/m .
$$
在第 $a$ 排的 $L+a$ 个格位中选取对原点集经验势最大的 $b$ 个，平局任取。用完整前排和该残排构造 $Y$，按第三项竖移 $d$。以 $Q$ 表 CapReset (5) 中的辅助周期亏损。

**定理 1。** 若 $N(d+\epsilon+\omega)$ 小于充分小常数，则有
$$
    \boxed{\displaystyle
    \frac{\ell}{n}\big(S_\ell(Y)-S_\ell(X)\big)
            \ \ge\ c_1 Q-C N(d+\epsilon+\omega).}                 \tag{1}
$$
因此 [CapReset 定理 1](CapReset.md) 的假设 (3) 可以改为
$$
                     N(d+\epsilon+\omega)\le c .                  \tag{2}
$$
结论 (4) 仍为 $C N(d+\epsilon)$，没有 $\omega$。若 $X$ 不满足结论，则存在严格改进。若只用到 (1)，第三项只需对本次选中的末排成立。

例如在 $1.29$ 三窗上，若 $\epsilon=O(1/m),\ d=O(1/\sqrt m),\ \theta=O(B/m)$，则只须 $aB\le c'\sqrt m$。由此固定层数下已能用到 $B=c''\sqrt m$，仍取足够小的常数。若同排接缝允许 $d=O(1/m)$，则只须 $a B^2\le c'm$。这些条件只用到当前点数的受方构型，另一窗可以是局部图案的来源，最终分差一律在受方原间距上计算。这里没有从宏观极限断言所有受力切点自带接缝。

## 2. 每个横向区间的计数

对 $j=0,\ldots,a-1$，记
$$
  \mu_j=\sum_{(x,\alpha y)\in A} f_j(y)\delta_x,\qquad
  \nu_j=\sum_{k=1}^{j}\sum_{i\in I_k}\delta_{i+k/2}.
$$
用 $A$ 的原坐标，未作任何平移。存在 $e_j\ge0$ 使每个区间 $I$（端点可任选）有
$$
 \begin{split}
       |(\mu_j-\nu_j)(\mathbb R)|&\le e_j,\qquad
               \sum_{j<a} e_j\le C(Q+\epsilon N),\\
       |(\mu_j-\nu_j)(I)|&\le C(j+1)+e_j,\\
                 \sum_{p\in A}(y_p-a)_+&\le Q.                    \tag{3}
 \end{split}
$$
一个单独的未截断计数也需要从上界恢复，见 §3。

**证明。** 取 CapReset §2 的周期 $P=M+20\epsilon$ 和全部辅助点。在一个周期内记 $f_j$ 赋权的横向投影测度为 $\lambda_j$，总数 $(j+1)P-d_j$。由 [DepthStability (2)](DepthStability.md) 得 $d_j\ge0,\ \sum_{j<a}d_j\le Q$，且 (3) 末行成立，因为原点在辅助构造中只上移。在任意周期弧 $I$ 上，FreeRamp (1) 给
$$
 -(j+1)-d_j\ \le\ \lambda_j(I)-(j+1)|I|\ \le\ j+1 .              \tag{4}
$$
下界用补弧。取同一周期中横向均匀伸展到步距 $\beta=P/M$ 的理想第 $0$ 至 $j$ 排，和 $(j+1)|I|$ 的差至多 $C(j+1)$，整周期的差为 $(j+1)(P-M)$。对照辅助点集，底排相同，其余补点、原点相对理想计数所作的改动有两种。

* 对横坐标，补点相对相应伸展后格位及模板相对原未伸展格位偏差均至多 $C\epsilon$。各排在两弧端的计数差至多常数，整周期无差。
* 纵向平移 $100\epsilon$ 只改 $j-O(1)\le y\le j+O(1)$ 中的权，每点至多 $C\epsilon$，受影响者共 $O(B)$ 个，由分离和 $M=O(B)$ 得出。

从 (4) 扣去底排和补点，选择周期起点在所有原点及模板横向范围之外，即得 (3)，可取 $e_j=d_j+C\epsilon B$，用 $aB=O(N)$。$\square$

## 3. 末排

令
$$
 \rho=\sum_{A}(1-f_{a-1}(y))\delta_x,\qquad
             \Gamma=\{i+a/2:i\in I_a\},\qquad D=Q+\epsilon N .
$$
则
$$
   |\rho(\mathbb R)-b|\le C D,\qquad
       \rho(I)\le\#(\Gamma\cap I)+C(a+D)                          \tag{5}
$$
对任意区间成立。第一式由 (3)。第二式先在 $\Gamma$ 的凸包内证明。用
$$
                    1-f_{a-1}(y)\le f_a(y)-f_{a-1}(y)+(y-a)_+
$$
以及 §2 的周期测度，$\lambda_a(I)-\lambda_{a-1}(I)\le |I|+2a+1+d_{a-1}$，只需对 $\lambda_a$ 用上界。底排和补点的权差非负可舍弃，原点的平移误差仍为 $O(B\epsilon)$。再用 (3) 末行和间距一即得。凸包外在 $y\le a+1$ 的正贡献只可能来自高度 $a-1<y\le a+1$ 且距两端有界的点，由 CapReset (1) 及分离共 $O(1)$ 个。$y>a+1$ 至多 $Q$ 个。这证明 (5)。

在同一横向 $O(B)$ 区间中，若 $q(x)$ 凸且 $|q|\le H$，以 $\Gamma_b$ 表其值最大的 $b$ 个格位，则
$$
              \int q\,d\rho-\sum_{\Gamma_b}q\le C H(a+D).         \tag{6}
$$
对每个阈值 $t$，$\{q>t\}$ 至多两个区间。其 $\rho$ 质量同时不超过 $b+CD$ 和其中全部 $\Gamma$ 点数加 $C(a+D)$。取较小值即得 $\Gamma_b$ 计数加同阶误差。在 $[-H,H]$ 积分，用总量差即可，允许 $b=0$ 或全部。

## 4. 分层计算势

取物理经验势
$$
       V(x,y)=\frac1n\sum_{p\in X}|(x,\alpha y)-p|,\qquad
       q(x,y)=V(x,y)-V(0,0)+F\alpha y .
$$
坐标原点也是上述局部原点。整个所用 $O(B)$ 方块上有
$$
 \begin{split}
  |q|&\le C\omega B,\qquad \operatorname{Lip}(q)\le C\omega,\\
  q_j(x)&=q(x,j)-q(x,j+1),\qquad
                     \operatorname{Lip}_x(q_j)\le C/m .
 \end{split}                                                       \tag{7}
$$
第一行由 CapReset (2) 及环带求和。更精确地，相距至多二的两观察点的梯度差至多 $C/m$，在站点可任取自身项的次梯度，故沿横向几乎处处的导数给第二行。也得每个单位纵深区间中关于 $y$ 的线性插值误差至多 $C/m$。因此
$$
      q(x,y)=q(x,a)+\sum_{j<a} q_j(x) f_j(y)
                                +O(1/m+\omega(y-a)_+)              \tag{8}
$$
对 $y\ge0$ 成立。此处 $f_j$ 在 $[j,j+1]$ 之间线性过渡，余项无需累积 $a$ 次。

将 (8) 对 $A$ 求和，再减对未平移的模板（含 $\Gamma_b$）的求和。

* 各 $q_j$ 项对 $\mu_j-\nu_j$ 积分。用 (3)、$\|q_j\|_\infty\le C\omega$，从固定一端积分导数，合计绝对值至多
$$
 C\left(\omega D+\frac{B}{m}\sum_{j<a}(j+1+e_j)\right)
                                 \le C\omega(D+N).
$$
* $q(x,a)$ 项的完整排部分对 $\mu_{a-1}-\nu_{a-1}$ 积分，上界 $C\omega B(a+D)$。其余是 (6)，因为 $q(x,a)$ 为凸函数且最大的格位与 $V$ 相同，故有同一上界。
* 余项成本至多 $C(N/m+\omega Q)$。

保留 $-F\alpha y$ 的精确贡献，并给模板最后的竖移逐点支付 $d$，因为 $V$ 关于物理坐标为一阶 Lipschitz，得到
$$
        \sum_{Y}V-\sum_X V
               \ge F\alpha T_A-C\big(Nd+\omega(N+B D)\big).        \tag{9}
$$
$V$ 对原点集计算，两边的保留点完全相消。由 [FiniteRepairs (4)](FiniteRepairs.md)，转为 (1) 左边的误差绝对值至多 $C N^2B/n$，二次项涉及的所有位置均在同一 $O(B)$ 小片。$N\le m$ 时至多 $C\omega N$，而 $N B/m$ 小已足够。用 $B\le C N$，$\omega B$ 充分小，CapReset (5) 吸收 (9) 的 $Q$ 项即得 (1)。

若这次未严格改进，(1) 给 $Q\le C N(d+\epsilon+\omega)$。按 (2) 取门槛小，CapReset (6) 生效。用该文的第二次替换及其**对应格位配对**及 (7) 再比原 $X$，得 $Q\le C N(d+\epsilon)$ 或严格改进，结论成立。$\square$

**检查。** 只用 $V$ 的上界或任意符号的二次误差都不能把 (9) 当作严格改进。此处对紧支撑差测度单独扣除了二次项的上界。挑出价值最高的 $b$ 点用的是未平移的模板，平移后不再假设排序相同。
