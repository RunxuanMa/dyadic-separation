# Physical separation in the second phase

Here the vertical sign change on the physical torus is important twice. It separates rows from sites by [PhysicalPrices](PhysicalPrices.md). It also gives a different derivative when comparing **two rows**. We prove that at a small, explicitly scaled loss two rows on different chains cannot be within two wall spacings of one another, even after any fixed number of translations by the two grid generators. The two rows may still coincide in the limit on the unit circle.

## 1. Setting

Use the even primitive ordinary seeds, units $\mathcal L_k$ and prices $p_m$ of [DigitPrices](DigitPrices.md), with $s=\sqrt3$ and $\pi(m)=(m/M,m/k)\bmod1$. Write $\epsilon_k=\sqrt{\log k/k}$. Take $4\mid h$, so the zero-cost list has no middle tie and its first half is
$$
            x_i^*=\begin{cases}R&i<h/4,\\1-R&i\ge h/4,\end{cases}
                       \qquad R=(s-1)/2.
$$
As in [FiniteRecovery](FiniteRecovery.md), use exact mass reflections and a common choice of the half period. The assertions below use bounded adjustments of medians as permitted there. All index distances without another modulus are modulo $N=2Mk$.

**Theorem 1.** There is a $c>0$ depending on the seed with the following property. Take any sequence of packings at spacing at least $t^0$ with
$$
                         \mathcal L_k\le c/\log k .                \tag{1}
$$
Join consecutive medians when their advances are $T+O(1)$, by extraction as in PressureRecovery. For any two medians $m,m'$ of different chains and any fixed integers $a,b$ one has eventually
$$
             \operatorname{dist}_{N}(Tm+a+bT,Tm')> 3k.            \tag{2}
$$
This includes the reflected chains. There is no requirement that the packings be locally or globally optimal.

A useful companion assertion concerns changing a single label. Take any two indices of the same position $i$ from such packings on the same grids with the same lift. Then either they agree or the distance between their conjugates is greater than $3k$. Here the actual indices can be used, so that the equality alternative is exact. For this same-position assertion alone one can use modulus $N/2$ and equality modulo $N/2$. We use the full modulus $N$ between chains.

## 2. A derivative transverse to the diagonal

Let $\mathcal U$ be the mean distance from the unit square in its interior, and use
$$
                F=s\mathcal U_x+\mathcal U_y,\qquad
                 \psi=(2/s) F.
$$
Write $H$ for the Hessian of $\mathcal U$. On the closed square use the one-sided continuous extensions of the derivatives from the interior. We will need the following strict property:
$$
 \begin{split}
      F=0,\ (x,y)\ne(1/2,1/2)
               &\ \Longrightarrow\
        s(H_{xx}-H_{yy})-2H_{xy}<0 .                             \tag{3}
 \end{split}
$$
In particular $sx+y$ is one-to-one on the whole zero curve, and its range there has length less than $.08$.

By the signs of the first derivatives and central reflection it suffices to work at $x=1/2+u,\ y=1/2-v$ with $0\le u,v\le1/2$. Here $H_{xy}\ge0$ and the pure second derivatives are positive. In particular $F$ increases in each of $x,y$. With $a_i=1/2+iu,\ b_j=1/2-jv,\ i,j=\pm1$ define
$$
 \begin{gathered}
   d(a,b)=\sqrt{a^2+b^2},\qquad f(a,b)=a\operatorname{arsinh}(b/a),\\
                p(a,b)=b d(a,b)+a f(a,b),
 \end{gathered}
$$
with $f(0,b)=0$. By integration at the four endpoints,
$$
 \begin{gathered}
  H_{xx}=\sum f(a_i,b_j),\quad H_{yy}=\sum f(b_j,a_i),\quad
                         H_{xy}=\sum ij\, d(a_i,b_j),\\
        2\mathcal U_x=\sum i\,p(a_i,b_j),\qquad
        2\mathcal U_y=\sum j\,p(b_j,a_i).
 \end{gathered}                                                    \tag{4}
$$
Indeed $H_{xy}$ is the integral of $ab/(a^2+b^2)^{3/2}$ over the rectangle with these endpoints. It is nondecreasing in $u,v$. The other two entries are nonincreasing in both, by concavity of $f$ separately in either argument.

For $\max(u,v)\le.01$, the pure derivatives are between $3/2$ and $2$ by (4). At a noncentral zero this implies $3s/4\le v/u\le4s/3$, using $\mathcal U_x(1/2,y)=\mathcal U_y(x,1/2)=0$. For $G(a,b)=f(a,b)-f(b,a)$ we have
$$
              G_{aa}=\frac{b(a^2-b^2)}{a(a^2+b^2)^{3/2}} .
$$
Thus $|G_{aa}|,|G_{bb}|\le .07$ in the small square of side $.02$. Taking symmetric second differences in turn gives $|H_{xx}-H_{yy}|\le .14(u^2+v^2)$, whereas $H_{xy}\ge 4uv(.49)^2/(.51\sqrt2)^3>2uv$. This proves (3) there.

For the complement the following small [integer certificate](../../scripts/peak_paths/transverse.py) uses just (4).
~~~
python3 -B scripts/peak_paths/transverse.py
~~~
Bisect both coordinates in the quadrant, keeping a box if it lies in the preceding central region, if it is excluded by the two extreme values of $F$, or if the upper bound for the left side of (3) is negative. Use monotonicity of the individual Hessian entries in $u,v$ as just proved. These three leaf counts are respectively 3, 75 and 40 with maximum depth 8. The program also checks the two pure derivative bounds used at the center and $F(.81,0)>0$ by a slightly smaller dyadic argument. It uses integer square roots, outward rounding on a grid of step $2^{-60}$, and for $1\le r\le2$ uses $t=(r-1)/(r+1)$ and the first 22 terms of $2\sum_{j\ge0}t^{2j+1}/(2j+1)$. The missing tail is at most $18/(8\cdot45\cdot3^{45})<2^{-60}$. Powers of two reduce all logarithms to this range.

Consequently the entire zero curve is a graph $x=x(y)$, by monotonicity, the two boundary signs and central symmetry. On it
$$
                 \frac{d}{dy}(s x(y)+y)
                    =\frac{s(H_{xx}-H_{yy})-2H_{xy}}{F_x}
$$
is negative except at the center. Its maximum is at $y=0$, strictly below $.81s$, and its minimum follows by central symmetry. This gives the stated range and injectivity.

## 3. Two indices at bounded price

For physical price minima the center is excluded by the comparison in [PhysicalPrices §1](PhysicalPrices.md), and walls are excluded there as well. At bounded price every limiting physical position lies on this compact set of minima. In particular by (3)
$$
                (s^{-1}\partial_x-\partial_y)\psi<-c_2<0        \tag{5}
$$
on a neighborhood of this set. The constant can be very small but is independent of the grid.

Suppose $m,m'$ have bounded price, and
$$
             m'=m+pT+t\pmod{N/2},\qquad |p|\le 4k,\quad t=O(1).
$$
The physical change is $((p+t)/M,(-p+t)/k)$ modulo one in the two coordinates. At any limit the difference of $sx+y$ for representatives in the open square is $sA+B$ for integers $|A|\le3, |B|\le5$. Only zero lies within $.08$ of zero among these numbers, as seen by checking $|A|=0,1,2,3$. Hence $A=B=0$, and by injectivity of $sx+y$ the limit points agree. This proves $p=o(k)$. Now (5), the interior estimate $\Psi_m=P_m-P_{m-1}=\psi(\pi(m))+O(1/k)$ and $M/k=s+O(k^{-2})$ give
$$
                 |p|\le C k(|\Psi_m|+|\Psi_{m'}|)+O(1+|t|).
                                                                    \tag{6}
$$
The leading constant is independent of the bound on the fixed shifts. This use of the second direction is different from applying the diagonal increment estimate to $P_{Tm}$, which need not have bounded price.

## 4. Small prices and the arithmetic of the four groups

We give the quantitative price comparison needed in (6). For any of the bounded-loss packings, with position minima from DigitPrices §4,
$$
        \sum_{i<r}(p_{m_i}-p_{k,i}^{\min})
                                \le\mathcal L_k+O(\epsilon_k).     \tag{7}
$$
In fact, the price bound from (16) of FiniteRecovery holds for all these packings to error $O(k^{-1/2})$ in price units. To compare with the separate minima, use the placement argument of DigitPrices §4. Each independent minimizer has bounded price. Moving it from $i$ to $i'$ by $(i'-i)Z$ costs
$$
           B_{i'}-B_i-4e(i'-i)x+O(\epsilon_k)
$$
by DigitPrices (6) on a fixed number of steps and EvenReturns §5. No break is crossed by the finite error since the relevant indices avoid walls by a positive physical distance, as in those proofs. The shift preserves $x$ to $O(1/N)$. Sorting the coordinates gives nonpositive total main cost by rearrangement. The bounded diagonal adjustments to separate ties cost $O(k^{-1/2})$, and all indices stay in their position intervals since endpoint distances are at least $c_3 k$ in steps by wall avoidance. Use the entire-atom competitor at $t^0$. Its score estimate is two-sided by the direct Taylor formula, with the same precision as (16) of FiniteRecovery. This proves (7).

A move by integer $w$ with $|w|\le C\sqrt k$ stays in the interval at every such index. We have $P_{m+w}-P_m=w\Psi_m+O((w^2+|w|)/k)$ there by the increment bounds of PhysicalPrices. Take $w$ to be a nearest integer to $-c_4 k\Psi_m$ for sufficiently small fixed $c_4>0$, using $|\Psi_m|=O(k^{-1/2})$. As the new price is at least the position minimum, (7) implies, also after reflection,
$$
                 k|\Psi_m|^2\le C(\mathcal L_k+\epsilon_k).       \tag{8}
$$
Reflection or bounded adjustment changes the absolute increment by at most $O(1/k)$.

Now take losses tending to zero. DigitPrices Theorem 2 gives $x_i=x_i^*+O(\epsilon_k)$ on the first half, with uniform constants. The four groups are the sites with $x_i^*=R,1-R$ and their reflected sites. In $\mathbb R/(\mathbb Z+\mathbb Z z)$ they are four distinct classes, with representatives in $\tfrac14(\mathbb Z+\mathbb Z z)$. Indeed
$$
              2eR=c+2p_0-(q+2h)z,\qquad p_0=hz-e.
$$
For a site $X_i=(i+1/2)z-e x_i^*/2$ the coefficient of $z$ in $4X_i$ is odd. For the difference between the first two groups it is $2\bmod4$ since $q$ is odd. The sum of a representative of each of the first two has the form $\text{integer}\cdot z+p_0/2$ with $p_0$ odd. Thus none coincide even with the opposite group. In modulus $1/2$ the last sum may vanish in the quotient, a case which needs care below.

Suppose
$$
         T(m'-m-t)=p\pmod{N/2},\qquad |p|\le4k,\quad t=O(1).
$$
Then $m'=m+pT+t\bmod N/2$ and
$$
       \operatorname{dist}_{1/2}(X_{i'}-X_i,pz)=O(\epsilon_k)
$$
for the full-circle site indices of $m',m$. If $X_{i'}-X_i-pz\notin\frac12\mathbb Z$, bad approximability of $z$ applied after multiplication by four gives $1+|p|\ge c_5/\epsilon_k$. More explicitly the remaining coefficient of $z$ is an integer of size at most $4|p|+O_h(1)$. If it is nonzero use the quadratic irrational lower bound. Otherwise a nonzero quarter residue has distance at least $1/4$ from the half integers. The bound uses $T/N=z+O(N^{-2})$. The constant $c_5>0$ is uniform for all losses tending to zero and fixed shifts $t$.

On the other hand (6) and (8) give
$$
                   |p|\le C\sqrt{k(\mathcal L_k+\mathcal L'_k+
                                         \epsilon_k)}+O(1+|t|),   \tag{9}
$$
where the two losses can refer to different packings. For $c$ in (1) sufficiently small this contradicts $1+|p|\ge c_5/\epsilon_k$. Hence $p$ is bounded and the phases satisfy exact equality modulo $1/2$.

To finish (2) use first the stated modulus $N$. Then equality is modulo one, so the positions belong to the same group. Within that group $p=i'-i$ in the consecutive group lifts, by irrationality. All intermediate advances are $T+O(1)$ since they sum to $(i'-i)T+O(1)$ and are individually at most $T+O(1)$. So the two medians belong to the same chain. The addition of $a$ in (2) can increase the bound $3k$ to at most $4k$ in this argument. For the companion assertion on the same position one has $t=0,p=0$, giving exact equality with the chosen half period. $\square$
