# Distribution of the limiting drops on primitive grids

This expands [PhaseFrontier](PhaseFrontier.md) to the whole signed parameter axis and gives an asymptotic count by the norm bound on the seed. The drops counted first are those of the **limit**. [TwoAtoms](TwoAtoms.md) and [FourOrbits](FourOrbits.md) prove genuine jumps at finite populations for the cases with two or four atoms. The final section below supplies a localization lemma applicable to the remaining cases as well.

## 1. An exact test without a positivity restriction

Write $s=\sqrt3$, $\lambda=2+s$. Use a fixed pair $(x,y)$ of relatively prime integers with $y>0$, $D=3y^2-x^2>0$. Identify pairs differing by multiplication of $x+sy$ by an integral power of $\lambda$, and call each class a primitive orbit. Write
$$
 \ell_0 y+v_0 x=1,\quad a\equiv x\ell_0+3yv_0\bmod D,\quad
                  z=(s-a)/D\in(0,1),\quad \theta=D/(4s).
$$
The indicated range chooses the representative of $a$. Let $\rho$ be any even positive measure, allowing zero, on the circle of length one. Define
$$
 r=\rho(\mathbb T),\qquad d(t)=\rho((t,t+z])-rz,\quad
 \mu=\theta\int d^2-r,\quad R(m)=\max_{\mu\ge m}r ,
$$
always requiring $d\ge-1$ almost everywhere. The maximum feasible parameter is denoted by $\mu_{\max}$. In this note $m$ ranges over $(-\infty,\mu_{\max}]$. For any **fixed** orbit, by [TwoAtoms §2](TwoAtoms.md) and [PhaseFrontier §7](PhaseFrontier.md), at continuity points below $\mu_{\max}$ we have the actual square limit
$$
 F_n((1+mB/N)/\ell)-S(X)\longrightarrow c_D P_* R(m) .             \tag{1}
$$
Here $(M,k)$ comes from the orbit, $n=(M+1)(k+1)/2$, and the notation for the finite square is that of TwoAtoms. In particular $m<0$ is an interior range since the undeformed grid realizes parameter zero. At a discontinuity, (1) only provides the two iterated one-sided limits by approaching through continuity points.

**Theorem 1.** All interior right drops of $R$ are as follows. For an integer $h\ge1$ use
$$
 p=\lfloor hz\rfloor,\qquad \delta=hz-p,\quad K=1/\delta,\quad
 r_h=hK,\qquad \mu_h=\theta(K-1)-r_h.
$$
Keep only $\gcd(p,h)=1$. For $h=1$ set $L=1-z$. For $h\ge2$ take the unique integers
$$
      1\le q<h,\qquad hc-qp=1,\qquad L=c-qz .
$$
The necessary and sufficient test is
$$
                        \boxed{\quad 1/2<\theta L<1 .\quad}        \tag{2}
$$
Every passing $h$ gives a drop at $m=\mu_h$, with $R(\mu_h)=r_h$. Moreover at $\mu\ge\mu_h$ masses strictly below $r_h$ are separated from $r_h$ by a positive gap. The levels for different passing $h$ on the same orbit are distinct.

**Proof.** For any fixed lower threshold on $\mu$ the mass is bounded by the terminal line of PhaseFrontier (3), of strictly negative slope. Weak compactness and convergence of window functions off the countably many endpoint exceptions give existence and left continuity. At a right drop, a maximizing measure has $\mu=m$, has positive mass, and is a local maximum of $\mu$ among measures of nearby masses. For positivity of the mass, take a measure of larger parameter and add a small positive uniform measure if needed.

The proof of PhaseFrontier §3 now applies, with this detail for a signed threshold. The linear functional there has value $2m+r$ at its maximum. It is strictly positive since the zero measure gives zero and equality in that linear test forces equal mass. In fact after symmetrizing, the first derivative along a segment to a competitor is the difference of the two linear values. At equality, the nonnegative quadratic term must vanish, forcing identical centered windows and then the same mass. The finite-support vertex argument therefore gives a nonzero reduced pair $(h,p)$ with $m=\mu_h$ and $R(m)=r_h$. In particular $2\theta(1-\delta)>h$. For $h=1$ this gives the lower side of (2). Its upper side follows from the initial affine bound $\mu\le(\theta(1-z)-1)r$, sharp at $r_1$ and with nonzero slope. If that slope is positive, parameters strictly above $\mu_1$ are either impossible or have masses strictly larger, contrary to an interior drop.

For $h\ge2$ use $hL+q\delta=1$. If $L<1/(2\theta)$ repeat the gap construction of PhaseFrontier §5 with $b=h$, $p'=p$, $j=q$, $\lambda$ there equal to $L$ here. To recall the argument, choose $s_i=s_{-i}\ge0$ of sum $\delta$, starting with constant entries and interpolating towards all the mass at $0$. Set
$$
 g_i=L+\sum_{v=1}^q s_{i-vp},\qquad
 l_i=L+\sum_{v=1}^{q-1}s_{i-vp}.
$$
The constant choice has $l_i=(1-\delta)/h>0$. At the concentrated choice $l_0=L$ is minimal. Throughout $l_0$ is minimal, so one can take $0<l_0<1/(2\theta)$, whether $L$ is positive or negative. The $g_i$ are positive gaps of total one. The identities $qp\equiv-1\bmod h$ and $g_{i+p}-g_i=s_i-s_{i+1}$ give reflected sites, with windows having $p$ or $p+1$ sites, and with the low intervals of lengths $l_i$ as in that proof. Give the sites weight $K$. Vary the weights at total derivative $-1$, assigning the low window derivatives of $d$ equal to $\delta/2$ at indices $0,-1$ and zero elsewhere. The consecutive $p$-sum matrix is invertible by coprimality, and the solution is even by $l_i=l_{-1-i}$ and the site reflection. All constraints persist for a sufficiently short positive time. The derivative of $\mu$ is $1-2\theta l_0>0$. This contradicts a drop. Equality $2\theta L=1$ would require an integer equal to $(q+2)s$, impossible.

We have $L>0$, so the $q$-window bound
$$
                       \mu\le\theta(q-1)+(\theta L-1)r            \tag{3}
$$
is valid and is sharp at $r_h$. Indeed $qz=c-L$ and equal atoms at $i/h$ have the required binary window counts. As at $h=1$, a positive slope excludes a drop, and $\theta L=1$ is irrationally impossible. This proves necessity.

Conversely suppose (2) holds. The upper bound (3) or the initial line has negative slope and is sharp at $r_h$. For $h\ge2$ it is also sharp at $r_{h-q}$, since
$$
             (h-q)z-(p-c)=\delta+L\in(0,1).
$$
The upper bound on this last sum follows from $hL+q\delta=1$, $h>1$, $q\ge1$. At $h=1$ use the zero measure instead. Thus there is a strictly larger feasible parameter, and $R(\mu_h)=r_h$.

For the strict mass gap apply the proof of PhaseFrontier §6 with $\mu\ge\mu_h$ instead of $\mu>\mu_h$ and $\tau=r_h-r>0$. We give the details. If $\tau\downarrow0$, put $V=1+d$, so
$$
       0\le V\le K-L\tau,\qquad \int V=1,\qquad
       \theta\int V(K-V)\le\tau .
$$
The limiting $V$ takes only values $0,K$. The limiting measure consists of $h$ equal atoms. Indeed the derivative of the binary function is a finite sum of jumps of size $\pm K$. Invariance modulo $K$ along the infinite orbit of each atom gives masses in $K\mathbb Z$. A residual uniform part, the only possible non-atomic part, has mass in $K\mathbb Z$ and window masses in $K\mathbb Z$, hence vanishes by irrationality. For the ordered sites $X_i$ with multiplicities, put $s_i=z-(X_{i+p}-X_i)$, using periodic lifts. They are nonnegative by the minimum window count $p$, and sum to $\delta$. For $h\ge2$ the determinant gives
$$
 X_{i+1}-X_i=L+\sum_{v=1}^q s_{i-vp},\qquad
 X_{i+p+1}-X_i-z=L+\sum_{v=1}^{q-1}s_{i-vp}.                    \tag{4}
$$
In particular they are distinct. The intervals $(X_i,X_i+L)$ are low, also for $h=1$. Choose $1/(2\theta)<l<L$ and $\kappa>0$ with $\kappa+l<L$. Put $w=K/l$ on the union of $[X_i+\kappa,X_i+\kappa+l]$ and zero elsewhere. It is an average of translates of the limiting measure so every window has $w$-integral at least $pK$ up to null sets, and $\int w V\ge r_h-r=\tau$. The approaching $V$ is uniformly $o(1)$ there. Consequently
$$
 \int V(K-V)=L\tau+\int V(K-L\tau-V)\ge(L+l-o(1))\tau,
$$
a contradiction. Finally $r_h=1/(z-p/h)$ distinguishes reduced fractions and hence distinguishes the levels attaining these masses. $\square$

## 2. A strip and a short exceptional list

The norm arithmetic makes (2) particularly simple.

**Theorem 2.** The complete list is the union of the following rules.

* A representative $(b,h)$ of the orbit with $h\ge2$ gives a level of order $h$ when
$$
                    b>h,\qquad 3-s<sh-b<6-2s .                   \tag{5}
$$
There is at most one such representative.
* Include also the entries in this table, in which the right column is **additional** to (5).
$$
\begin{array}{c|r|r|c|c}
 (x,y)&D&a&h\text{ from (5)}&\text{additional }h\\ \hline
 (1,2)&11&-5&-&1,2\\
 (-2,3)&23&-16&4&1,2,3\\
 (2,3)&23&-7&-&3\\
 (-1,3)&26&-9&5&3\\
 (3,4)&39&-9&-&4\\
 (-1,4)&47&-12&7&4
\end{array}
$$
Thus there are at most four interior right drops, attained on $(-2,3)$, and for $D>47$ at most one over the whole signed axis. The sign of $\mu_h$ in (5) is the sign of $D-4sh-(sh-b)$.

**Proof.** For $h\ge2$ put
$$
      b=Dp+ha,\qquad w=Dc+qa,\qquad
      E=sh-b=D\delta,\quad \epsilon=w-sq=DL .
$$
Both $(b,h)$ and $(w,q)$ belong to the lattice generated by $(x,y),(3y,x)$, since $a y\equiv x$, $a x\equiv3y\bmod D$ and the determinant has absolute value $D$. Also $hw-bq=D$. Thus the integers
$$
 d_*=\frac{w^2-3q^2}D,\qquad C=\frac{wb-3qh}D
$$
obey
$$
 d_*\ge2,\qquad
 \frac{b+s h}{w+s q}=\frac{C+s}{d_*},\qquad d_*\mid C^2-3 .
$$
Indeed $d_*$ is a positive integer of the form $3v^2-u^2$, never one. The divisibility follows on taking norms since $D\mid b^2-3h^2$. We have
$$
        C\le1,\qquad q(d_*-C-s)<\epsilon,\qquad 2s<\epsilon<4s . \tag{6}
$$
The first inequality uses $b-sh<0$ and $w-sq>0$ by conjugation. The second follows from $d_*h=Cq+w$ and $h>q$.

If $d_*=2$ and $C=1$, then $w=3h-b$, $q=b-h$, and $b^2-3h^2=-D$. Thus $b+sh$ is $x+sy$ times a positive integral unit of norm one, hence a power of $\lambda$ times the seed. For this elementary unit assertion multiply the unit by a power of $\lambda$ to place it in $[1,\lambda)$. Subtract its reciprocal to see that its integral coefficient of $s$ is zero. We have $\epsilon=(1+s)E$, giving (5). Conversely for any representative in (5) take these same $w,q$. Then $0<q<h$ and $p=(b-ha)/D$, $c=(w-qa)/D$ are integers by the lattice congruence. Here $0<E/D=1/(b+sh)<1$, $hc-qp=1$ and (2) holds. Two different representatives have their $E$'s in ratio at least $\lambda>2$ when ordered by size. This proves the main rule and its uniqueness. The sign assertion follows by multiplying $\mu_h$ by $4s\delta$.

Otherwise (6) forces $q<4s/(2-s)<26$, $d_*\le9$ and $-6\le C\le1$. The finite check below is included for reproducibility. For $1\le q\le25$ and integers $s(q+2)<w<s(q+4)$, take $2\le d_*\le9$ dividing $w^2-3q^2$ and $C^2-3$, $-6\le C\le1$, excluding $(d_*,C)=(2,1)$. Set $D=(w^2-3q^2)/d_*$. Retain integral
$$
        h=(Cq+w)/d_*>q,\quad b=(Cw+3q)/d_*,\quad 0<sh-b<D .
$$
For $1\le c\le q$ require $a=(w-Dc)/q$ integral with $0<s-a<D$ and $D\mid a^2-3$, and $p=(hc-1)/q$ a positive integer. Here $c\le q$ since $c=qz+L$ and $L<1$ by $hL+q\delta=1$. The full output $(q,w,d_*,C,D,h,a)$ is
$$
\begin{array}{rrrrrrr}
1&6&3&0&11&2&-5\\
1&7&2&-3&23&2&-16\\
1&7&2&-1&23&3&-16\\
2&8&2&-1&26&3&-9\\
2&9&3&0&23&3&-7\\
3&11&2&-1&47&4&-12\\
3&12&3&0&39&4&-9
\end{array}
$$
All are realized as stated in the table. For $h=1$ instead use $w=D+a$ with $2s<w-s<4s$, $D\mid w^2-3$, $D>w-s$. The possibilities $(D,w)$ are $(11,6),(33,6),(23,7),(46,7),(61,8)$. Norms $46,61$ are impossible modulo three and $33$ is impossible modulo four. In both computations $D\mid a^2-3$ follows directly by squaring the Bézout expression. A fixed pair $(D,a)$ determines the primitive orbit, since any second seed for it lies in the lattice of the first and has the same norm, so the unit argument applies. This proves the exceptional list. See [levels.py](../../scripts/peak_paths/levels.py) for integer verification. $\square$

## 3. Distribution by norm

Let $\mathcal N(Y)$ count primitive orbits with $0<D\le Y$, $\mathcal N_{\rm all}(Y)$ those having at least one interior limit drop, and $\mathcal N_+(Y)$ those having one with $m>0$.

**Theorem 3.** As $Y\to\infty$,
$$
 \mathcal N(Y)\sim\frac{\log\lambda}{2s\,\zeta(2)}Y,\qquad
 \frac{\mathcal N_{\rm all}(Y)}{\mathcal N(Y)}
      \longrightarrow\frac{\log 2}{\log\lambda}=.526324\ldots,
 \qquad
 \frac{\mathcal N_+(Y)}{\mathcal N(Y)}
      \longrightarrow\frac{\log(3-s)}{\log\lambda}=.180264\ldots .  \tag{7}
$$
Among the ordinary levels of (5) the variable $E$ has limiting density $1/(E\log2)$ on $(3-s,6-2s)$, independent of $D/Y$, which is uniform on $[0,1]$. The result is unchanged under a fixed restriction of $(b,h)$ to any single primitive residue pair modulo a fixed integer $m_0$. A primitive residue pair means that no prime divisor of $m_0$ divides both coordinates. All these residue pairs have the same limiting proportion. In particular one third of the ordinary levels have even order $h$.

**Proof.** Represent each orbit once by
$$
      -\tfrac12\log\lambda\le t=\log((x+sy)/\sqrt D)
                           <\tfrac12\log\lambda.
$$
In variables $(D,t)$ the area element is $dD\,dt/(2s)$ by taking $x+sy$ and $sy-x$ as intermediate coordinates. The region with $D\le Y$ is a dilation by $\sqrt Y$ of a bounded region with piecewise smooth boundary, up to endpoints. Its primitive lattice count is area divided by $\zeta(2)$ plus $o(Y)$ by inclusion-exclusion over common divisors. For example the error from ordinary lattice counting in the dilations by $\sqrt Y/j$ is $O(\sqrt Y/j+1)$ each for $j=O(\sqrt Y)$. This proves the first assertion.

For (5) work instead with the integer pair $(b,h)$ and the strip coordinate $E=sh-b$. On any fixed subinterval of that strip the exact formula $D=2sh E-E^2$ gives
$$
                  h/Y\ \le\ 1/(2sE)+O(1/Y).
$$
Without a common divisor restriction, the points in coordinates $(h/Y,E)$ have limiting counting measure $Y\,du\,dE$ in the sense of integration on bounded Jordan measurable regions with $u=h/Y>0$. Indeed on rectangles this is equidistribution of $sh$ modulo one, splitting the $E$ range into pieces of length at most one, followed by rectangle approximation. With both coordinates restricted to specified residues modulo $m$, the measure acquires factor $1/m^2$ by applying the same argument to $h$ on an arithmetic progression and to the translated fractional parts of $sh/m$.

For the common divisor sieve, a divisor $j$ of both coordinates requires $s(h/j)-b/j=E/j$. Since $\|s n\|_{\mathbb T}\gg1/n$ by taking norms, necessarily $j\ll\sqrt Y$. For large $j$, there are $O(1+Y/j^2)$ choices by spacing $\gg j/Y$ for the fractional parts of $s(h/j)$ in an interval of length $O(1/j)$. Thus the total for $j>J$ is $O(\sqrt Y+Y/J)$. This proves the primitive density factor $1/\zeta(2)$. In a specified primitive residue pair modulo $m_0$ the factor is $m_0^{-2}\prod_{p\nmid m_0}(1-p^{-2})$ by the Chinese remainder theorem. The finitely many excluded small $h$ are immaterial.

Changing from $u$ to $D/Y$ now gives density $1/(2sE)$ before the primitive factor, proving the joint law and the middle limit of (7). By Theorem 2 the positive region is $2sh(E-2)>E^2+E$, with limiting lower endpoint $E=2$. The boundary has area zero, so integration on $(2,6-2s)$ proves the last limit. $\square$

These are counts of **orbits with drops in the scaled limiting score**, where each primitive orbit is given equal weight up to the norm cutoff. Taking the grid limit first is essential. In particular $.526324\ldots$ and $.180264\ldots$ do not estimate the natural density of integers with $J(n)>0$.

## 4. A localization lemma for all orders

Use a passing order $h\ge2$ and its notation in Theorem 1. The following statement refers to real finite packings. In [TwoAtoms (5)](TwoAtoms.md) replace $b$ by $h$ and the subtracted site count $b-1$ by $p$. In other words use
$$
 \begin{aligned}
 u&=2v-(B/v)A(h Z/N-p),\\
 E_0&=(v,h_0)+B\left[-(hA/N)J-A(h T/N-p)\bar J\right]
 \end{aligned}
$$
and solve the same two equations for $\xi,A$ near $1/s,K$. The implicit function proof works since $\delta>0$. The parameter $N(u-1)/B$ tends to $\mu_h$. This follows by averaging the two equal squared-length equations with high proportion $hT/N-p$. The centered term in the $\bar J$ direction has zero mean, the linear $J$ term gives $-hA(1+o(1))$ on the scale $N/(2B)$, and the limiting variance of the $\bar J$ term is $K-1$. If $h$ is even, take any reflected set of $h$ indices for which both $T$ and $Z$ windows count $p$ or $p+1$. Giving them equal mass $A$ realizes $u$ exactly. Such sets exist with all physical positions tending to minimizers of $\Phi$, by starting with reflection-paired phases $(i+1/2)/h$ with strict margins and using the irrational horizontal moves as in TwoAtoms §4. The level is interior by Theorem 1 and the strict lower construction of TwoAtoms §2.

**Lemma 4.** Suppose actual separations are strictly larger than $u$ in the enlarged square and the mass in (2) of TwoAtoms has limit $r_h$. Then the phase limit consists of $h$ equal sites as in (4). The first line of TwoAtoms (8) holds with $b=h$, and in cyclic lifts of the median indices
$$
    c_{i+p}-c_i\le T+O(1)\ \text{for all }i,\qquad
    c_{i+p}-c_i=T+O(1)\ \text{for at least one }i.                 \tag{8}
$$
This includes arbitrarily small strict improvements and allows an arbitrary fixed primitive orbit. At the same separation without strict improvement, the first line and the upper inequalities still hold.

**Proof.** By the limit argument of Theorem 1 the mass forces $\mu=\mu_h$ and the binary window limit with the stated sites. Use TwoAtoms (6)–(7) with
$$
 H_i=W_i^T(x)-pA,\qquad Y'_i=W_i^Z(x)-pA,\qquad
 W_i^t(x)=\sum_{j=0}^{t-1}x_{i+j}.
$$
The exact vector calculation is unchanged. We verify the changes in the proof of Lemma 2 there.

The low intervals are $(X_i,X_i+l_i)$, where $l_i=X_{i+p+1}-X_i-z\ge L$. The cuts are $\mathcal A\cup(\mathcal A-z)$. For each limiting configuration fix neighborhoods of common radius $\eta$ as in TwoAtoms §5.1, also taking $10\eta$ smaller than every strictly positive $s_i=z-(X_{i+p}-X_i)$. Use $d_0$ there. If $d_0=0$ then (9) there holds with zero right sides and (12)–(13) still apply. In the normalization arguments use only $d_0>0$. The upper bound $H_m\le A+O(d_0)$ follows since a window can meet at most $p+1$ neighborhoods by (4). The last bound of TwoAtoms (9) follows from the exact diagonal inequality as there.

For a right tail at $X_i$ take start $X_i+t$ with $v_1/2<t<3v_1/4$ for a fixed $0<v_1<\eta$, using the sampling proof of TwoAtoms §5.1. The window contains the right tail of $i$, all intervening neighborhoods, and the beginning of $i+p$ up to $X_{i+p}+s_i+t+o(1)$. Thus the tail past $v_1$ is $O_{v_1}(d_0)$ plus at most the tail past $v_1/3$ at $i+p$ if $s_i=0$. For a left tail at $i+p$ take the start $X_{i+p}-z-t$. The error is at most the left tail at $i$ past $v_1/3$ when $s_i=0$, plus $O_{v_1}(d_0)$. These iterations stop in at most $h$ steps since $(h,p)=1$ and $\sum s_i=\delta>0$. This proves the exterior estimate on every compact set off the sites.

In TwoAtoms §5.2 the local limits now satisfy $V(t)=f_\infty(t+z)-f_\infty(t)$, with $\mathcal L$ the new low set. All product-limit arguments up to and including (11) there are unchanged. For the last test use
$$
  w=(K/L)\mathbf1_{\bigcup_i (X_i,X_i+L)},\qquad
           C(t)=\int_{t-z}^t w(v)\,dv-pK .
$$
The averaging over translates of the original atomic measure gives $C\ge0$. Also $\int C=1$. Every $C(X_i)=0$, since summing its integrals at the sites counts exactly $p$ sites on the support of $w$ almost everywhere. The derivative is $w(t)-w(t-z)$, giving the same integration by parts. Since $w$ is supported on low intervals and $K/L<2\theta K$, the conclusion is $V=0$ almost everywhere on the low set, with $\beta=\gamma=0$.

For $0<t<L$ and almost every such $t$, monotonicity in a gap gives
$$
       f_\infty(X_i+t)=f_\infty(X_{i+p}+s_i+t)
                            \ge f_\infty(X_{i+p}+t).
$$
Going around the cycle gives equality. For some $s_i>0$ the resulting intervals overlap and force the common value to be constant in $t$. This fixes the same constant up to $X_{i+p}+s_i+L$ in each indicated gap. For an offset $v_1>s_i$ in the gap following $X_{i+p}$ use the low identity backwards to identify its value with that at offset $v_1-s_i$ in the gap following $X_i$. This is valid since $l_i=X_{i+p+1}-X_{i+p}-s_i$. Each full circuit subtracts $\delta>0$, so almost every point is covered. The rest of the contradiction to (10) of TwoAtoms is unchanged.

The sampled horizontal test (12) there and the cumulative argument (13) use only the bounded cut set, the low intervals, and the centered window modulo $A$. Thus $Nd_0=O(1)$ and the same first moment bound follows. With $d_0=0$ the exterior estimate is immediate from the right and left tail arguments, and the moment proof applies directly without normalization. For the collapsed masses a positive excess $c_{i+p}-c_i-T$ gives that many starts with fewer than $p$ sites in a $T$ window, using the fixed gap lower bound and $c_{i+p}-c_i\le T+o(N)$. The absolute penalty sum is bounded, giving the upper inequalities of (8).

Finally suppose that $\Delta>0$ and all margins $T-(c_{i+p}-c_i)$ diverge. Near the coincident cut $X_i=X_{i+p}-z$, put $d=T-(c_{i+p}-c_i)$. In local lifts the start passes the ending cluster's median at $c_{i+p}-T=c_i-d$, then the beginning cluster's median at $c_i$. In a string of radius $\sqrt d$ at the former the beginning cluster is fully included up to an error $O(d_0+Nd_0/d)$ by the retained tail bound (13) of TwoAtoms. At the latter the ending cluster is fully included up to the same error. In each case the $p-1$ intervening clusters are included up to $O(d_0)$ by the exterior estimate. The negative part of $H$ on those strings is therefore negligible after division by $Nd_0$. The remainder of the neighborhood is handled by (12)–(13) there exactly as in the last paragraph of that proof. At other cuts $p$ clusters are included up to $O(d_0)$ without the strings. This gives the impossible concentration estimate (10) of TwoAtoms. Hence one margin is bounded after extraction. $\square$

Strict improvement in Lemma 4 forces a close pair in diagonal indices after a horizontal move. With two sites it forces both locations to corners. With four sites away from walls it forces two reflected pairs, as used in [FourOrbits](FourOrbits.md). With more sites there may be several choices of adjacent pairs and no implication of a true jump from this lemma alone.
