# A second jump at parameter 23 and a fourth orbit with genuine jumps

We complete the passage from [the limiting classification](AllLevels.md) to genuine jumps in all cases of orders two and four. The proof uses the signed separation range of [TwoAtoms](TwoAtoms.md) and two different horizontal shift tests. The step has to be reversed for parameter 23. Both parities of the grid are included throughout.

## 1. Statement

Put $s=\sqrt3$, $\lambda=2+s$ and use either row in the table:
$$
\begin{array}{c|r|c|c|c}
 (x,y)&D&z&p&\mu_4\\\hline
 (-2,3)&23&(16+s)/23&3&-11.4337\ldots\\
 (-1,4)&47&(12+s)/47&1&9.7194\ldots
\end{array}
$$
Use $M+sk=(x+sy)\lambda^j$, $n=(M+1)(k+1)/2$ for large $j$. As in AllLevels, set
$$
         K=1/(4z-p),\quad \theta=D/(4s),\quad
         r_4=4K,\quad \mu_4=\theta(K-1)-r_4 .
$$
Write $a_4=u/\ell$ for the spacing defined by [AllLevels §4](AllLevels.md) at order four.

**Theorem 1.** For all sufficiently large $j$, in both rows
$$
             0<a_4<T_n,\qquad F_n(a_4)-F_n(a_4+)>\frac1{20k}.     \tag{1}
$$
In the first row there is also the [two-atom jump](TwoAtoms.md) of size greater than $.15$ at $t_2$ with
$$
            t_2-a_4\ \sim\ \frac{23(\mu_2-\mu_4)}{48}\,k^{-5}>0
            \quad\text{in leading order}.                        \tag{2}
$$
In particular $J(n)\ge2$ in that row. Here $t_2$ denotes the **spacing** from TwoAtoms (5), with $\mu_2=-.8844\ldots$. Formula (2) follows from the two limiting parameters and $B/(N\ell)\sim D/(48k^5)$.

Together with [Populations](Populations.md) and TwoAtoms we now have four different primitive orbits with actual jumps. Their population distribution is computed in §6. The four limiting levels on the first orbit in Theorem 1 give no automatic conclusion about the other two levels at finite $n$.

## 2. Strict competitors and the discrete primitive

We use the grid notation of TwoAtoms §§2,4, in particular the physical map $\pi$, the even reference grid $X$, the index period $N=2Mk$, the steps $T=Z-1,Z$ and the basis $J,\bar J$ involving $\xi$. Write
$$
   \alpha=\begin{cases}1-Z/N&D=23,\\Z/N&D=47,\end{cases}
       \qquad R=\alpha N.
$$
Here $R$ is an index step and acts as a horizontal move by $-2$ or $2$, respectively. Let $S_*$ be the maximum score over constructions in AllLevels §4 with four sites, reflected under $i\mapsto-1-i$, all short and long window counts equal to $p$ or $p+1$. They have actual spacing $a_4$. The two cases pass AllLevels (2) with $L=1-z$ or $1-3z$, respectively, proving interiority and the mass gap. Moreover these constructions attain gain tending to $c_D P_*r_4$ by choosing all four sites near minimizers of $\Phi$.

Take a putative sequence of strict competitors $Y$ with $k(S_*-S(Y))\le1/20+o(1)$, allowing $S(Y)>S_*$. By the global score reduction, the upper mass bound and the mass gap, every extracted limit must have $r=r_4$. Thus AllLevels Lemma 4 applies. Let $P_m$ be the zero mean discrete score primitive of [InfiniteJumps (4)](../square/InfiniteJumps.md) with $b$ there replaced by $\xi$ here. We use
$$
       P_{-1-m}=P_m=P_{m+N/2},\qquad
       P_m/\ell=\Phi(\pi(m))+o(1),\qquad P_m-P_{m-1}=O(1).
$$
Indeed the grids are coprime with opposite parities, so the half-period identity holds by [Populations §2](Populations.md), and the uniform primitive convergence holds as in InfiniteJumps §2 with the same limiting physical potential. Its proof uses coprimality, $M/k=s+O(k^{-2})$, the irrational phase steps on the walls and $\xi-1/(2h_0)=O(B)$.

Using the mass variables $x_m$ of AllLevels §4, one has the two estimates
$$
 S(Y)-S(X)\le -\frac{nB}{4\ell}\sum_m P_m x_m+O(k^{-2}),\qquad
              \frac{k nB}{4\ell}\to D/64 ,                       \tag{3}
$$
with equality to the same error on the constructions. As in InfiniteJumps (6), the Taylor remainder is $O(n^2B^2/\ell^2)$ and the wall normal contribution for an arbitrary competitor is nonpositive. The wall tangent terms are included by doubling the weights on single walls. The formula then follows by summation by parts.

The first moments of AllLevels Lemma 4 and the limiting gain force all four median positions to tend to minimizers of $\Phi$ after extraction. Such a minimizer is off the walls, and the directional derivative along a positive diagonal vanishes there by InfiniteJumps §2.1. In particular bounded shifts along the diagonal cost $o(1)$ in $P$ near any of the medians. As in InfiniteJumps (8),
$$
                     \sum_m P_m x_m\ge A\sum_{i=1}^4 P_{c_i}-o(1).
$$
For clarity, on a segment of length $\eta k$ from a median, with $\eta$ small, each difference of $P$ is $o(1)+\omega(\eta)$ by the interior gradient formula, with $\omega(\eta)\to0$. Use the moment bound there. The remaining positive mass is $O(1/(\eta k))$, with $P_m-P_{c_i}\ge-o(k)$ uniformly. The negative mass and total mass errors cost $O(k/N)$. Let $\eta\downarrow0$.

For $D=23$ equation (8) of AllLevels means every gap is at least $N-T-O(1)$, one being $N-T+O(1)$. For $D=47$ every gap is at most $T+O(1)$ and one is $T+O(1)$. In either case an adjacent pair is $m,m+R$ to bounded error. Reflection permutes all medians to bounded error. A fixed site or a pair fixed as a set would give $2m=O(1)$ or $2m+R=O(1)$ modulo $N$ at one of these sites, forcing physical corners. Therefore the pair and its reflection account for the four sites, in order $m,m+R,-1-m-R,-1-m$, and
$$
                     \sum_m P_m x_m\ge 2A(P_m+P_{m+R})-o(1).      \tag{4}
$$
The index on the right now denotes a first site of the pair.

## 3. Phase intervals for a comparison packing

Take $t=m/N\bmod (1/2)$ in $[0,1/2)$. The other two gaps as fractions of $N$ are $2t,1-2t-2\alpha$ to $O(1/N)$. To see the choice of representatives, the gap from $-1-m$ to $m$ is $2t+1/N$ modulo one. It is bounded away from zero and one by (4) of AllLevels and the other positive gaps. Exchanging the two pairs changes $t$ to $1/2-\alpha-t-1/N$ modulo $1/2$. Thus we can arrange
$$
 \begin{array}{c|c|c}
 D&\text{range of }t &\text{allowed comparison distance }d\\\hline
 23 &(\alpha/2,1/4-\alpha/2)&(\alpha/2,1/4-\alpha/2)\\
 47 &((1-3\alpha)/2,1/4-\alpha/2)&(1/4-\alpha/2,\alpha/2)
 \end{array}                                                      \tag{5}
$$
For strict endpoints and later tests note that $m$ has index distance $\gg k$ from any fixed phase breakpoint $(u+2v'\alpha)/4$ multiplied by $N$, for integers $u,v'$. Indeed $R/2$ is zero modulo $k$ up to a possible multiple of $N/2$, and is $\pm1$ modulo $M$. Also $N/4$ is a multiple of $M$ if $k$ is even and a multiple of $k$ if $M$ is even. Proximity would contradict the physical wall avoidance. This handles both parities of $k$ and all breakpoints used below.

For an integer $j'$ with $d=\operatorname{dist}(t+j'\alpha,\tfrac12\mathbb Z)$ in the indicated comparison interval take $l=m+j'R$ and the set
$$
                    l,\ -1-l,\ l+N/2,\ -1-l+N/2 .
$$
Its cyclic gaps alternate between $2d$ and $1/2-2d$ in fractional units up to $O(1/N)$, with adjacent sums exactly $1/2$. For $D=23$ both gaps exceed $(N-T)/N$ so complementary windows contain zero or one site. For $D=47$ both gaps are below $T/N$ and adjacent sums exceed $Z/N$. Thus in both cases we have the required construction for $S_*$ and the four primitive values equal $P_l$.

## 4. Curvature with either orientation

Let $c_1=(2-2/s)\int_{[0,1]^2} x/\sqrt{x^2+y^2}\,dx\,dy>.29$ as in InfiniteJumps. Set
$$
  C_b(t)=\#\{j\in\mathbb Z:|t-j/2|<b\},\qquad
  B_\alpha(t)=C_\alpha(t)+2C_{\alpha/2}(t).
$$
At any of the bounded horizontal shifts of $m$, writing $a$ for its phase,
$$
 \frac{P_{m+R}+P_{m-R}-2P_m}{c_1}=
 \begin{cases}
        B_\alpha(a)-8\alpha+o(1),&D=23,\\
        8\alpha-B_\alpha(a)+o(1),&D=47,
 \end{cases}                                                      \tag{6}
$$
where $m$ on the left is shifted as well.

We justify the two changes to the calculation of InfiniteJumps §4. Its negative mixed difference has the same negligible dispersed part, by the two-step telescoping estimates in §4.1 there. Those bounds use $M\asymp k$, coprimality and the irrational limiting horizontal step, with no restriction to $z<1/3$. The same wall tangent terms give the corner increments there. In detail the two included corners contribute the pair of steps $-c_1,+c_1$ about their respective phases at displacements $-Z/N,+Z/N$. The other two contribute $-2c_1,+2c_1$ at $-Z/(2N),+Z/(2N)$. Each kind has one phase $0$ and one $1/2$. For even $k$, $R'$ is odd in $L'k+R'M=1$ and the phases $(iL'+jR')/2$ of the corners $(iM,jk)$ have that property. For even $M$ instead $L'$ is odd and the same property holds with inclusion determined by $j$. The bounded offsets in merging these increments only affect locations at bounded index distance from a wall.

The zero mean condition therefore gives the staircase $8b-C_b-2C_{b/2}$ with $b=Z/N$. These counts include overlapping translates. The two mean counts are $4b,2b$. For $D=47$ this is the desired answer. For $D=23$ the second difference is unchanged by reversing the horizontal step. Away from endpoints $C_{1-\alpha}=4-C_\alpha$ and $C_{(1-\alpha)/2}=2-C_{\alpha/2}$ by complementation modulo $1/2$. This gives (6).

## 5. Six affine checks

We claim that $j'$ in §3 can be chosen to give
$$
               2P_{m+j'R}-P_m-P_{m+R}\le -c_1/40+o(1).            \tag{7}
$$
Put $v_1=(P_{m+R}-P_m)/c_1$. For $D=23$, if $v_1\ge1/40$ use $j'=0$. For $D=47$, if $v_1\le-1/40$ use $j'=1$. These are in the comparison intervals of (5). For the remaining cases subdivide the $t$ interval from left to right at the two interior cuts
$$
\begin{array}{c|cc}
 D&\text{first}&\text{second}\\\hline
 23 &(22-94\alpha)/4 &(6-24\alpha)/4\\
 47 &(-12+42\alpha)/4&(-2+8\alpha)/4
\end{array}
$$
In that order use the shifts in the table. The word lists $B_\alpha(t+i\alpha)$ at increasing $i$, for $1\le i<j'$ when $j'>0$, and $j'<i\le0$ when $j'<0$. Its weighted sum with weights $|i-j'|$ is $U$.
$$
\begin{array}{r|r|l|r}
 D & j' &\text{word}&U\\\hline
 23&23&1313031313113131303131&460\\
 23&24&13130313131131313031313&503\\
 23&24&13131303131131313031313&505\\
 47&-10&3231331323&132\\
 47&-11&13231331323&157\\
 47&-11&13231332313&155
\end{array}
$$
For the check take $.22904126\le\alpha\le.22904128$ for 23 and $.29217128\le\alpha\le.29217131$ for 47. The limits are interior by squaring. In each trapezoid one translate by a half-integer suffices for each individual test. For 23 the values $3,1,0$ correspond to distances from a half-integer below $\alpha/2$, from $\alpha/2$ to $\alpha$, and above $\alpha$. For 47 the values $3,1,2$ have the analogous description with second cutoff $1/2-\alpha$. Test each affine interval and the comparison distance of $j'$ at the four vertices, allowing one-sided equality by the breakpoint exclusion in §3. [The rational verifier](../../scripts/peak_paths/four_orbits.py) performs precisely these checks and verifies
$$
 \begin{cases}
  U-4j'(j'-1)\alpha<-.72,& D=23,\\
  4j'(j'-1)\alpha-U<-.72,& D=47.
 \end{cases}
$$
By summing (6) the left side of (7) divided by $c_1$ is at most
$$
             (2j'-1)v_1-1.44+o(1)\le 47/40-1.44+o(1)
$$
when the table is needed. This proves (7) without estimating the first difference itself.

Use the comparison packing in (3) and apply (4) and (7). Along any putative violating sequence
$$
     \liminf k(S_*-S(Y))\ge \frac D{64}\frac{2K c_1}{40}
                                      >\frac1{20}.
$$
This contradicts the chosen sequence. Taking the supremum over **all** strictly improving packings proves (1).

## 6. A count, a ratio and progressions

Let $A_r(X)=\#\{2\le n\le X:J(n)\ge r\}$. Then
$$
   A_1(X)\ge\frac{4\log X}{\log(7+4s)}-O(1),\qquad
   A_2(X)\ge\frac{2\log X}{\log(7+4s)}-O(1).                     \tag{8}
$$
Every sufficiently large interval
$$
       (X,GX),\qquad G=\left(\frac{3+4s}{-1+4s}\right)^2
                        =2.804756\ldots<3
$$
contains an $n$ with $J(n)\ge1$. The same is true in $(X,10X)$ with $J(n)\ge2$. Every residue class modulo eight contains infinitely many $n$ with a jump. More precisely, the image of the four sequences modulo $2^d$ for $d\ge7$ is **exactly**
$$
         n\not\equiv1\bmod8
            \quad\text{or}\quad n\equiv1\bmod32
            \quad\text{or}\quad n\equiv113\bmod128 ,              \tag{9}
$$
of proportion $117/128$ among residue classes.

Indeed in increasing order the seeds have positive embeddings
$$
          U_1=-2+3s,\qquad U_2=1+2s,\qquad
          U_3=-1+4s,\qquad U_4=3+4s<\lambda U_1 .
$$
Use the growth formula in TwoAtoms §7. The four populations at exponent $j$ have leading terms $U_i^2\lambda^{2j}/(8s)$, so they eventually interlace and are distinct. The largest limiting ratio of successive populations is $G$, with approach from below by the positive linear corrections. The other limiting ratios are below two. For two jumps use just $U_1,U_4$, since [Populations](Populations.md) gives $\gg\sqrt n$ jumps for $U_4$. The larger ratio is $(U_4/U_1)^2<10$. This proves (8) and the interval assertions.

In the table of TwoAtoms §7.1, add the row
$$
       D=47,\qquad (0,44,525,6975),\quad
          (0,24,8,0),\quad(16,16,16,16).
$$
Thus this orbit contains all lifts of $4,5\bmod8$ and all lifts of $0,31\bmod32$, with no other classes. The last two classes were covered already. Combining with the other three rows gives (9), with recurrence for each class at arbitrarily large indices. In particular for each fixed class in (9) the parameter can be chosen arbitrarily large with a jump $\gg 1/\sqrt n$ by the four proved bounds.

All the estimates for arbitrary populations in this section are lower bounds on occurrence. The density of the four witness sequences is zero. There is still no density conclusion or lower bound on the complementary set $\{n:J(n)=0\}$ from counting these sequences.
