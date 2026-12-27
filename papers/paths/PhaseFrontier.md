# How many discontinuities can the leading phase problem have?

This note treats arbitrary **fixed** primitive Pell parameters. We obtain a classification at the scale of the separation parameter $\mu$, one scale coarser than the study of individual jumps. For each primitive family the limiting optimization problem has at most one interior right drop at a positive value of $\mu$. Its location and existence are decided by an integer recurrence. The number of equal atoms at this drop can be arbitrarily large as the family varies.

The case of parameter 39 illustrates why this result is consistent with [many genuine jumps at a single population](WholePeak.md). One jump of the limiting problem resolves into many different jumps on a finer grid. This note alone does not count jumps at a finite population.

**Update.** [AllLevels](AllLevels.md) extends the classification to negative parameters and counts the orbits with limiting drops. [TwoAtoms](TwoAtoms.md) and [FourOrbits](FourOrbits.md) prove genuine finite-population jumps for every two- and four-atom case.

## 1. The phase problem

Write $s=\sqrt3$. Start from relatively prime integers $x,y$ with $y>0$ and $D=3y^2-x^2>0$. Take $l y+v x=1$ and $a=xl+3yv$. Put
$$
 z=\{(s-a)/D\},\qquad \theta=D/(4s).
$$
These parameters do not depend on the choice of Bézout coefficients. They are unchanged on multiplying $x+s y$ by a power of $2+s$, as in [ResidualRows §2](../square/ResidualRows.md).

Let $\rho$ range over positive finite measures on the unit circle. Put
$$
 r=\rho(\mathbb T),\qquad d(t)=\rho((t,t+z])-rz,\qquad
 H=\int d^2,\qquad \mu(\rho)=\theta H-r .
$$
Impose $d\ge-1$ almost everywhere. For the maximum score also require evenness of $\rho$. Write
$$
 \mu_{\max}=\max_{\rho\ {\rm even}}\mu(\rho),\qquad
 R(m)=\max\{r:\rho\ {\rm even},\ \mu(\rho)\ge m\}\qquad(0\le m\le\mu_{\max}).
$$
The zero measure is allowed. We justify compactness below. For integers $h>0$ and $p=\lfloor hz\rfloor$ set
$$
 \delta_h=hz-p,\qquad r_h=h/\delta_h,\qquad
 \mu_h=\theta(1/\delta_h-1)-r_h .
$$
The even measure with one atom of size $1/\delta_h$ at each of the $h$ equally spaced points $i/h$ realizes these values. Up to null sets its windows contain $p$ or $p+1$ atoms.

**Classification.** Start with the two fractions
$$
             p/H_0=0/1,\qquad c/q=1/\lfloor1/z\rfloor .
$$
In this recurrence $H_0$ is an integer, unrelated to the variance $H$. Write $\delta=H_0z-p$ and $L=c-qz$. While $\theta L>1$ do the following, using the new lower fraction in the second step.
$$
 \begin{array}{ll}
  (p,H_0)\gets(p+c,H_0+q),&\delta\gets H_0 z-p,\\
  j=\lfloor L/\delta\rfloor,\quad(c,q)\gets(c+jp,q+jH_0),
                 &L\gets c-qz .
 \end{array}                                                       \tag{1}
$$
At termination set $h=H_0+q$. Then
$$
                \mu_{\max}=\max(0,\mu_{H_0}).
$$
In the open interval $0<m<\mu_{\max}$, the function $R$ has a right drop if and only if $\mu_h>0$, and then only at $m=\mu_h$. More precisely,
$$
              R(\mu_h)=r_h,\qquad R(\mu_h+)<r_h.                 \tag{2}
$$
For example for $D=39$ and seed $(3,4)$ the initial pair $0/1,1/3$ is already terminal. The answer is the four-atom level of TwoPeaks. Section 7 relates this statement to the square.

## 2. Bounds from consecutive windows

Throughout (1),
$$
        H_0 c-q p=1,\qquad 0<L<\delta,\qquad H_0 L+q\delta=1 .
$$
The upper fraction is changed by as many additions as preserve a positive upper error. All inequalities are strict by irrationality. If the procedure continued indefinitely, $H_0$ would tend to infinity and $L<1/H_0$ would tend to zero. The equality $\theta L=1$ is impossible since it would give an integer equal to $(q+4)s$.

Consider $q$ consecutive windows. Their total $d$ is $Lr$ minus the mass of the omitted arc of length $L$. As all but one summand are at least $-1$, we have
$$
    d\le q-1+Lr,\qquad H\le q-1+Lr,\qquad
               \mu(\rho)\le\theta(q-1)+(\theta L-1)r.             \tag{3}
$$
The variance bound follows from the two pointwise bounds and mean zero. Both $r_{H_0}$ and $r_{H_0+q}$ attain this affine bound since $H_0L+q\delta=1$ and the new lower error is $\delta-L$. Before the first such segment the elementary bound $d\le (1-z)r$ gives $\mu(\rho)\le(\theta(1-z)-1)r$, sharp at zero and at $r_1$. The successive $r_{H_0}$ increase strictly. Thus the successive positive slopes followed by the terminal negative slope prove the maximum formula, with the possible exception of the initial nonpositive slope. If $\theta(1-z)\le1$ then already $\theta L<1$ at the initial pair and the maximum is zero. When the initial pair is terminal with $\theta(1-z)>1$, the first segment is increasing and the conclusion is the same.

The terminal bound proves boundedness of $r$ for $\mu\ge0$. Under weak convergence at bounded mass the window functions converge almost everywhere and in $L^2$, by bounded convergence off a countable set of starts. This proves compactness for the maxima in §1 and left continuity of $R$ at positive $m$. Also $R(m)>r_{H_0}$ at every positive $m<\mu_{\max}$ by adding a small uniform measure to the maximizer of $\mu$. Such an addition preserves $d$ and decreases $\mu$ only by the added mass.

## 3. Necessity of an equal-weight candidate at a drop

Suppose $R(m)>R(m+)$ at an interior positive $m$, and take an even maximizer $\rho$. Necessarily $\mu(\rho)=m$. Every even admissible measure of mass sufficiently close to $r=R(m)$ has $\mu\le m$ by the definition of the right limit. This implies that the linear functional on **all** admissible measures
$$
                   \mathcal L(\nu)=2\theta\int d_\rho d_\nu-r_\nu
$$
is maximized at $\rho$. Indeed symmetrizing a competitor under $x\mapsto-x$ preserves the functional by the reflection of starts $t\mapsto-t-z$. Along the segment to this symmetrization the first derivative is $\mathcal L(\nu)-\mathcal L(\rho)$. A positive value is impossible. At equality the quadratic term $\theta\int(d_{\nu_{\rm even}}-d_\rho)^2$ must vanish too, where $\nu_{\rm even}$ denotes the symmetrization. It follows in particular that $r_\nu=r$. Note $\mathcal L(\rho)=2m+r>0$.

On any fixed finite support the admissible weights form a compact polytope. In fact a nonzero recession direction would be a positive measure whose window difference is nonnegative, hence zero by its integral. The distributional derivative of the window mass then makes the measure invariant under irrational rotation, impossible for a nonzero measure of finite support. Only starts with neither endpoint at a support point are needed.

At a nonzero vertex, remove all zero positions and let $b$ denote the number of positive positions. At least $b$ different tight windows are required, counting distinct subsets of positions. They all have the same mass $r_\nu z-1$. If this is zero all tight subsets are empty, so $b=1$. Otherwise none is empty, full or strictly contained in another. Thus for each first position at most one tight subset is possible. There are exactly $b$, one per first position. Their last positions are strictly increasing in lifted cyclic order by noncontainment, so all have the same cardinality $p'$. Subtraction gives equality of weights $p'$ steps apart. We must have $\gcd(b,p')=1$, since otherwise changing the weights on the residue classes by constants of sum zero preserves all tight sums and the total, in both directions. Thus the weights are equal. Every window contains $p'$ or $p'+1$ positions, since in a window containing $p'+2$ the middle $p'$ could have no tight window excluding both outside neighbors. Integration gives $p'=\lfloor bz\rfloor$ and the weights are $1/\delta_b$. The one-point case gives the same formula with $p'=0$.

Approximate $\rho$ by feasible finite measures. One may convolve with a positive approximate identity, shrink the result by a factor approaching one from below to get strict slack, and then discretize as in [LowPeak §1](LowPeak.md). On each of their supports choose a vertex maximizing $\mathcal L$. The functional values tend to $\mathcal L(\rho)$. The masses stay bounded since $\int|d_\nu|\le2$ gives $\mathcal L(\nu)\le4\theta\|d_\rho\|_\infty-r_\nu$. Thus $b\le r_\nu$ is bounded on these nonzero vertices. Take a weak limit along a subsequence with fixed $b$. By the preceding derivative test its mass is $r$ and the symmetrized window difference equals $d_\rho$. Its own variance is at least that of $\rho$, hence $\mu_b\ge m$. But the equally spaced **even** example has the same mass and parameter $\mu_b$. Strict inequality would contradict the right drop. We have proved
$$
          R(m)=r_b>r_{H_0},\qquad m=\mu_b>0,\qquad b<\theta,\qquad
          \gcd(b,\lfloor bz\rfloor)=1 .                          \tag{4}
$$
The argument does not assume that vertices of an even slice are vertices of the original polytope.


## 4. Arithmetic at the terminal pair

Retain the terminal integers of (1). The strict inequality of masses in (4) means
$$
                     p/H_0<p'/b< z<c/q .
$$
By the determinant one relation,
$$
                (b,p')=A(H_0,p)+B(q,c),\qquad A,B\in\mathbb Z_{>0}.
                                                                    \tag{5}
$$
We show $B=1$. This is where the Pell relation between $z$ and $\theta$ matters.

Write $z=(s-a')/D$ with $a'\equiv a\bmod D$ and $w=D c+qa'$. Then
$$
                  \epsilon=w-s q=D L\in(0,4s) .
$$
The integer pair $(w,q)$ lies in the lattice generated by $(x,y),(3y,x)$. Indeed $ay\equiv x$ and $ax\equiv3y$ modulo $D$, and this lattice and the congruence $w\equiv aq$ have the same index $D$. Hence
$$
            d=(w^2-3q^2)/D=3v_2^2-v_1^2
$$
for integers $v_1,v_2$, by taking norms in $w+s q=(x+s y)(v_1+s v_2)$. This positive integer is at least two and never $1\bmod3$.

If $B\ge2$ then $2q+1\le b<\theta$ and
$$
       4s(2q+1)<D=\epsilon(2s q+\epsilon)/d<12q+24 .
$$
Thus $q\le9$. The only quadruples $(q,w,d,D)$ with these inequalities, $0<w-sq<4s$ and the indicated residue restriction on $d$ are
$$
                   (1,7,2,23),\quad(2,10,2,44),\quad(7,19,2,107).
$$
For a short direct check (also implemented in [frontier.py](../../scripts/peak_paths/frontier.py)), for $q=1,\ldots,9$ take the integers $sq<w<s(q+4)$ and the divisors $d\ge2$ of $w^2-3q^2$ with $d\not\equiv1\bmod3$ and quotient above $4s(2q+1)$. In the first case $c=1$ and $\theta(1-z)=\theta L<1$, so there is no positive maximum. In the second $D$ is divisible by four, impossible for a primitive seed by squares modulo four. In the third $c\equiv6\bmod7$ from $w\equiv Dc\bmod q$, so $H_0\equiv6\bmod7$ by the determinant. This gives $b\ge20>\theta$. This proves $B=1$.

We will also need the following fact whenever $H_0+q<\theta$.
$$
                            2\theta L>1 .                          \tag{6}
$$
Indeed otherwise $\epsilon\le2s$ and $2D\le\epsilon(2s q+\epsilon)\le12(q+1)$, contradicting $D>4s(q+1)$.

## 5. Excluding the intermediate fractions

Suppose $B=1$ and $A\ge2$. We construct symmetric weights and positions of mass approaching $r_b$ from below, with parameter strictly larger than $\mu_b$. Write $j=b-H_0$. Then $j p'\equiv-1\bmod b$ since $H_0p'-bp=1$. Set
$$
               \lambda=(1-j\delta_b)/b=\delta-\delta_b<0,
$$
using $\delta_b=A\delta-L$ and $0<L<\delta$. In particular $1\le p'<b$.

Indices in this paragraph are cyclic modulo $b$. Choose nonnegative numbers $s_i$ with $s_{-i}=s_i$ and sum $\delta_b$. Prescribe successive gaps
$$
       g_i=\lambda+\sum_{v=1}^j s_{i-vp'},\qquad
       l_i=g_{i+p'}-s_i=\lambda+\sum_{v=1}^{j-1}s_{i-vp'} .
$$
For constant $s_i$ we have $l_i=(1-\delta_b)/b>0$. For $s$ concentrated at zero, $l_0=\lambda<0$ and no $l_i$ is smaller. Interpolate so that $l_0$ is positive and less than $1/(2\theta)$, keeping every $l_i\ge l_0$. All gaps are then positive and they sum to one. We have $g_i=g_{p'-1-i}$ and $l_i=l_{-1-i}$ by $jp'\equiv-1$. Choose lifted positions $X_{i+1}-X_i=g_i$, $X_{i+b}=X_i+1$ with $X_i=-X_{p'-i}$ after translation. Since $g_{i+p'}-g_i=s_i-s_{i+1}$, summing the $p'$ successive gaps gives $X_{i+p'}-X_i=z-s_i$ by its mean. Thus the length of the interval of starts seeing exactly the $p'$ positions from $i+1$ to $i+p'$ is $l_i$, and the other windows see $p'+1$ positions. Equal weights $1/\delta_b$ give $\mu_b$.

Now vary the weights at these fixed positions with total derivative $-1$. Prescribe the derivatives of the low values of $d$ to be $\delta_b/2$ for $i=0,-1$ and zero elsewhere. This is possible by solving for the consecutive sums of $p'$ weight derivatives, with target the prescribed derivative minus $z$. This linear map is invertible by taking first differences and using $\gcd(b,p')=1$. Summing the targets gives $\delta_b-bz=-p'$, as required. Uniqueness and reflection give even weights. For a small positive time all weights stay positive and the low values stay at least $-1$. The other values have strict initial slack. Since $\int\dot d=0$ and the two initial levels differ by $1/\delta_b$, the derivative of $\mu$ is
$$
                          1-2\theta l_0>0.
$$
This contradicts $R(\mu_b+)<r_b$. Thus (5) requires $A=B=1$. Every possible interior positive drop is at the claimed level.

## 6. The gap at the remaining candidate

Suppose $\mu_h>0$ with $h=H_0+q$. The terminal line (3) has negative slope and passes through $(r_h,\mu_h)$. Thus $\mu_h<\mu_{\max}$ and $R(\mu_h)=r_h$. Write $p_h=p+c$ and $K=1/\delta_h$. If (2) failed, we could take admissible measures with $\mu>\mu_h$ and $r=r_h-\tau$ for $\tau\downarrow0$. Passing to a limit, write $V=1+d$ and $V_*$ for its limit. By (3),
$$
             0\le V\le K-L\tau,\qquad \int V=1,\qquad
             \theta\int V(K-V)<\tau .                            \tag{7}
$$
Thus $V_*$ takes just the values zero and $K$ almost everywhere.

The limiting measure consists of $h$ atoms of size $K$, initially counted with multiplicities. Indeed $V_*$ is of bounded variation with only two values, hence its derivative consists of finitely many atoms of weights $\pm K$. This derivative is the difference of the measure translated by $-z$ and the original measure. Its non-atomic part vanishes, so the non-atomic part of the original measure is uniform by irrationality. Each atom has mass an integer multiple of $K$, by invariance modulo $K$ along an infinite orbit and finiteness. Since each window mass is $p_h K$ or $(p_h+1)K$, any residual uniform mass, itself an integer multiple of $K$, vanishes by irrationality.

For the ordered lifted sites $X_i$ with $X_{i+h}=X_i+1$, write $s_i=z-(X_{i+p_h}-X_i)\ge0$. The sign follows from starts just to the right of $X_i$. Now $q p_h\equiv-1\bmod h$ and $1-q\delta_h=hL$. Adding $q$ of these steps backwards gives
$$
    X_{i+1}-X_i=L+\sum_{v=1}^q s_{i-vp_h},\qquad
    X_{i+p_h+1}-X_i-z=L+\sum_{v=1}^{q-1}s_{i-vp_h}.
$$
Thus the sites are distinct and every open interval $(X_i,X_i+L)$ consists of low starts with no cuts.

By (6) choose $1/(2\theta)<l<L$ and a small $\kappa>0$ with $\kappa+l<L$. Use the weight $w$ equal to $K/l$ on the union of the translated intervals $[X_i+\kappa,X_i+\kappa+l]$ and zero elsewhere. It has total $r_h$. Every length-$z$ window has $w$-integral at least $p_h K$ by averaging translates of the limiting measure. Therefore for the approaching measures,
$$
             \int w V\ge r_h(1-rz)+r p_h K=r_h-r=\tau .
$$
On the support of $w$ we have $V=o(1)$ uniformly by weak convergence away from cuts. Using (7) and then restricting the nonnegative second term gives
$$
 \int V(K-V)=L\tau+\int V(K-L\tau-V)
                    \ \ge\ (L+l-o(1))\tau .
$$
This contradicts (7) since $\theta(L+l)>1$. It proves (2).

## 7. What this says about finite packings

Take $M+s k=(x+s y)(2+s)^j$ and $n=(M+1)(k+1)/2$ along any fixed primitive seed. Use $\ell,N,B,X,t(m)=(1+mB/N)/\ell$ as in TwoPeaks, now with $3k^2-M^2=D$. Then
$$
 \frac{N(\ell T_n-1)}B\longrightarrow\mu_{\max} .
$$
At every continuity point $0<m<\mu_{\max}$ of $R$ one has
$$
         F_n(t(m))-S(X)\longrightarrow -\frac{D\sqrt3}{128}
                                            \min\Phi\, R(m) .     \tag{8}
$$

Here are details of the dependencies. For fixed $D$ the capacity difference is bounded, the nearest integers are $M,k$, and [SurfaceMatching](../square/SurfaceMatching.md) gives complete alignment with $X$. At least one of $M,k$ is odd, so a wall reflection can arrange the parity. The estimates in [ResidualModes §§3–5](../square/ResidualModes.md) give the displacement bound $O_D(k^{-2})$ before the final special arithmetic contradiction there. They require only coprimality, a fixed quadratic irrational phase step with their error (9), and bounded $D$. Thus the projection and slack proof in [TwoPeaks §2](../square/TwoPeaks.md) gives an even admissible phase limit and the actual separation limit $\theta H-r$. In its score formula (9) the constant $nB/4$ now tends to $D\sqrt3/128$. The Fourier argument uses $M/k=\sqrt3+O_D(k^{-2})$, coprimality and the same limiting reflected potential. This proves the upper bounds for all competitors.

For a lower bound at strict slack choose an even measure with $\mu>m$. Smooth, shrink and discretize as in §3, keeping evenness and a strict horizontal window margin. This is possible for all windows, since smoothing preserves $d\ge-1$ and shrinking creates a uniform margin. Take a symmetric finite approximation at sufficiently fine mesh. Its sites may be perturbed a little without losing the margin. Indeed the mass error is bounded by the original smooth mass in the two strips at the window endpoints whose widths are the mesh size plus the perturbation. Choose physical positions approaching minimizers of $\Phi$ by horizontal moves and mass reflection as in LowPeak §2, splitting fixed positions into symmetric pairs. Equation (5) of that note and the proof following it apply to any such fixed finite set of positive masses. This gives the separation and the desired score up to arbitrarily small errors in the limiting mass. For the maximum separation let $m$ increase to $\mu_{\max}$ if it is positive, and use $X$ itself otherwise. For (8) approach $m$ from above in $R$. At (2) this argument only sandwiches the two one-sided limiting scores. Finite jumps and continuous descent inside a transition require further estimates.

## 8. An unbounded number of atoms in the sole secondary level

Let $A+sB=(2+s)^u$ with $u$ a positive integer tending to infinity. In this section $B$ is an integer. Take the primitive seed
$$
           x=-1,\quad y=16B,\quad D=3y^2-1,\quad z=1/(y-1/s).
$$
Set
$$
          p=A,\quad H_0=Ay-B,\quad c=A+3B,\quad q=cy-(A+B).
$$
The determinant $H_0c-qp=1$. With $\epsilon=A-sB>0$,
$$
           \delta=\frac{\epsilon/s}{y-1/s},\qquad
           L=\frac{(1-1/s)\epsilon}{y-1/s},\qquad 0<L<\delta .
$$
We have $\theta L\to2(1-1/s)<1$ and $\theta(L+\delta)\to2>1$. The line (3) at $q$ passes through the equal-atom values at $H_0$ and $H_0+q$. The line at denominator $q-H_0$ with numerator $c-p$ passes through the value at $H_0$ with positive slope because its upper error is $L+\delta$. Hence the global maximum has mass $r_{H_0}$. The two lines are strict on the respective opposite sides. The fractions are reduced and $r_b$ determines $\lfloor bz\rfloor/b$ uniquely, so this $H_0$ agrees with the terminal lower denominator of (1). The terminal upper denominator is also the same, since it is uniquely specified by the determinant and $0<L<\delta$.

Finally $(H_0+q)/B^2\to16(2s+3)$ and $\theta/B^2\to192/s$, with the first limit strictly smaller. Since $\delta_{H_0+q}=\delta-L\to0$, the secondary parameter is positive for large $u$. Thus the atom count can grow without producing several macroscopic drops on any one of these primitive grids. All applications to the square in §7 take the Pell index to infinity at **fixed** seed. No matching estimate uniform in the growing $D$ is used.
