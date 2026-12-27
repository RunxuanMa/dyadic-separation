# The sharp additive constant above the square packing polynomial

Use the center square convention of Paper IV, with unit minimum separation,
$$
       \mathcal P(L)=2L^2/s+(1+1/s)L,\quad s=\sqrt3,\quad
                      C_*=1-1/s .
$$
For $N(L)$ the maximum population the following gives the sharp additive constant and restricts the next term. It uses the bounded part of [CapacityLaw](CapacityLaw.md), and the complete-grid construction and obstruction of [RowClocks](RowClocks.md).

**Theorem 1.**
$$
 \boxed{\displaystyle
         \limsup_{L\to\infty}\big(N(L)-\mathcal P(L)\big)
         =C_*=.42264973\ldots .}                                   \tag{1}
$$
Only the signed norms $3k^2-M^2=8,-4$ with both dimensions even can approach this upper limit. For such an approach the integer count must be the full population $n_0=\lceil(M+1)(k+1)/2\rceil$ eventually. Further,
$$
 \frac{E_--1}{2s}\ \le\
     \limsup_{L\to\infty} L\,[N(L)-\mathcal P(L)-C_*]
                 \ \le\ \frac{E_+-1}{2s},                         \tag{2}
$$
where $E_-=1+((6-\sqrt{11})/5)^2$ and $E_+=2077/1600$. In particular the constant in (1) is exceeded infinitely often, and the excess is at most $O(1/L)$. All positive excesses for sufficiently large $L$ are on the signed norm $-4$ family.

### The leading term

Write $L_n=1/T_n$. At a side $L$ with $N(L)=n$ we have $L\ge L_n$, so $N(L)-\mathcal P(L)\le-d_n$ with $d_n=\mathcal P(L_n)-n$. For bounded $d_n$ above, [CapacityLaw Theorem 2](CapacityLaw.md) applies. Its smallest spectral value occurs at $p=0$ with $\beta=1$ and either $D=8$ or $D=-4$. Indeed positive norm parameters are at least two and negative ones have absolute value at least one. When both labels are even divide by two. With $\beta=1/2$ the smallest possible value is $1/(4s)-1/2>1/s-1$. The gap to the other values is positive by local finiteness. This proves the upper estimate and the necessity. Both extremal families exist by multiplying by $\lambda=2+s$ repeatedly, starting with $(2,2)$ and $(2,0)$ respectively. The full grids at $L_0$ from DefectCircles give the lower estimate.

### Transferring the row bound to packing maxima

We record a more general statement used in the proof of (2). Suppose $D=3k^2-M^2<0$ is fixed, $M=2m$ is even, $a=\alpha k$, $\alpha=s/2$, and $p\ge0$ is a fixed integer. Put $n=n_0-p$, $g=m-a$. Along any such sequence with $m\to\infty$,
$$
       E_-\le\liminf\frac{2(m-L_n)}{g^2}
          \le\limsup\frac{2(m-L_n)}{g^2}\le E_+ .                 \tag{3}
$$
Here $g\asymp1/m$ and $L_0=m$. The construction of RowClocks §5 places the **whole** grid of either parity, in particular the even one of size $n_0$, at side $m-\sigma$ with $2\sigma/g^2\to E_-$. Delete $p$ labels to get the lower bound.

For the other direction we justify use of the weighted row theorem, whose stated hypotheses concern a score and a density parameter at most one. Let $L=L_n\le m$. By CapacityLaw we have $m-L=o(1/m)$. Take a packing of $n$ sites at side $L$. By [SurfaceMatching](../square/SurfaceMatching.md), after interchanging axes if necessary it admits a matching to the $M,k$ grid of some parity, with $O(1)$ labels omitted on either side and sum of squared errors $O(1)$. Here the reference labels have coordinates $(Li/M,Lj/k)$. Replacing these by $(i/2,\alpha j)$ preserves the estimates since the maximal coordinate change is $O(1/m)$.

Select a fixed $a_0<1$ sufficiently close to one that the row theorem applies with exponent $1/2$ in its (1). Use
$$
             n'=\lfloor a_0 L^2/\alpha\rfloor,\qquad
                       a'=\alpha n'/L^2 .
$$
This smaller population is used solely for an obstruction on the side. We show that a subset of $n'$ actual sites has distance sum in the unit square at least $\mathcal B_{n'}(L)-O(n')$ in the notation of [OuterResonance](OuterResonance.md).

On the reference grid scaled to the unit square, retain first the $n'$ labels with largest $V_{a'}$. Use the grid $(Li/M,Lj/k)$ before division by $L$. The calculation of OuterResonance §4 gives
$$
         \sum_{\rm grid} f_{a'}
           =\frac{L^2}{\alpha}\int f_{a'}+(1+1/s)L B_{a'}+O(1).
$$
Indeed the row mesh in the unit square is $1/m$, the height mesh $1/k$, and $mk-L^2/\alpha=O(1)$. The endpoint correction on vertical sides still uses every other row, whichever parity is chosen. The uniform convex sublevel discrepancy is $O(m)$ as there. Only $O(m)$ sites within $O(1/m)$ in potential of the threshold must be adjusted to get $n'$ sites. The potential loss and the energy remainder relative to the continuous capped optimizer are therefore $O(n')$ by the centered-cell argument in that section. In that argument the spread density is now $mk/n'=1/a'+O(m^{-2})$, with the same $L^1$ estimate. This proves the required lower bound for the selected labels.

Replace any of the $O(1)$ missing selected sites by other matched sites, available since $1-a_0$ is fixed and positive. This costs $O(n')$. Finally the sum of the movement lengths under the matching in the unit square is $O(\sqrt{n'}/L)=O(1)$ by Cauchy–Schwarz. The triangle inequality gives total score change $O(n')$. Thus the new population has bounded score deficit $1+((\mathcal B_{n'}(L)-S)/n')_+$, as required. Apply RowClocks Theorem 1 to this subset at the **same** side $L$, with the prescribed $m,k$. Its conclusion is $2(m-L)/g^2<E_+$ for all large $m$. This proves (3), without assuming a score bound or a contact pattern for the packing maximizer.

### The term on scale $1/L$

By (1) and the discrete spectral gap, any sequence with $N(L)-\mathcal P(L)\ge C_*-o(1)$ reduces to the two indicated full families. At $D=8$, [SurfaceMatching §5](../square/SurfaceMatching.md) gives $L_n=Mk/\sqrt{M^2+k^2}$ exactly. Expansion using $M=sk-D/(2sk)+O(k^{-3})$ gives
$$
 \mathcal P(L_n)-n
     =D/(8s)-1+\frac{(3-1/s)D}{16sk}+O(k^{-2}) .
$$
This is strictly above $-C_*$, excluding any positive excess.

At $D=-4$ we have $k=2q$, $m^2-3q^2=1$, $g=m-sq>0$, $2mg=1+g^2$. For $n=n_0$,
$$
     \mathcal P(m)-n=-C_*+(g+g^2)/s.
$$
Write $E_m=2(m-L_n)/g^2$. From (3) this is bounded. Expanding the quadratic gives
$$
      L_n[n-\mathcal P(L_n)-C_*]=(E_m-1)/(2s)+o(1).
$$
For larger $L$ with the same population the unscaled excess only decreases and, on sequences approaching (1), $L/L_n\to1$. Conversely at $L_n$ there are at least $n$ sites. Equation (3) proves both directions of (2). $\square$

This sharpens the bounded error of Paper IV on the upper side. It distinguishes the packing endpoints where there can be a small excess above the limiting constant. The endpoints $T_n$ themselves do not count in $J(n)$.
