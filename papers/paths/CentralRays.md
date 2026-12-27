# Central forces at a possible jump of a complete grid

We examine the first growing-deficit scales beyond [TransverseWork](TransverseWork.md). Any obstruction to opening must put a definite fraction of its contact work at the center. The limiting forces there can be measured on six rays. We also keep track of the vertical force transmitted precisely at that point.

## 1. Statements

Use the conventions of TransverseWork. Write $s=\sqrt3$, $m=M/2$, $h_*=s k/2$, $n=\lceil(M+1)(k+1)/2\rceil$, and let $k|m-h_*|=O(1)$. Consider maximizers in a square of side $L$ at unit separation, with
$$
           a=(L-m)/2,\quad D=ka\to\infty,\quad
        D=o(k^{1/6}),\quad b=(L-h_*)/(2a),\quad B=s b.             \tag{1}
$$
In particular $b\to1$. Suppose they have nonnegative equilibria on contacts and active walls. This is required of **every** maximizer at a genuine jump. Normalize the contact weights $l$ by $\sum l=L$ and orient the unit contacts $d$ to the right. Take a subsequence with the total right and top reactions tending to $B_x,B_y$ respectively, with
$$
                     B_x\ge 1/4,\qquad B_x+B_y=1.
$$
Use the complete matching and bounded field $W=(U,V)$ of TransverseWork §1. In the actual square normalized to side one and centered at zero define
$$
 \begin{split}
    \omega_k &=\tfrac a2\sum l|\Delta W|^2\,\delta_{\text{midpoint}},\\
    \sigma_k &=\sum l\, d\otimes d\,\mathcal H^1
                       \mathbin{\restriction}\text{segment} .
 \end{split}                                                       \tag{2}
$$
Take weak limits $\omega,\sigma$ on the closed square. Their masses (trace for $\sigma$) are $2,1$ by (9) of TransverseWork.

**Theorem 1.** The work $\omega$ is supported on the central horizontal diameter. For every sequence $\eta\downarrow0$ such that
$$
             D^{3/2} k^{-1/4}+D^{-1}=o(\eta)
$$
one has
$$
           \liminf_k\omega_k(\{|z|<10\eta\})\ge 2B_x\ge1/2.       \tag{3}
$$
Every limit as $u\downarrow0$ of the dilates $u^{-1}\sigma(u\,\cdot)$ consists of six ray measures
$$
                 \sum_e m_e\, e\otimes e\,\mathcal H^1
                         \mathbin{\restriction}\mathbb R_+e ,
       \qquad e=(\pm1,0),\ (\pm1/2,\pm s/2),\quad
              m_e\ge0,\qquad \sum_e m_e e=0 .                    \tag{4}
$$
With $A=\tfrac12\sum_{\rm horiz}m_e$, $C=\tfrac14\sum_{\rm diag}m_e$,
$$
 \begin{gathered}
             A+C\le B_x,\qquad s C\le B_y,\\
          2 B_x+2s C\ \le\ \omega(\{0\})\ \le\ 2(1+s)(A+C).
                                                                    \tag{5}
 \end{gathered}
$$
In particular $(1+s)A+C\ge B_x$. The constants $A,C$ are independent of the choice of dilates. Individual ray weights need not be chosen uniquely in this argument.

On the parameter $2$ sequence of TransverseWork, every sequence of genuine jumps with $T_n-t=o(n^{-17/12})$ satisfies (1). Indeed $L-1/T_n=o(k^{-5/6})$ and $1/T_n-m=O(1/k)$, while TransverseWork excludes bounded $D$. The new conclusion is a necessary concentration. Continuity on that whole interval remains open.

## 2. Two different lateral margins

We give the quantitative argument because an estimate of the force only at fixed distance from the axis would not imply (3). All estimates numbered TW below refer to TransverseWork. Its estimates TW(2)–(4) apply under (1), before the choice of scales there. Its complete matching follows from [FullCount](FullCount.md) since the capacity deficit is $O(D)$.

Take $R$ with $R/D$ tending to infinity sufficiently slowly and then take $r$ so that
$$
 \begin{gathered}
        D=o(R),\quad R^6=o(k),\qquad R^{3/2}k^{-1/4}=o(\eta),\\
          \xi=1/R,\qquad v_0=R^{-3/2},\qquad
             R/\sqrt k=o(r),\quad r=o(\eta^2/R^2).
 \end{gathered}                                                     \tag{6}
$$
These requirements are compatible by the hypothesis on $\eta$. In particular $r=o(v_0)$, $v_0=o(\xi)$, $\xi=o(\eta)$ and $kr\gg R^4$ in the sense of a diverging ratio. As in TW we use the normalized mesh variables $(x,y)$, with error $O(1/k)$ or better in the locations.

First discard $|x|\le3\xi$ and $|x|\ge1/2-3\xi$ from all work, and $|y|\le2\xi$ and $|y|\ge1/2-2\xi$ on diagonals. This costs $O(D\xi)=o(1)$ by the cuts of TW §3. For the remaining diagonal contacts in the upper right quarter, TW(6) holds with lateral and vertical margins $\xi$ in place of its $\eta$, with the present $r$. The proof uses only horizontal buffers at scale $r$ and TW(4). Thus outside the $O(r)$ strip about $x=w(y)$, with $w$ as in TW §2, the work is $O(aD/r^2)=o(1)$. In the strip the $P$ diagonals on the straight part cost $O(Dr)$, while on the curved part **at heights at least $\eta$** they cost $O(Dr/\eta^2)$ by the fixed-vector test of TW §3. Here $a+1/k=o(\eta^2)$ and $Dr/\eta^2=o(1)$. The unestimated $P$ contacts in the curved strip are all within $2\eta$ of the origin since $\psi(y)\le .8y$.

Horizontal contacts and $Q$ diagonals can discard $|x+h_k-1/2|<3\xi$ by transversality at cost $O(D\xi)$. For the remaining ones use TW(7) with margin $\xi$ and the present $r$, at cost $O(aD/r^2)$ away from the central band and the top. Near the top use TW(8) with the present $v_0$ and $\xi$. Indeed the two propagated segments in TW §2 fit in the constant region at depths from $3v_0$ to $6v_0$, by $v_0=o(\xi)$. The work cost there is
$$
                 O\big(D^3(v_0^2+k^{-2}v_0^{-6})\big)=o(1)
$$
by (6). Reflect throughout. We have estimated all work except the small central disk and horizontal work at $|y|\le3r$. This proves the assertion on the support.

We need a bound on the total of row variations that does not lose the factor $\xi^{-2}$ at the walls. In the band $|y|\le6r$, on each of
$$
                     2\eta\le |x|\le 1/2-2\xi
$$
we claim
$$
 \sum_j\left(\sup|U-\operatorname{sgn}x|+\operatorname{var}_j U\right)
                       \le C_0 S,\qquad S=R/\eta^2 .              \tag{7}
$$
Here and below constants in bounds are distinct from the coefficient $C$ in (5). Work on the right. To control a shortage at the left end use a buffer of width comparable to $\eta$ on its left. Since $c-g\gtrsim\eta$ there in the upper half, and likewise by reflection in the lower half, TW(2) gives a bound $O(D/\eta^2)$ on the sum of its row mean errors. A row on the axis can be included by boundedness.

For the upper bound at the right end, on rows with a right wall label one already has $U\le 1+q_j$, where $q_j$ is the total negative horizontal variation on that row, $\sum q_j=O(D)$. On the intervening rows use the two zigzags of [SquareLift §2](SquareLift.md). More explicitly choose an index $i$ of the intervening parity with $1/2-3\xi/2<x_i<1/2-\xi$. Write $Z=sV$, and $U^\pm,Z^\pm$ at $(i+1,j\pm1)$ for a test at $(i,j)$. Then
$$
 Z^+-Z^-\ge \max(2U_{ij}-U^+-U^-,\, U^++U^--2U_{i+2,j})
                                     -\mathrm{err}.
$$
The nonnegative errors summed over all indices are $O(D)$. By averaging the two bounds, the negative part is at most the horizontal variation from $i$ to $i+2$ plus the error. Over the whole array the horizontal variation is $O(k+D)$ by row telescoping. Choose $i$ among $\gtrsim k\xi$ possibilities with sum of negative parts $O(1/\xi)$ on its column. The positive parts at that column have the same bound by telescoping vertically. The first bound alone now gives
$$
                   \sum_j(U_{ij}-1)_+=O(D+1/\xi)
$$
on the intervening rows, allowing missing end tests by boundedness. Transport left using $q_j$. The two ends and the total negative variations give (7).

## 3. Work away from the central disk

Let $x_c=1/2-1/(2s)$. The inner intervals are
$$
            4\eta\le |x|\le1/2-4\xi,\qquad
                     \big||x|-x_c\big|\ge4\xi .
$$
Use outer intervals with $2$ replacing $4$. Horizontal work outside the inner intervals in the band, except within $5\eta$ of the origin, costs $O(D\xi)$ by vertical cuts. Choose rows on either side of the axis at $3r\le |y|\le4r$ with $U=\operatorname{sgn}x+o(1)$ uniformly in the outer intervals. This follows from (7), since $S=o(kr)$. We have
$$
        V\le b+o(1)\quad\text{on the upper cut},\qquad
        V\ge-b-o(1)\quad\text{on the lower cut}                   \tag{8}
$$
on these intervals. For example on the right, at $0<y<\xi/10$ and with the outer margins reduced by half, the sum in TW(13) is bounded by $O(kD/\xi)$. Indeed $c-g\gtrsim\eta$, while a reflected trace argument stays at least a fixed multiple of $\xi$ away from $1/2$ by the margin at $x_c$. Propagate any positive excess of $P$ over $1+B$ on two segments of a small fixed multiple of $k\xi$ steps, first up-right and then horizontally right or up-left. They stay in the indicated region. Exactly as at TW(13), this gives
$$
                       (P-1-B)_+\lesssim D\xi+D/(k\xi^3)=o(1).
$$
This proves (8) with the selected row bound. The other signs follow by reflection.

Use the upward force paths of TW §5, with measure $\mathfrak p_k$ of mass tending to $B_y$. Let $N$ count their horizontal steps. Its integral is $O(D)$. For horizontal increases of $V$ counted in the inner intervals between the cuts, denote their total on the path by $H_{\rm in}$. As in TW(14) the work of these contacts is $\tfrac12\int H_{\rm in}\,d\mathfrak p_k+o(1)$.

On any path portion staying in an outer interval the sum of absolute diagonal changes of $V$ is $O(S)$ by (7) and the contact equality. This bounds the horizontal increases too by telescoping. At most $1+O(N/(k\xi))$ such portions visiting inner intervals are needed, by the buffers and $r=o(\xi)$. Paths with $N>R^4$ therefore contribute
$$
                        O\big(S(D/R^4+D/(k\xi))\big)=o(1)
$$
to the integral. Each remaining path visiting an inner interval stays within its outer interval throughout the band. Mark a counted step with abscissa $x_0$ on each contributing path. By (8), the comparison path of TW(15)–(16) gives
$$
         H_{\rm in}\le4b+o(1)+C_1 E(x_0),\quad
    E(x_0)=\sum_{j\ {\rm in\ band}}\operatorname{osc}_{|x-x_0|\le C_2r}
                                                U(\cdot,j).
$$
Indeed $R^4/k=o(r)$, so the actual diagonal steps and the steps choosing the favorable sign of every row change fit in the window of the comparison. The total $O(a)$ errors on its diagonal steps cost $O(Dr)$. The marked mass per $1/k$ bin is $O(a)$, so by charging the row variations in (7) as in TW §5 the integral of $E$ over marked paths is
$$
                              O(Dr S)=o(1).
$$
In particular the work here is at most $2B_y+o(1)$. Subtracting from the total proves (3).

## 4. The force crossing the central diameter

There is a finite measure $\nu$ of mass $B_y$ on $[-1/2,1/2]$ such that
$$
               \omega\mathbin{\restriction}\{x\ne0\}
                          \ \le\ 2(\nu\mathbin{\restriction}\{x\ne0\})
                                                    \otimes\delta_0 . \tag{9}
$$
For this claim pass to a subsequence of the vertical paths. Form a graph in the reference height $y$ with the path's starting abscissa, keeping on each successive row the horizontal increment of the upward diagonal and omitting all horizontal steps. Interpolate linearly. These functions have Lipschitz constants $k/M\to1/s$, and bounded initial coordinates. Their distance in abscissa from the actual path is $O((1+N)/k)$ at the corresponding height up to $O(1/k)$ in height. This error tends to zero in integral. The resulting measures have a weak limit $\pi$ on graphs, by compactness. It is supported on maps $f:[-1/2,1/2]\to[-1/2,1/2]$ of Lipschitz constant at most $1/s$. Take $\nu$ to be the distribution of $f(0)$ under $\pi$.

On each retained path of §3 with $N\le R^4$ all counted steps in the shrinking band converge uniformly in distance to the graph's position at zero. The bounds of §3 can be multiplied by any nonnegative continuous test of that position. This follows by the uniform bound on the integral error, and total boundedness of the work. For a test supported away from $x=0$, all omitted work is $o(1)$. This proves (9), including at the ends of the diameter. In particular
$$
                        \omega(\{0\})\ge2B_x+2\nu(\{0\}).          \tag{10}
$$

For any continuous test $G$ we also have
$$
                \int G\,d\sigma_{yy}
              =\int \int_{-1/2}^{1/2}G(f(y),y)\,dy\,d\pi(f).       \tag{11}
$$
Indeed on each oriented contact integrate $G$ in actual normalized height against the vertical flow $l|d_y|$. Its integral over all paths is exactly the finite-$k$ left side. The actual and reference locations can be compared along the graphs as above, using uniform continuity and discarding paths of vanishing mass. In particular $\sigma_{yy}$ has vertical projection $B_y\,dy$. Likewise $\sigma_{xx}$ has horizontal projection $B_x\,dx$ by the force cuts.

## 5. Tangents at the origin

For completeness we give the monotonicity argument for positive matrix measures. In the open square $\sigma$ is divergence free by equilibrium tested on compactly supported vector fields. It is a sum of the three nonnegative limiting direction measures times their respective rank-one orthogonal projectors, since the directions converge uniformly up to sign. Its trace has mass $O(u)$ in disks of radius $u$, by the cuts. The same is true locally for every limit of the dilates in (4).

Write $\tau=\operatorname{tr}\sigma$, $M(t)=\tau(\{|z|<t\})$. Testing by $z\phi(|z|)$ for smooth radial cutoffs gives, with $e_r=z/|z|$,
$$
      \int \phi\,d\tau+\int |z|\phi'(|z|)\, e_r^T\,d\sigma\, e_r=0 .
$$
Thus on $0<t<1/2$ the pushforward by radius of $e_r^T\,d\sigma\,e_r$ is $M(t)\,dt/t$. This follows directly by taking $\phi(t)=\int_t^\infty q(v)\,dv$ for tests supported in the interval and using Fubini. Consequently
$$
        d\left(\frac{M(t)}t\right)
              =\frac1t\left(dM(t)-\frac{M(t)}t\,dt\right)\ge0 .
$$
The ratio has a finite limit at zero. Every tangent in (4) therefore has trace mass a fixed constant times the radius on every disk centered at the origin, first at continuity radii and then at all radii. The same radial test on this tangent gives equality, so its trace is entirely radial. By the three projectors only the six rays remain. The mass on each is constant times length by zero divergence away from the origin, testing along that ray. At the origin zero divergence gives the stated balance. This proves (4) even if initially all masses might vanish.

On a compactly supported continuous test of the dilate of $\sigma_{yy}$, (11) becomes
$$
           \int\int G\big(f(uv)/u,v\big)\,dv\,d\pi(f).
$$
Only graphs through the origin can contribute in the limit, by the uniform Lipschitz bound and dominated convergence on the others. To measure the vertical projection over a compact range of $v$, take the horizontal cutoff one on $|x|\le 1+|v|/s$ over this range. This includes all graphs through zero and all diagonal rays of (4). Each diagonal ray contributes $s m_e/2$ per unit height on its half-line. By balance,
$$
                             \nu(\{0\})=s C.                       \tag{12}
$$
Thus $C$ is intrinsic, and so is $A$, since the trace ratio tends to $2A+4C$. The vertical projection is bounded by $B_y$ per unit height. Similarly the horizontal projection of the $xx$ component of (4) is $A+C$ per unit abscissa by balance and is bounded by $B_x$ by testing with compact cutoffs. This proves the first line of (5) and its lower bound on work.

## 6. The transmitted displacement

We finish by bounding the work at the center from above. Use the vector measures
$$
           j_k=\sum l\,d\,(d\cdot\overline W)\,\mathcal H^1
                         \mathbin{\restriction}\text{segment}
$$
where the bar is the arithmetic mean at the two ends. Pass to a limit $j$, also separately for each reference direction. Their norms are dominated by a fixed multiple of the corresponding trace measures. On the interior,
$$
                                \operatorname{div} j=\omega .      \tag{13}
$$
Indeed test equilibrium by the nodal values $W\chi$ for smooth compactly supported scalars $\chi$. The difference on the contact is $\overline W\Delta\chi+\overline\chi\Delta W$. The first term gives the integral against $\nabla\chi$, and in the second $d\cdot\Delta W=a|\Delta W|^2/2$. Replacing the mean test value by its midpoint value costs $o(1)$.

We give the local identifications needed for dilating (13). In a sufficiently small fixed open disk around zero the only dividing curves of the ideal field are the axes and the reflected curved wedge boundaries. Away from these curves $W-W_*$ tends locally uniformly to zero. To see this, at any fixed excess project onto one of the six directions with a positive excess. Use the two successive segments of TW §2, each of length comparable to $k\xi$, starting in a compact constant region. The loss $O(D\xi)$ vanishes. A common second direction works at a fixed fraction of the first sites. The resulting $\gtrsim(k\xi)^2$ different sites with error bounded below contradict TW(4), since $D/(k\xi^3)=o(1)$ and one can take its fixed $\gamma$ sufficiently small to keep a fixed fraction of the sites. For the latter assertion, all sites lie in a box of width and height $O(\xi)$, with only $O(\gamma k\xi+1)$ exclusions in each row from $|c-g|$ and the trace labels, and $O(\gamma k\xi+1)$ rows near a horizontal axis.

The only one of these curves that can carry trace mass off the origin is the horizontal axis, and it only carries horizontal force. Indeed the vertical axis is excluded by the horizontal cut projection and the nonzero horizontal components of the three projectors. On a smooth curve a divergence-free positive matrix measure has only tangential projectors on the curve. Test by a smooth vector field times $f\chi(f/\epsilon)$, where $f$ is a defining function and $\chi$ a compact cutoff equal to one near zero. The gradients are bounded and converge to just the normal test on the curve. Apply positivity to the normal quadratic form. The curved boundary has no tangency to a lattice direction in the punctured disk by [WideExclusion (8)](WideExclusion.md). There is no trace atom at the center.

For the undetermined horizontal projection on the axis we have, locally along its right open half near the origin,
$$
                         |U-1|\le B+o(1).                          \tag{14}
$$
This holds on approach to each fixed point there, with no restriction on the row. In a neighborhood of such a point the ideal displacements off the axis are $(1,\pm b)$. If the bound fails by a fixed amount, propagate the signed horizontal projection of $W-(1,0)$ along its direction for a small multiple of $k\xi$ steps. At each site one of the two neighboring unit projections exceeds $B/2$ by a fixed amount, as their sum is that horizontal projection. Propagate that projection as before. Each ideal value has these projections at most $B/2$ after subtraction of $(1,0)$. The same counting contradiction proves (14). Reflect on the left.

It follows that in this disk, for the limiting direction measure $\tau_e$ (one for each unoriented lattice line), the corresponding vector part $j_e$ is parallel to $e$ and satisfies
$$
                             |j_e|\le(1+s)|e_x|\tau_e .            \tag{15}
$$
For a diagonal the ideal projection has magnitude at most $(1+s)/2$ in both parts of the wedge diagram, including the field $(0,\pm(1+s)/s)$ in the limit. For a horizontal this follows from (14) and the ideal horizontal values.

Along any dilation giving (4), take also a limit $j^0$ of $u^{-1}j(u\,\cdot)$. The three projectors are linearly independent, so the individual directional traces converge too. Equation (13) gives $\operatorname{div}j^0=\omega(\{0\})\delta_0$. By (15) the limiting vector measure is axial on each of the six rays and its signed density there in the outward direction has absolute value at most $(1+s)|e_x|m_e$. Testing with a nonincreasing radial cutoff equal to one at zero and zero at large radius gives
$$
                   \omega(\{0\})\le (1+s)\sum_e |e_x|m_e
                                         =2(1+s)(A+C).
$$
This completes the proof. $\square$

The argument does not exclude the ray data by themselves. For example $B_x=1$, $B_y=C=0$, $A=1$ obey (5) with work $2$ at zero. Deciding whether such central work is compatible with finite contacts and global optimality requires more than the balance and projection tests above.
