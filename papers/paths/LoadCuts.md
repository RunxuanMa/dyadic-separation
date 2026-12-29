# Contact loads give a common cut for all first variations

We compare an actual optimizing configuration to the linearization of **every** row law at its centers. The result gives a single paired cut of [PairedCuts](PairedCuts.md) that is close to minimizing, prices all the marginal row changes and obeys an approximate normal inequality. In particular the excess tail of [StepRecovery](StepRecovery.md) is small at a genuine jump even without any information on the winning branch to its right. We also give a bound for almost all continuously attained losses in the short price window.

## 1. Result

Fix the seed and the interval of [StepRecovery (1)](StepRecovery.md), in particular $4\mid h$, $h>4$, $N=2Mk$, $W=\sqrt{k/\log k}$. Use $d=\Gamma(t)/(Ge)$ and write $L(d)$ for the closed optimal normalized loss. At a closed optimizer $Y$ under consideration suppose $\delta(Y)=t(d)$ and
$$
                    \eta/\log k\le L=L(d)\le c/\log k .
$$
We use one of these two assumptions.

* At a differentiability point with $0<L'(d)<\infty$ put $\mu=1/L'(d)$ and require $\mu\le1$.
* At a configuration admitting a nonzero nonnegative contact equilibrium, with no external load except the walls, put $\mu=0$. In particular one can do this at **every** optimizer at a true right drop in score.

Write $\epsilon=1/N+\mu/k$. Take the fixed radius, centers, chains and laws $u$ supplied by StepRecovery. Let $P$ be the polytope of all laws there at this tuple, including the reflections and the actual order comparisons using the binary conjugate labels. Use the notation
$$
     f_a(u)=\tfrac12\left(\sum_{i=0}^m (u_{i+1}-u_i)^2-1\right),
                 \qquad B(u)=B_k(C,u)
$$
of PairedProgram for a row $a$ of an $m$-column chain (endpoints $0,1$ in this formula only) and for the affine price of the entire tuple. Include both halves in $f$. The symbol $B$ with no law argument is the small grid parameter. Let $\mathcal D$ be the polytope of coefficients $\gamma_a$ from [PairedCuts (4)–(6)](PairedCuts.md) at height $J_k$, so that
$$
   \gamma_a=\frac{\mathcal Q'_k}{\mathcal Q Ge}
                 \frac1{|G_a|}\sum_{I\in G_a}\alpha_I\ge0,\qquad
   \mathscr P_\infty(C,u)=\min_{\gamma\in\mathcal D}\gamma\cdot f(u).
$$
This definition includes all the physical pair restrictions.

**Theorem 1.** Uniformly at the indicated optimizers,
$$
 \begin{split}
       |\mathscr P_\infty(C,u)-d|&\le C_1\epsilon,\\
       \sum_I |x_I-x_I^u|&\le C_1\epsilon,                       \tag{1}
 \end{split}
$$
where $x_I$ is the original signed mass after wall restoration and $x^u$ is the mass of the uncorrected finite core. Also $L=B(u)+O(1/k)$. There is **one** $\gamma\in\mathcal D$ such that
$$
 \begin{split}
       |\gamma\cdot f(u)-d|&\le C_2\epsilon,\\
       \sum_a\gamma_a\, D f_a(u)[w-u]
                   &\le \mu (B(w)-B(u))+C_2\epsilon
                                     \qquad(w\in P).             \tag{2}
 \end{split}
$$
No bound on the number of grid-dependent cuts in the minimizing problem is used. The estimates hold at fixed seed with the uniform finite extractions of [FaceRounding §1](FaceRounding.md).

## 2. Equilibrium and scale

Use positions in the square of side $\ell$. Write
$$
    \sigma^2=(\ell t(d))^2=u_0^2+2B\mathcal Q Ge\,d/N^2 ,
                 \qquad \Lambda=B\mathcal Q Ge/N ,
$$
using $u_0$ here for the reference length of CornerScale (6). At an edge $E$ write the oriented vector as $E$ as well. There exist nonnegative contact loads $\lambda_E$ of sum $N$ such that, for every displacement $V$ from $Y$ to positions inside the square,
$$
   \sum_E\lambda_E E\cdot V_E
                   \le \Lambda\mu\,D\mathcal L_k(Y)[V].           \tag{3}
$$
The underlying balance is an equality with outward reactions on the active walls.

In the first case of §1 any wall-admissible velocity has minimum pressure derivative on the active edges at most $\mu D\mathcal L_k(Y)[V]$. Indeed a short straight motion is inside the square, its separation gives this minimum derivative by the finite squared-distance formula, and its loss is bounded below by the optimal loss at its own separation. Differentiate the latter inequality at the equality point. Separation of the convex hull of the contact gradients minus $\mu\nabla\mathcal L_k$ from the cone of active outward normals would contradict this velocity test. Multiplication by $\Lambda$ gives (3). At a true jump the separation equals $t(d)$ by optimality. A wall-admissible velocity strictly opening all contacts gives a sequence with strictly larger separation and scores tending to the closed optimum, impossible. The same separation argument gives the second case. At a smooth point of strictly positive derivative, separation equality also follows by monotonicity.

The applied force per vertex in (3) is $O(\mu/N)$, using $\|\nabla_i\mathcal L_k\|\le C k n/\ell=O(N)$. We have
$$
      \sum_{\rm horizontal}\lambda_E\le C,\qquad
                  \max_E\lambda_E\le C .                         \tag{4}
$$
The proof of [OneCorner (9)](OneCorner.md) applies with these bounds on the force. To recall it, the velocity back to the grid has size $O(B)$ and zero active wall work. Its scalar products with active horizontals are at least $c' B$, since their grid length is $2v=1+B/v$ and $\sigma=1+O(B/N)$. Those on diagonals are at least $-C B/N$ by the squared-length identity. This gives the first bound. For the second, use the wall-tangent velocities $Jp_I+\bar J p_{TI}$ of CornerScale (6)–(7) for odd arrays $p$. Distribute each diagonal load among the positive reflected copies. The products on these copies are
$$
            (1+O(1/N))\nabla p_I+O(1/N)\nabla_T p_{TI}.
$$
Choose $\nabla p$ equal to the uniform mass on any one reflected step pair minus the uniform mass on the whole circle. Then $p$ is bounded. The second term, the applied forces and all horizontal products together have bounded total work. The two signs are available, so the load of the pair is bounded. Reflected multiplicity is bounded. This proves (4).

For all the comparison configurations $Y'$ below, vertex changes are $O(B)$ and
$$
          D\mathcal L_k(Y)[Y'-Y]\le
                    \mathcal L_k(Y')-L+C/k.                      \tag{5}
$$
Indeed the change is $O(B/\ell)$ in unit coordinates, and the sum of reciprocal pair distances along the segment is $O(n^2)$ by grid annuli. Taylor's error in the loss is $O(k n^2 B^2/\ell^2)=O(1/k)$.

## 3. Comparing to the same law

Use the proof of [StepRecovery (7)–(16)](StepRecovery.md). In its notation let $D_r$ count the clipped excess before discarding any indices, and $f^u$ denote the primitive of the finite core. We have
$$
 \begin{gathered}
      d\le\mathscr P_\infty(C,u)+C/N-c' D_r,\qquad
       D_r=o(1),\qquad L=B(u)+O(1/k),\\
    \|f-f^u\|_\infty+\operatorname{Var}(f-f^u)
                             \le C(1/N+D_r),\\
          \sum_I|f_I-f_I^u|^2\le C(1/N+D_r^2).                  \tag{6}
 \end{gathered}
$$
Here $f$ without a row subscript or law argument denotes the restored primitive. To check the last two bounds, the threshold has $\tau\le C(1/N+D_r)$, the clipped array $v$ has variation $O(\tau)$ and $\sum|f-f^u-v|\le C(\tau+1/N+D_r/k)$. Write $v=t+r$ as in that proof. Then $\|t\|_\infty=O(1/N)$, $\sum|t|=O(1)$ and $\sum |r|=D_r$. This is why the square sum can be used with a quadratic error in the excess, even though the absolute sum of $v$ need not tend to zero.

Use the strict competitor of [PairedCuts (3)](PairedCuts.md), at this same law. Its primitive differs from $f^u$ in supremum by $O(1/N)$ by the absolute mass error and oddness. Its normal retreats vanish. Those of $Y$ in enlarged units sum to $O(B/k)$ by [PressureRecovery §2](PressureRecovery.md). Consequently
$$
                \sum_E\lambda_E|E'-E|^2
                           \le C B^2(1/N+D_r^2).
$$
Indeed there are boundedly many incident contacts at each vertex, (4) applies, and the conjugation in the displacement permutes the reflected grid. Its prescribed pressure $d'=\mathscr P_\infty(C,u)-C_3/N$ is eventually positive, since $d$ tends to $D_*>0$. Thus (3), (5), the price error $O(1/k)$ of the comparison and
$$
             2E\cdot(E'-E)=|E'|^2-\sigma^2-|E'-E|^2
$$
give
$$
              d'-d\le C(\mu/k+1/N+D_r^2)
$$
since $B^2/\Lambda=O(1)$. The first inequality of (6) absorbs the last term, giving $D_r=O(\epsilon)$, then (1) by (6). This use of equilibrium yields the conclusion even if the same-law strict comparison would have slightly lower score.

## 4. Linearized row requirements

Fix **any** $w\in P$. Set
$$
    l_a=f_a(u)+D f_a(u)[w-u],\qquad
                    p=\min_{\gamma\in\mathcal D}\gamma\cdot l .
$$
These numbers are bounded absolutely, since the law radius is fixed and the cut coefficients are bounded by PairedCuts (4)–(5). We prove
$$
                p-d\le\mu(B(w)-B(u))+C\epsilon.                  \tag{7}
$$
The comparison used here supplies a displacement for (3). It need not be a packing at the pressure $p$.

For $H^w,H^u$ use the short labels of the corresponding uncorrected laws. With $\mathcal G(H)=H(A-H)$ define diagonal requirements
$$
  D_I^{\mathrm{lin}}=\theta'_k\left(\mathcal G(H^w_{TI})
                                  +(H^w_{TI}-H^u_{TI})^2\right).
$$
These are zero off the groups $G_a$ and sum to $-\mathcal Q'_k l_a$ in each group. This follows by linearizing [PairedProgram (4)](PairedProgram.md), since the short labels are affine. Use the primal solution in PairedCuts with fees $l$ and the fixed cap, then pass from averaged requirements to these individual requirements. The cap comparison and the change each cost $O(1/N)$ in the objective. Indeed the proof of PairedCuts §§2–5 uses only symmetry, fixed support and an absolute bound on the fees, and the within-group changes from PairedProgram §2 have zero total and do not affect a retained pair. We obtain odd $\chi$ and a number $\beta$ with
$$
 \begin{gathered}
          |\beta|+\|\chi\|_\infty+\operatorname{Var}\chi=O(1),\qquad
    \beta-\frac GN\sum_{I\in\mathcal B}\nabla_Z\chi_I
                                      =\mathcal Q Ge\,p+O(1/N),\\
    \nabla\chi_I\ge\beta/N+D_I^{\mathrm{lin}}\quad(I\ne C_i),
         \qquad \nabla_Z\chi_I+\nabla_Z\chi_{TI}\ge0
                                           \quad(I\in\mathcal E).
 \end{gathered}                                                    \tag{8}
$$
Use the trial law $\widetilde w$ mixing $w$ with a fraction $M_0/N$ of the uniform law on the same radius, for a sufficiently large fixed $M_0$. Its core masses on **all** offsets $[-R,R]$ are at least $A M_0/((2R+1)N)$, and so are its core long sums on pairs meeting the exempt set $\mathcal A$, as in PairedProgram (6). Write $H^b$ for its core short label. Define
$$
  R_I=\theta'_k(A-2H^b_I)\nabla_T\chi_I,\quad
      \bar R=N^{-1}\sum_I R_I,\quad
       \nabla p'_I=(R_{TI}-\bar R)/N^2,\qquad
         f'=f^{\widetilde w}+\chi/N+p' .
$$
Take $p'$ of mean zero and use zero normal retreats. The resulting array gives actual points $Y'$ in the square. As in PairedProgram §4, $p'$ is odd, has supremum and variation $O(1/N)$ and $T,Z$ increments $O(1/N^2)$. Also
$$
                     \beta-\bar R=\mathcal Q Ge\,p+O(1/N).
$$
For the last assertion $H^b$ differs from the binary long label at boundedly many steps, the sum of absolute differences of $\nabla_T\chi$ from $\nabla_Z\chi$ is bounded, and $\sum\nabla_Z\chi=0$. All the bounds on $R_I$ and its variation used here hold independently of $M_0$ for large grids because the mixed law is still in $P$. The mass error relative to $w$ is $O(1/N)$ in absolute sum. Thus $\mathcal L_k(Y')=B(w)+O(1/k)$ by the construction price calculation of PairedProgram, which only uses this error, the vertex bounds and the fixed support.

### Work of the displacement

For each active edge set
$$
        H_E'=\frac NB E\cdot(E'-E)
             =\frac{N}{2B}(|E'|^2-\sigma^2-|E'-E|^2).
$$
We show that
$$
         \sum_E\lambda_E H_E'
                       \ge \mathcal Q Ge(p-d)-C\epsilon .         \tag{9}
$$
Keep the orientation from the reflected grid when evaluating each edge, using one copy per edge or splitting loads as in (4).

On a horizontal edge meeting the exempt set in either orientation, the term $N(|E'|^2-u_0^2)/(2B)$ is at least $c' M_0-C$ from the core long sum and the correction size. The subtracted term $N|E'-E|^2/(2B)$ is bounded by a fixed constant since displacements are $O(B)$, uniformly as $M_0$ is chosen. The same conclusion holds off that set for a positive binary long sum, with a lower bound growing like $N$. Otherwise the pair is in $\mathcal E$ and the long sum at $Y'$ is at least $-C/N^2$ by (8) and the $Z$ difference of $p'$. On this pair the change of edge vector is $O(B(\epsilon+1/k))$. Indeed its two core long labels do not change between $u$ and $w$, (6) now has $D_r=O(\epsilon)$, and normal retreats cost $O(B/k)$. Consequently $H_E'\ge -C/N$ on these remaining horizontals. By (4) all the horizontals together satisfy the bound in (9) with their share of the main term $\mathcal Q Ge(p-d)\sum_{\rm horizontal}\lambda_E/N$, at error $O(1/N)$.

On a diagonal starting at $I$, write $x',H'$ for the labels at $Y'$. The expression **before** subtracting the change of vector is exactly
$$
      \frac N{2B}(|E'|^2-\sigma^2)
          =N d'_I x'_I-\theta'_k\mathcal G(H'_{TI})
                                  -\mathcal Q Ge\,d/N ,          \tag{10}
$$
where $d'_I=1+O(1/N)$ is the diagonal factor of CornerScale (7). At a core mass offset in $[-R,R]$ this is at least $c' M_0-C$, sufficient even after the subtraction. This is the last choice needed of $M_0$.

At every other step the core contributes zero to $x'$, and the right side of (10) is at least
$$
    \frac{\mathcal Q Ge}N(p-d)
            +\theta'_k(H^w_{TI}-H^u_{TI})^2
                      -O(1/N^2)-O(1/N)\mathbf1_{\cup G_a}(I).     \tag{11}
$$
Indeed $N x'_I\ge D_I^{\mathrm{lin}}+(\beta+R_{TI}-\bar R)/N$ by (8). After multiplication of this lower bound by $d'_I>0$, only the groups can cost $O(1/N)$ here. The penalty at $Y'$ is $\theta'_k\mathcal G(H^b_{TI})+R_{TI}/N+O(1/N^2)$. The difference between $\mathcal G(H^b_{TI})$ and $\mathcal G(H^w_{TI})$ is $O(1/N)$ on groups and vanishes elsewhere.

On a group the vector change equals
$$
                 B\bar J (H^w_{TI}-H^u_{TI})+O(B\epsilon),
$$
since these steps are interior by the physical center limits and conjugation, and the groups miss the core mass offsets. Here we use (6), $D_r=O(\epsilon)$ and the correction size. Thus the positive square in (11) covers the subtraction to $O(\epsilon)$ by $NB|\bar J|^2/2=\theta'_k$. There are boundedly many group steps. On the other steps in (11) the two core edge vectors agree. The **sum** of the subtractions there is $O(1/N)$ by the square sum in (6), $D_r^2=O(1/N)$, the correction bounds on $Y'$ and the summed retreat estimate for $Y$. This includes all wall diagonals. Use (4) once more to obtain (9).

Multiplying (3) by $N/B$ and applying (5) now proves (7), since $\mu/k\le\epsilon$. This calculation retains the squared change even on a row on which the sign of the fee changes.

## 5. One test and its implications

The left side of (7) minus its price term is the minimum of an expression affine separately in $w\in P$ and $\gamma\in\mathcal D$. Both polytopes are compact and convex. Maximize in $w$, interchange maximum and minimum by finite minimax and take a minimizing $\gamma$. Thus for every $w\in P$,
$$
       \gamma\cdot f(u)+\gamma\cdot D f(u)[w-u]
                       \le d+\mu(B(w)-B(u))+C\epsilon.
$$
At $w=u$ use $\gamma\cdot f(u)\ge\mathscr P_\infty(C,u)\ge d-C\epsilon$ by (1). This proves (2). $\square$

For example in (2) suppose all the cuts of cost at most $d+C_2\epsilon$ have a given collection of rows charged by at least $b>0$. On each of those rows the quadratic part of the common weighted sum dominates $c' b$ times the squared norm of the row variation. In fact the difference map with the two fixed endpoints has trivial kernel. Therefore if $w\in P$ is on a two-sided feasible segment with $2u-w\in P$, the common cut at $w$ costs at least
$$
           d+\mu(B(w)-B(u))+c' b\sum_{\rm indicated\ rows}
                            \|w_a-u_a\|^2-C_3\epsilon .
$$
Here $w_a,u_a$ denote the whole row vectors. Use the normal inequality also on the opposite displacement and expand the squares. This is a bound on the **same cut**. A different cut can become cheaper at $w$.

### How much of the range is subject to (1)–(2)?

There is a fixed $C_4$ such that, apart from a set of losses of measure $o(1/\log k)$, at every continuously attained loss of §1 the theorem applies with
$$
            \mu\le \exp(C_4\sqrt{\log k})/k,\qquad
                          \epsilon=k^{-2+o(1)} .                 \tag{12}
$$
Indeed omit the finitely many exceptional values of the monotone semialgebraic graph on each grid, including all constant pieces. Between them use the ordinary inverse with positive derivative. Delete the first family of loss strips of [PellComparison Theorem 1](PellComparison.md), of total length $k^{-1/2+o(1)}$. The pressure image of what remains lies in the other strips there and so has length at most $k^{-1}\exp(C_5\sqrt{\log k})$. The integral of the inverse derivative on the retained losses is at most this length, using the disjoint pressure interiors. Markov's inequality proves (12) with $C_4>C_5$. The statement also applies to continuously attained strict traces since these coincide with the closed values. The equilibrium assertion at a jump concerns its closed optimizers. At those one can use the sharper $\epsilon=1/N$.

The comparison is with all laws at the given centers, including changes of which rows are active. It still permits changes of centers and of the minimizing test as the requested separation varies. It does not prove a jump.

### Exact checks

Run
~~~sh
python3 -B scripts/peak_paths/load_cuts.py
~~~
The finite regression checks 1,680 signed row linearizations, 2,500 diagonal work identities and 20,790 comparisons in 990 two-cut minimax games. The synthetic games concern the minimax step alone. The geometric estimates for all actual optimizers are analytic.
