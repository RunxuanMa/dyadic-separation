# Exact paired cuts and removal of the box

The box in [PairedProgram (1)](PairedProgram.md) can be deleted. This gives an exact cut dual in which two cuts pay together for a physical comparison. Moreover one can recover strict packing comparisons from this unbounded-variable program with pressure cost $O(1/N)$ and price error $O(1/k)$. The bound on the opposite side still comes from PairedProgram (2).

## 1. Notation and results

Keep the seed and extractions of PairedProgram. Thus $C_i$ are the unsplit centers in successor order with $C_{-1-i}=-1-C_i$ modulo $N=2Mk$. Take $Z=T+1$, $\mathcal B$ the low long starts, $\mathcal E$ the physical pairs with both long starts low and both outside the modified set $\mathcal A$ there. Use both halves. The law $u$ has fixed radius $R$ and enters the program as the array $r_I$ supported on the diagonal groups $G_b$, using row label $b$ here. Recall
$$
       r_I=-\mathcal Q'_k f_b/|G_b|\quad(I\in G_b),\qquad
       \mathcal Q'_k=2\theta'_k A^2 .
$$
In particular $\sum |r_I|\le C$. The results hold uniformly with the fixed bounds and geometric margins of PairedProgram.

Define $\mathscr P_\infty(C,u)$ to be the supremum in (1) there with the bounds on $|\beta|,\|\chi\|_\infty$ removed. In other words maximize
$$
      \frac{1}{\mathcal Q Ge}
            \left(\beta-\frac GN\sum_{I\in\mathcal B}V_I\right),
      \qquad V_I=\nabla_Z\chi_I,
$$
requiring
$$
      \nabla\chi_I\ge \beta/N+r_I\quad(I\ne C_i),
             \qquad V_I+V_{TI}\ge0\quad(I\in\mathcal E).          \tag{1}
$$
Write $\mathscr P_{[K]}$ for the same maximum with both bounds $K$ imposed. The unscaled objective is the expression in parentheses.

**Theorem 1.** The unboxed optimum is attained and bounded absolutely. For some **fixed** $K_*>0$ and all sufficiently large grids,
$$
               0\le\mathscr P_\infty-\mathscr P_{[K_*]}
                                                        \le C/N . \tag{2}
$$
At every law with $\mathscr P_\infty$ bounded below by a positive constant, there is a packing $Y'$ with
$$
          \delta(Y')>t(\mathscr P_\infty-C/N),\qquad
             \mathcal L_k(Y')=B_k(C,u)+O(1/k).                    \tag{3}
$$
For the near optimizers $Y$ of PairedProgram (2), some laws still give
$$
          \Gamma(\delta(Y))/(Ge)\le\mathscr P_\infty
                                  +O((\log k)^2/N),\qquad
              \mathcal L_k(Y)=B_k(C,u)+O((\log k)/k).
$$
This last comparison follows from box inclusion alone.

### Exact coordinates

Use the integer long step for the angular coordinates. With the half period taken out as in [GridPressure §1](GridPressure.md), put
$$
 \begin{gathered}
 z'=Z/N,\quad e'=hz'-p_0,\qquad E'=Ne',\qquad O_i=(i+1/2)Z,\\
      (C_i+1/2)/N=(i+1/2)z'-e'S'_i\bmod 1,\qquad
         A_i=-S'_i,\qquad B_i=l'-S'_{i-q},\\
 l'=(c'-qz')/e',\quad hc'-qp_0=1,\qquad
      J_k=1/(G(e')^2),\quad a_k=l'-J_k .
 \end{gathered}
$$
Here $p_0=hz-e$, $S'_{i+h}=S'_i+1$ and $S'_i$ is nondecreasing. Both $E'A_i$ and $E'B_i$ are half integers. We have $J_k\to J$, $1<J<l$, $a_k\to a>0$. We also use fixed heights $0<w<l$ in place of $J_k$. We require $w<l'$ on the grids involved.

An integer time $n$ in slot $i$ means the vertex sample $I=O_i+n\bmod N$ with $A_i<n/E'<B_i$. Such pairs represent all samples once modulo
$$
                       (i,n)\sim(i+h,n-E').
$$
Use [PressureRecovery §6.1](PressureRecovery.md). A low start has $A_i<n/E'<B_{i+1}$ and moves to the next slot at the same time. For its conjugate use $TI$ in that sample's own slot. A diagonal step has midpoint time $t_n=(n+1/2)/E'$. A step at a site is the last step out of the preceding gap, with midpoint on its right boundary.

## 2. The dual arrays

Use numbers $U_i(t_n)$ with the common lift, meaning $U_{i+h}(t_n-1)=U_i(t_n)$. Require
$$
 \begin{split}
 U_i(t)&=0\quad(t\le A_i),\qquad U_i(t)=w\quad(t\ge B_{i+1}),\\
 U_i(t)&\ge U_{i-1}(t),\\
 \nu_{i,n}&=\mathbf1_{A_i<n/E'<B_{i+1}}/E'
                           -U_i(t_n)+U_i(t_{n-1})\ge0 .
 \end{split}                                                       \tag{4}
$$
In the last line $\nu$ is automatically zero off low. Require $\nu_{i,n}=0$ on low outside $\mathcal E$, and **equal** amounts at $I,TI$ on $\mathcal E$. Put
$$
               \alpha_I=G e'(U_i(t_n)-U_{i-1}(t_n)).
                                                                    \tag{5}
$$
The difference at $t_n$ vanishes outside the open gap $(A_i,B_i)$, so that $\alpha_{C_i}=0$ at every site.

**Theorem 2.** At $w=J_k$ the exact formula is
$$
     \boxed{\displaystyle
              \mathscr P_\infty=
            \min_{(4)}\frac{-\sum_I\alpha_I r_I}{\mathcal Q Ge}
           =\frac{\mathcal Q'_k}{\mathcal Q Ge}
                 \min_{(4)}\sum_b f_b\,\frac1{|G_b|}
                                      \sum_{I\in G_b}\alpha_I .}    \tag{6}
$$
All minima use the pair conditions following (4).

**Proof.** At each $t_n$ sum the differences in (5) over the full line of indices $i$. Only finitely many are nonzero. The sum is $G e'w$ since $A_i,B_i$ decrease by one each period. Sum over $E'$ consecutive integers $n$. Equivalently sum $\alpha$ once on the sample circle, with zero at site steps. Thus $\sum\alpha/N=G(e')^2w$. Put
$$
    \lambda_I=G e'\nu_{i,n},\qquad
             v_I=(G/N)\mathbf1_{I\in\mathcal B}-\lambda_I .
$$
Taking consecutive differences gives
$$
       \alpha_I-\alpha_{I-1}=v_I-v_{I-Z},\qquad
               \sum_I\alpha_I\nabla\chi_I=\sum_I v_I V_I.         \tag{7}
$$
At a vertex $I$ the two adjacent midpoint times use slot $i$, allowing zero at either site boundary. An incoming low step if present is from slot $i-1$ at the same time. If absent the corresponding $U_{i-1}$ has zero increment. These observations give the first equality, and summation by parts gives the second. Nonnegative $\lambda$ supported on $\mathcal E$ and symmetric in $I,TI$ gives $\sum\lambda_I V_I\ge0$ for every primal feasible array. In particular, writing $P$ for the unscaled objective,
$$
  P+(G(e')^2w-1)\beta
        +\sum_{I\ne C_i}\alpha_I(\nabla\chi_I-\beta/N-r_I)
        +\sum_I\lambda_I V_I
                                 =-\sum_I\alpha_I r_I .          \tag{8}
$$

At $w=J_k$ the conditions $\alpha\ge0,\alpha_{C_i}=0,\sum\alpha=N$, the support, symmetry and nonnegativity of $\lambda$, and (7) are precisely the ordinary linear programming dual constraints. A pair multiplier puts equal coefficients on both starts, and a self-pair can give any nonnegative coefficient on its single start.

Conversely lift these multipliers to obtain (4). Write $\alpha_{i,n}=\alpha_{O_i+n}$ when $t_n\in(A_i,B_i)$, zero otherwise. Put $v_{i,n}=v_{O_i+n}$ when $n/E'\in(A_i,B_{i+1})$, zero otherwise. The first equation in (7) gives
$$
          \alpha_{i,n}-\alpha_{i,n-1}=v_{i,n}-v_{i-1,n}
$$
on these extended arrays. Outside a vertex gap all four terms vanish, since each low comparison connects two gaps and the endpoints are half integral in step units. Therefore $\sum_i\alpha_{i,n}$ is constant in $n$, equal to $N/E'$ by normalization. Define
$$
             U_i(t_n)=\frac{1}{G e'}\sum_{j\le i}\alpha_{j,n}.
$$
The left extension is zero by the endpoint order, and the right extension is $N/(G e'E')=J_k$ by the same order. Its increment is $v_{i,n}/(G e')$, giving exactly the prescribed paired deficits. The lift holds by uniqueness of the sum starting from the zero side. This proves the dual equivalence. Feasibility of the primal was proved in PairedProgram §1. Feasibility of (4) follows from §3 below. Linear programming duality proves attainment and (6). $\square$

## 3. Cut interpretation and a positive interior test

For $w$ as above, define
$$
         b_i=S'_{i-q+1}-(l'-w),\quad p(x)=\max\{i:S'_i\le x\},
    \quad P_x=p(x)+1,\quad R_x=p(x+l'-w)+q .
$$
Here $P_x\le i<R_x$ is equivalent to $b_i<x<S'_i$ up to finitely many endpoints modulo one. For each height $x$ use internal cuts $n_i/E'$ at integer times in slots $P_x\le i<R_x$, nondecreasing in $i$. Define
$$
     L(x)=\min\{n:t_n>-x\},\qquad D(x)=\min\{n:t_n>w-x\}.
$$
Use only
$$
                       L(x)\le n_i\le D(x).                       \tag{9}
$$
Take measurable choices with the common lift $n_{i+h}(x+1)=n_i(x)-E'$. Mixtures at each height are allowed. The amount assigned to $i,n$ is the integral, over $b_i<x<S'_i$, of the probability that $n_i=n$. Require these amounts to obey the support and pairing conditions on $\nu$ of §2. The permitted times are low in slot $i$. Indeed $-x>A_i$ and $w-x<B_{i+1}$ in this height range, and the two endpoints are midpoint times.

These cuts describe exactly (4), with the amounts equal to $\nu$. Extend the indices by $n_i=L(x)$ before $P_x$ and $n_i=D(x)$ at and after $R_x$. Set
$$
       U_i(t_n)=\int_{-t_n}^{w-t_n}\Pr(n<n_i(x))\,dx .            \tag{10}
$$
This respects both the order and the lift and has the two constant extensions. Within $A_i\le t_n\le B_{i+1}$ it gives
$$
        U_i(t_n)-t_n=b_i+
                        \int_{b_i}^{S'_i}\Pr(n<n_i(x))\,dx .
$$
For $x<-t_n$ in the internal range the probability is one, and for $x>w-t_n$ it is zero by (9). For $x$ in the integration window of (10) outside the internal range, the extensions give one below $b_i$ and zero above $S'_i$. These observations give the identity including at the two endpoints. Differences at consecutive times now give the stated deficits.

In reverse start from (4). The values $W_i(t_n)=U_i(t_n)-t_n$ are nonincreasing in $n$, nondecreasing in $i$, and between $-t_n$ and $w-t_n$ by the order and extensions. Choose $n_i(x)$ as the first $n$ with $W_i(t_n)\le x$. These give (9), the order and the lift. They have the specified constant choices outside the internal range, by the extensions and monotonicity. Formula (10) gives back the same values by integrating the indicator of $x<W_i(t_n)$. Thus the integral representation is exact. In the objective a step at $t_n$ receives $G e'$ times the measure, on its open height window, where $n_{i-1}\le n<n_i$. This assignment uses the actual step midpoints in a group, not the common time of its limiting row.

### A family of tests

We use physical, self-conjugate wall times as in [WallCuts §1](WallCuts.md). For $n$ divisible by $k$, all starts $O_i+n$ in use are self-conjugate. Include the local exclusions $n+2(i+1)=0\bmod M$ of that note, with periodic continuation and the same finite slot bounds. Such starts avoid $\mathcal A$ and its conjugate since the centers are a fixed physical distance from the horizontal walls and the row radius is fixed. Thus a low comparison at any retained wall belongs to $\mathcal E$. There is a retained wall in every $2k+1$ consecutive integer times. Indeed two successive candidates cannot both have exclusions in the fixed range of slots by irrationality of the limit of $k/M$, as in [WallSampling §3](WallSampling.md).

Choose a slot $j$ uniformly in $[P_x,R_x]\cap\mathbb Z$. Use the first eligible common wall in (9) for all internal cuts before $j$, and the last one in (9) for all remaining internal cuts. These choices exist since $D(x)-L(x)=wE'+O(1)$ and $w$ stays bounded below for the tests used here. They satisfy the lift rule and the pair conditions. This proves dual feasibility at $J_k$ and gives two further tests for any fixed $0<w_-<J<w_+<l$. All coefficients $\alpha$ are bounded independently of the grid by (4)–(5).

At $w=J_k$ this test has the following additional property. For each fixed small $\delta>0$ there exists $c_\delta>0$ such that
$$
        \alpha_{O_i+n}\ge c_\delta
              \qquad(A_i+\delta<t_n<B_i-\delta).                 \tag{11}
$$
In fact the heights allowing the given slot and step form the intersection
$$
                 (-t_n,w-t_n)\ \cap\
                              (S'_{i-q}-(l'-w),\, S'_i).
$$
Its length is the minimum of the two full lengths and the two cross differences $t_n-A_i,B_i-t_n$. The second full length is at least $l'-w$, with a positive limit. Removing $4k/E'$ at both ends still leaves length bounded below. For these heights the first and last wall times lie on opposite sides of $t_n$ and choosing $j=i$ charges this step. There are boundedly many choices of $j$ because the lift has bounded length in slots per unit height. This proves (11).

## 4. Control away from the ends

Take any maximizing solution to (1) with mean-zero $\chi$. Its objective $P$ is bounded below by the bounded trial in PairedProgram §1 and above by (8) at $w=J_k$. Apply (8) at $w_-$ and $w_+$ to see $|\beta|\le C$, since the coefficients of $\beta$ have opposite signs bounded away from zero. Thus the required increments $w_I^0=\beta/N+r_I$ have total absolute sum bounded independently of the grid. The total negative variation **inside** all the gaps is bounded by the same sum.

By (8) and (11), for each fixed small $\delta>0$ the total variation of $\chi$ on the middle parts
$$
                      A_i+\delta<n/E'<B_i-\delta
$$
of all gaps is bounded by $C_\delta$. Indeed use (11) with $\delta/2$ to bound the sum of the slacks there, and add the absolute sum of the required increments. On each such part fix one value $u_i$. Consecutive middle parts have common time intervals of length at least $l'-2\delta$, since $B_{i+1}-A_i\ge l'$. Choose one admissible wall there. Its self-pair gives $u_{i+1}\ge u_i-C_\delta$. One turn through the slots now bounds the oscillation of the $u_i$. We can change $\chi$ by an additive constant to make a chosen middle value zero, say in the middle of gap zero. Thus
$$
               |\chi_{O_i+n}|\le C_\delta\quad
                      (A_i+\delta<n/E'<B_i-\delta).               \tag{12}
$$
Here and below use this normalization, which works for every sufficiently small fixed $\delta$. The gap endpoints need not be separated from those of adjacent slots in the limit.

Within each gap, the bounded negative variation also gives a uniform upper bound in the left half and a uniform lower bound in the right half. In particular along a sequence, values tending to $+\infty$ must approach a right endpoint, and values tending to $-\infty$ a left endpoint. No control of the exceptional magnitudes is needed.

## 5. Bounded replacement

We detail how the path repair of [PairedCorrection §§2–5](PairedCorrection.md) works here. There are two differences. We omit the comparisons in $\mathcal A$ and its conjugate, and the large values of $\chi$ need not have any moment bound. We use the **sign** of the price of clipping at an endpoint.

First there are constants $J_0,C$ such that in any string of $J_0+1$ low starts $I,\dots,I+J_0$ some $\nabla_Z\chi_{I+j}\ge-C$. Indeed the conjugate phases in the string hit a fixed interval strictly in low, a positive distance from both sets of cuts, as often as desired for a sufficiently large fixed $J_0$. This follows from the irrational limit of $T/N$. For those hits the two conjugate values are bounded by (12). The total number of excluded starts due to $\mathcal A,T\mathcal A$ is bounded, and at most one vertical wall crossing occurs in this string for a large grid. Take enough hits and use (1). An interval as required exists since each limiting low length is positive. This proves the version of PairedCorrection (3) needed here.

Subtract the partial sums $g$ of $w_I^0$ starting from zero in each gap. The array $\chi-g$ is nondecreasing there, and $g$ is uniformly bounded. For a fixed margin $H$ to be specified below, apply the clipping of PairedCorrection §3. In each gap $i$ clip $\chi-g$ to $[-K+l_i,K+r_i^*]$, then add back $g$, calling the result $U$. Use nonnegative bounded constants $l_i,r_i^*$ that increase by $H+2\|g\|_\infty+1$ within runs of identical limiting left, respectively right, endpoints, starting afresh at each run. The bounds on $\|g\|_\infty$ can be used in the increments. The runs are finite by the lift. The clipping level $K$ can be any sufficiently large **fixed** constant after $H$.

For this assertion, choose a fixed narrow strip width $\delta$ much smaller than all positive limiting drops of adjacent endpoints and the minimum gap and low lengths. By (12) and the half-gap bounds, clipping up is confined to left strips, clipping down to right strips. A low step from a source clipped up has target either near a left endpoint of the same run, or bounded below independently of $K$. In the former case use the ordered lower bounds, and in the latter take $K$ sufficiently large. Similarly if its target is clipped down. These are the only adverse changes. It follows that
$$
   \nabla U_I\ge w_I^0\quad(I\ne C_i),\qquad
   \nabla_Z U_I\ge\min(H,\nabla_Z\chi_I)\quad(I\in\mathcal B).
                                                                    \tag{13}
$$
In particular on a pair in $\mathcal E$ either one new increment is at least $H$ or their sum is still nonnegative.

Here is the cost of this clipping. Each sample $\chi_{O_i+n}$ has coefficient
$$
   \mathbf1_{\{A_{i-1}<n/E'\}}-\mathbf1_{\{n/E'<B_{i+1}\}}
$$
in $\sum_{\mathcal B}V_I$. This follows by the incoming and outgoing low comparisons, inside its own gap. The coefficient is nonpositive in the left strip and nonnegative in the right strip. Thus
$$
                 \sum_{\mathcal B}\nabla_Z U_I
                            \le \sum_{\mathcal B}V_I .             \tag{14}
$$

For clarity we give the repair argument with the choice of constants. Paths in a gap diagram use allowed diagonal steps and low horizontal steps. Their horizontal count is bounded by a fixed $L_0$ by the monotone endpoints and the lift. The same steps may be rearranged in any order while keeping the intermediate horizontal steps low, since all left endpoints are below the initial time and all right endpoints above the final time. Hence on any path from $I$ to $I'$ with at least $J_0$ times as many diagonal steps as horizontal ones,
$$
 U_{I'}-U_I\ge \sum_{\rm original\ diagonal\ steps}w_j^0-C_4 .
$$
Use up to $J_0$ diagonal steps to find a good horizontal increment before each horizontal step as proved above, using (13), then the remaining diagonal steps. The absolute sums of $w_j^0$ on the old and new paths are bounded by splitting into at most $L_0+1$ ordinary segments. Thus $C_4$ is independent of $H,K$.

Take $P_0=(J_0+1)(L_0+1)+2$. Mark pairs in $\mathcal E$ with either starting phase in a sufficiently small fixed neighborhood of a limiting site or a limiting site minus $z$. From a marked pair count another marked pair as a successor if it has a start $I+Z+d+bZ$, $d,b\ge0,\ d+b\le P_0$, for either start $I$ of the former. The lengths of such chains are bounded, with no cycles. As in PairedCorrection §4 track both phases with exchange allowed. Each advances by between one and $1+P_0$ multiples of $z$ up to $O_{P_0}(1/N)$. More than twice the number of marked neighborhoods would force a repeated neighborhood on one track, impossible by irrationality and the choice of sufficiently small radii. Off the marked pairs the two values at each low step are bounded by (12). Use (13) to choose $m_0>C_4+1$ so that $\nabla_Z U_I<-m_0$ on $\mathcal E$ requires a marked pair. For a marked pair $e$ put
$$
                       m_e=m_0(2L_0+4)^{1+d_e},
$$
where $d_e$ is its maximum number of successor steps. On other pairs take $m_e=m_0$. Take $H>\max m_e$ and now fix $K$. On paths of length at most $P_0$ starting with a marked horizontal step of pair $e$, the sum of subsequent margins at steps in $\mathcal E$, plus $C_4$, is strictly smaller than $m_e$.

Use paths of length less than $P_0$ with every horizontal step in $\mathcal E$, starting with a horizontal step at $I$ of pair $e$ where $\nabla_Z U_I<-m_e$. At the endpoint $I'$ add the maximum $R_{I'}$ of zero and the path values
$$
      U_I-U_{I'}-m_e+\sum_{\rm diagonal}w_j^0
                          +\sum_{\rm later\ horizontal}m_{e'} .
$$
All path values at length exactly $P_0$ would be negative by the preceding bounds. Thus extending a maximizing path proves that $U+R$ still has the diagonal lower bounds and each retained horizontal increment is at least $m_e$ if $R_I>0$. In all cases it is at least $-m_e$ by the one-step path rule when needed. When neither source changes the two increments can only increase, so (13) and $H>\max m_e$ ensure nonnegative pair sums in that case too.

Finally $\sum R_I=O(1)$. Enlarge $m_0$ at its choice to exceed by at least one the constant in the good horizontal increment assertion. The variation of $U$ is bounded by the fixed cap and the negative variation inside gaps. Thus there are only boundedly many starting positions for these paths. Away from a bounded number of low endpoints a start must spend at least one unit of variation in the next $J_0$ steps at the source and target combined, by (13) and the good increment. These short segments have bounded overlap. From each start there are boundedly many paths and their displayed values are bounded. This proves the sum bound. In conjunction with (14) we have lowered $P$ by at most $O(1/N)$. Taking the odd part if desired proves (2).

To get (3), repeat [PairedProgram §4](PairedProgram.md) with $K_1$ a sufficiently large fixed constant. The $O(1/N)$ error in the coefficient of a nonzero group requirement is covered by taking the group increment margin to be a sufficiently large constant times $1/N$ in (7) there. One may choose this constant using the uniform bounds on core labels and on the diagonal coefficient before adding the $O(1/N)$ corrections. All constants can then be chosen in the same order as there. The total mass error is $O(1/N)$, and (8) there has error $O(1/N)$. This gives the improved errors, including the cost in (2). $\square$

### Finite verification

Run
~~~sh
python3 -B scripts/peak_paths/paired_cuts.py
~~~
The regression uses seven unboxed programs, with actual Pell permutations and synthetic symmetric fees and heights. It keeps every physical pair of low starts in the absence of a modified set. On the six smaller instances the cut equations are solved separately as well. SciPy proposes solutions, and all certificates are checked over the rationals. The script checks both orders, lifts, normalization, equality of the paired deficits, exact primal and dual objectives and the conversion to height intervals. The seven instances have 9,796 samples in total. The numbers of positive cuts in a given optimum can depend on the linear programming solver. The test includes orders four and twelve and does not use these synthetic examples as witnesses in the square.
