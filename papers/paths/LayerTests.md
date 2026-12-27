# Three circles, six sites and two colors of indices

This is the analytic path estimate for [parameter 27](SixSites.md). It replaces the finite tree of [PathBound](PathBound.md) in this geometry. There are two new points. One can put the entire weight in the separation test on **one prescribed circle**, including after reducing the peak of the weight. Also the cumulative mass in the middle of a chain of three controls the two outside paths. The proof does not assume that any of the paths is a step.

## 1. The tests

Use three circles of length one, with the sum of their lengths as measure and the average denoted by brackets. Put
$$
 z=1/\sqrt3,\quad U=z/3,\quad T=(1,U),\quad e=6U-1,\quad L=1-3U,
 \quad A=3/e,\quad \theta=9/(4\sqrt3),\quad
 G=2\theta A,\quad J=A/G,\quad a=L-J .
$$
The letter $J$ without an argument in this note is a length. In particular
$$
 e=.1547005\ldots,\quad L=.4226497\ldots,\quad J=.3849001\ldots,\quad
 a=.0377495\ldots,\quad 0<a<e/3,\qquad D_0=G(e-a).
$$
Everything below about the tests remains valid for $U$ sufficiently close to the indicated value, with $e,L,A,G,a$ computed accordingly.

Suppose the six sites in successor order satisfy
$$
 X_i\text{ on layer }2+i\bmod3,\qquad
 X_{i+1}=X_i+T-(0,s_i),\quad s_i\ge0,\quad \sum_{i\bmod6}s_i=e .
$$
Write $\mathcal H$ for the union of the six closed intervals $[X_i-s_i,X_i]$ in their own layers. We suppress the zero layer component of real shifts. The gap from $X_i$ to $X_{i+3}$ in its layer has length
$$
             l_i=L+s_{i+3}+s_{i+4}+s_{i+5}.
$$
In particular the low interval following $X_i$ has length $L+s_{i-2}+s_{i-1}$.

Choose offsets $b_i$ satisfying
$$
     0\le b_i\le a+s_{i-2}+s_{i-1},\qquad b_{i+1}\le b_i+s_i .        \tag{1}
$$
Take $w=G$ on the six intervals $(X_i+b_i,X_i+b_i+J)$ and zero elsewhere. They are low. If $W(t)=G\max(0,\min(J,t))$, set
$$
 C(X_i+t)=W(t-b_i)-W(t-b_{i-1}-s_{i-1})\qquad(0\le t\le l_i).
                                                                    \tag{2}
$$
These are continuous nonnegative tests with
$$
      C(X_i)=0,\qquad C'=w-w(\cdot-T),\qquad \langle C\rangle=1 .
$$
In fact on translating the gap back by $T$, the part before $X_{i-1}$ lies in the preceding high interval, and the remaining part covers the low interval after $X_{i-1}$ exactly. Both ramps have ended by the right endpoint. The integral in this gap is $A(b_{i-1}+s_{i-1}-b_i)$, proving the mean identity. The slopes are bounded by $G$.

**Concentration on a layer.** Choose $r$ so that $X_r$ is on the desired layer. For $i=r,r+3$ take
$$
     b_i=t_i,\quad b_{i+1}=t_i+s_i,\quad b_{i+2}=t_i+s_i+s_{i+1},
                       \qquad 0\le t_i\le a .
$$
The only possible nonzero pulses (2) are on the selected layer. Their widths, meaning the offsets between the two ramps, are
$$
                d_i=s_{i-3}+s_{i-2}+s_{i-1}+t_{i-3}-t_i .
$$
They add to $e$. With $t_r=t_{r+3}=0$ their heights are at most $Ge$. Alternatively choose $t_i$ at the larger of the two initial widths equal to the smaller of $a$ and half the initial width difference, and take the other $t$ zero. This preserves (1), and the resulting heights are at most $G\max(e/2,\max d_i^{\rm initial}-a)\le D_0$.

We will also use tests that vanish in a neighborhood of each low endpoint in the $w$ variable. Replace the offsets by $(1-\epsilon)b_i+\epsilon a/2$. This keeps (1), gives a buffer $\epsilon a/2$ at each end of every low interval and changes $C$ in uniform norm by $O(\epsilon)$.

## 2. A single linked pair

In this section and the next assume $X_{5-i}=-X_i$, so $s_i=s_{4-i}$. Suppose $y_j=y+jT$ and a finite interval of integer indices is partitioned into consecutive blocks. Adjacent indices $j,j+1$ can belong to the same block only if $y_j\in\mathcal H$. Assume a block has at most three entries. For two links in one block suppose the high intervals encountered are distinct. These conditions will hold in the application, even when the limits of some sites differ by $T$.

Let $u_j,v_j\in[0,1]$ be nondecreasing, with $v_{j+1}\ge u_j$ at each break between blocks. Take the average of the three layer tests with both $t$'s zero in §1. Then with $c_j=C(y_j)+C(-y_j)$,
$$
       \sum_j c_j (u_j^2+v_j^2-u_j v_j-v_j)\le 2Ge/3<D_0 .       \tag{3}
$$
Indeed $C\le Ge/3$ and it is $G/3$-Lipschitz in each layer. In a linked pair write $y_j=X_i-d$, $0\le d\le s_i$. The two arguments at this index and their reflections are within $d$ of sites, and those at the next index within $s_i-d$. Thus the sum of the two coefficients is at most $2Gs_i/3$. For three entries add this bound for the two links. Every block has coefficient sum at most $2Ge/3$. Let $p$ be the last $u$ in the block, $q$ the last $u$ of the preceding block or zero initially. At each entry the factor is at most $(p-q)^2-q(1-p)$. To see this, maximize first over $q\le v\le1$ by convexity, using $f(u,q)-f(u,1)=(1-q)(u-q)\ge0$ for the factor $f$. Then increase $u$ to $p$. Summing the squares of the nonnegative successive increases proves (3).

## 3. A chain of three

Suppose
$$
        s_0=s_1=s_3=s_4=0,\qquad s_2=s\ge e/2,\qquad s_5=e-s .
$$
Only the two high intervals on layer 1 may produce links in the block partition. A block thus has size one or two. Color the layer-0 singletons red, the remaining blocks blue. Red blocks cannot be consecutive. Let
$$
                     D=G\max(e/2,s-a).
$$
Take the reduced-height test of §1 on layer 0 for the red test, and on layer 2 for the blue test. With $c_j$ as before, the red test has coefficients zero off red and at most $2D$ on red. The blue test has coefficients zero off blue and **sum at most $D$ on each blue block**.

For the latter assertion, singletons have only one possibly nonzero summand. For two entries $y_j=X_i-d$, $i=2,5$, the two arguments on layer 2 are $-y_j$ and $y_j+T$, at offsets $d,s_i-d$ after $X_{i+1}$, using $-X_i=X_{i+1}$. If $i=5$, their total is at most $Gs_5$. If $i=2$ it is at most
$$
   G\big((d-b_3)_++(s-d-b_3)_+\big)\le G(s-b_3)=D ,
                    \quad b_3=\min(a,s-e/2).
$$
At $s=e$ equality in this last bound requires $d=0$ or $d=e$.

Let $u_j,v_j,w_j'$ be three nondecreasing sequences in $[0,1]$. The prime on $w_j'$ distinguishes this path from the weight. Require
$$
        v_{j+1}\ge u_j,\qquad w'_{j+1}\ge v_j
                            \quad\text{at every block break}.
$$
Define
$$
 f(u,v,w')=u^2+v^2+(w')^2-uv-vw'-w' .
$$
For at least one of our two tests,
$$
                   \boxed{\ \sum_j c_j f(u_j,v_j,w'_j)\le D.\ }       \tag{4}
$$

**Proof.** In each block take an entry maximizing $f$. Write $v_i^*$ for its middle level, now indexing by blocks, and $f_i^*$ for the value of $f$. Set the exterior middle levels to zero on the left and one on the right. With $d_i=v_i^*-v_{i-1}^*$ include the increase to the exterior right level. The $d_i$ are nonnegative of sum one. We have
$$
 (f_i^*)_+\le g_i=d_i^2+d_id_{i+1}+d_{i+1}^2 .                       \tag{5}
$$
In fact $u\le v_{i+1}^*$ and $w'\ge v_{i-1}^*$ on this block. Maximizing $u(u-v_i^*)$ and $w'(w'-v_i^*-1)$ separately, one may take $u=v_{i+1}^*$ and $w'=v_{i-1}^*$ by the endpoint comparisons. This gives $g_i-v_{i-1}^*(1-v_{i+1}^*)$.

Let $R,B$ be the red and blue sums of $(f_i^*)_+$. The costs of the tests are at most $2DR,DB$. Suppose $R\ge1/2$ and $B\ge1$. Then
$$
 \tfrac32\le R+B\le 2\sum d_i^2+\sum d_id_{i+1}
                           \le \tfrac12+\tfrac32\sum d_i^2,
$$
so some $d_j\ge2/3$. This increase belongs to the pair of increases of a red block. Otherwise $R\le(1-d_j)^2$ by disjointness of the red pairs. Write $x,y$ for the two increases of this red block and $p=1-x-y\le1/3$. We have
$$
       B\le x^2+y^2+\max(x,y)p+2p^2
                          \le 1-p+2p^2-2xy .                      \tag{6}
$$
Indeed each of $x,y$ can enter just one blue block, and the cross terms with the remaining increases have the indicated bound. The squares and adjacent products solely among the remaining increases cost at most $2p^2$, by expanding the square of their sum. Hence $p=xy=0$, giving $B\le1$. This proves (4). $\square$

### 3.1 Stability used for the finite grid

The estimates are uniform in the length of the list. With errors $-\eta$ allowed at block breaks, (5) holds with an additive $O(\eta)$, by the same comparisons on enlarged intervals. The pair estimate (3) also has total error $O(m\eta)$ on a list of $m$ entries. If there are small errors in the coefficient bounds for each fixed list, they can be charged separately by the uniform bound on the factors.

Here are details of the quantitative implication for (4). Suppose both costs are at least $D-\epsilon$, and put $\sigma=\epsilon+m\eta$ including any total coefficient error in $\epsilon$. For small $\sigma$,
$$
 R\ge1/2-O(\sigma),\qquad B\ge1-O(\sigma).
$$
The previous proof gives a red pair containing an increase at least $2/3-O(\sigma)$, then $p=O(\sigma)$ and $xy=O(\sigma)$ by (6). One increase is $1-O(\sigma)$. Only the two blocks sharing it can have a nonnegligible positive factor. They must be present, one red, one blue. The blue maximum is $1-O(\sigma)$ up to errors and the red maximum is at least $1/2-O(\sigma)$.

More precisely the blue upper bound can be used alone to pay for the tails once the red lower bound is bounded away from zero as above. If $R\ge .49$ and $B\ge .99$ and $m\eta$ is small, the dominant increase is greater than $.6$ by the same sum bound. Put $p'=1-\max d_i$. By (6) with $p\le .4$ and the dominant increase greater than $.6$,
$$
            B\le 1-cp'+O(m\eta)                                  \tag{7}
$$
with an absolute $c>0$.

We now bound the tails strictly before and strictly after the two blocks sharing the dominant increase. The representative middle levels there are within $p'$ of zero and one. Thus $u$ before the first block is at most its representative middle level plus $\eta$, and $w'$ after the second is at least its representative middle level minus $\eta$. For $w'$ before the first and $u$ after the second use the following additional observation. If the red block is first, the blue maximum tending to one forces $u$ there to tend to one and $w'$ to zero. More quantitatively, on blue $v=1-O(p')$ and $u\ge u_{\rm red}\ge .6$ since the red level has $v=O(p')$ and $f\le u^2+O(p')$. In the formula $f(u,1,w')=1-u(1-u)-w'(2-w')$ both losses thus control the distances linearly. The errors for the two outside paths can consequently be bounded by
$$
                O\big(p'+\eta+|1-f_{\rm blue}^*|\big).             \tag{8}
$$
For the reverse order reverse the list and replace $(u,v,w')$ by $(1-w',1-v,1-u)$, preserving $f$ and the break conditions. In (8) the extra error is $O(1-B+O(m\eta)+(p')^2)$ with a sufficiently large constant on the $m\eta$ term, by (5) on the other blue blocks. Thus the bound on **all** outside tails is $O(1-B+C m\eta)$, by (7). The representative middle levels alone suffice for the middle path by monotonicity. If the median crossing $v_0\le1/2\le v_1$ is prescribed, both blocks lie within four entries of zero.

For clarity, in the limit of exact extremality with both blocks singletons, the only possibilities in their order from left to right are
$$
\begin{array}{c|c|c}
 &\text{first}&\text{second}\\\hline
 \text{red first}&(u,0,0),\quad 1/\sqrt2\le u\le1 &(1,1,0)\\
 \text{blue first}&(1,0,0)&(1,1,w'),\quad 0\le w'\le1-1/\sqrt2 .
\end{array}                                                       \tag{9}
$$
The adjacent levels outside are all zero or all one. This leaves a real interval for one outside mass. The proof in SixSites charges that interval against the actual derivative of the limiting score.
