# The near-wall row must break at bounded intervals

We continue [WallPins](WallPins.md), using its coordinates, angle convention and subsequence convention. There the sites of depth at most $10\epsilon$ could all be on the wall in a putative counterexample. Here we allow the sites to be off the wall and bound the lengths of their contact chains.

**Theorem 1.** There are absolute constants $\epsilon_1>0$ and $L_1$ with the following property. In a rigid core with separation one consider a part of a face as in [WallPins (2)](WallPins.md), of depths in $(\sqrt3,\sqrt3+\epsilon]$, $0<\epsilon\le\epsilon_1$. Work between this chain and the wall. If the face continues inward for more than two units throughout the strip, every contact chain of sites at depths in $[0,10\epsilon]$ there has horizontal span at most $L_1$. Here the strip is the interval of abscissas of the given face chain. It is enough to have the hypotheses in that strip.

In particular in applying the passage argument of WallPins to strips of unbounded length and $\epsilon\to0$, a putative core must use arbitrarily many **different** components of the near-wall row, each of bounded size. The proof allows every angle of turn to tend to zero. It uses exact finite-grid inequalities even in that case.

## 1. If a near-wall chain is long

Suppose not and take $\epsilon\to0$ with the spans tending to infinity. Use the local limit and persistent contact data as in WallPins §1, with origin near the middle of such a span. Work first on each fixed interval with buffers. In addition to the $B$ chain we have a chain $C$ of unit steps, with depths $c_i\in[0,10\epsilon]$. No further near-wall site can occur between two consecutive ones. As in that note, the sites in between, denoted by $A$, have depth at most $\alpha+\epsilon$, where $\alpha=\sqrt3/2$, and now at least $\alpha$ since a nearest $C$ in abscissa is at most $1/2$ away. Indeed a point between the rows must be above the $C$ sites rather than below them by that vertical distance. Thus in the limit the $A$ sites are in slots $(i+1/2,\alpha)$, and the $C$ sites are at $(i,0)$, numbering so $B_i$ limits to $(i,\sqrt3)$. At least one $A$ exists since each $B$ must have a supporting contact. All labels in this proof refer to this order, without requiring exact alignment.

Write
$$
        B_{i+1}-B_i=E(\theta_i),\qquad
        C_{i+1}-C_i=E(\phi_i),\qquad E(v)=(\cos v,\sin v).
$$
All angles here tend to zero at each fixed index. The $\theta_i$ are positive and strictly increasing. At every $C_i$ off the wall,
$$
                            \phi_{i-1}>\phi_i .                   \tag{1}
$$
Otherwise all its neighbors are in a closed half-plane. We use single-site blocking and the rank of the active constraints throughout, counting only sites of the core.

An interior $C_i$ has at most two $A$ contacts. A wall $C_i$ has at most one with **at most one exception** on the limiting line. Indeed two require both incident sites $A_{i-1},A_i$ at depth exactly $\alpha$ with horizontal offsets $-1/2,1/2$. Their rays from $C_i$ must be separated by at least $\omega=\pi/3$. In particular both neighboring $C$ steps are horizontal, by the same angular condition. Now $B_i$ needs a contact with one of those two sites. It cannot touch $A_i$ on the right: $B_{i-1}$ would be closer than one to $A_{i-1}$ by the translation comparison in WallPins §3. Write
$$
     B_i=(x_i,Y_i),\quad C_i=(z_i,c_i),\quad
     g(y)=\sqrt{1-y^2},\qquad h_i=x_i+1/2-g(Y_i-\alpha).
$$
Touching the left site requires $z_i=h_i$. But $z_{i+1}-z_i\le1$ whereas
$$
   h_{i+1}-h_i\ge\cos\theta_i+\sqrt3\sin\theta_i>1               \tag{2}
$$
since $-g'\ge\sqrt3$ for $y\ge\alpha$. This proves the exception bound.

## 2. Equality in the rank count

On a finite interval write $N,m,c$ for the three counts in order $B,A,C$, so $c=N+O(1)$ and $m\le N+O(1)$. The $B$ contacts and the $C$ contacts within their rows give $N+c+O(1)$ constraints. The $AC$ contacts and the wall incidences together give at most $2c+O(1)$ by §1. Denote by $e_A$ the $AA$ contact count, by $d_B$ the $AB$ contact count. We have
$$
              e_A+d_B\le 2m+O(1).
$$
In fact use the active runs of WallPins, meaning runs of $AA$ contacts with $B$ support at each site. Each can have at most one site $D$ with both $B$ contacts. Removing an inactive $A$ splits a run of contacts in two, and loses one site contributing to $d_B$. More precisely, with $\nu$ inactive sites there are $m-e_A+\nu+O(1)$ active runs, since inactives have both neighbors and are nonconsecutive. Also $d_B=m-\nu+\#D+O(1)$. Thus every complete active run without a $D$ costs one constraint.

The rank required by the frozen exterior is $2(N+m+c)$. Substitution shows that, uniformly over finite intervals, the number of vacant slots, the total shortfall in the $C$ incidence bounds in §1 and the number of active runs without $D$ are all bounded. These counts can therefore be discarded by moving to a tail of the limiting line.

There are also only boundedly many inactives. Otherwise an inactive would have runs on either side each containing a $D$. The neighboring active sites must then **both** be $D$, since the left run ends with a right contact and the right run begins with a left contact. But
$$
                              |D_{i+1}-D_{i-1}|>2 .
$$
Indeed the two successive vectors in WallPins §2 have lengths $\cos b_j+2\alpha\sin b_j\ge1+b_j$ for small positive $b_j=(\theta_{j+1}-\theta_j)/2$. The difference of their directions is $b_{i-1}+b_i$. Projecting on their angle bisector proves the strict inequality. This is incompatible with both $AA$ contacts at the inactive site.

We now work on a tail with all slots occupied and active, every interior $C$ carrying both contacts and every wall $C$ exactly one. No infinite active run can persist on the tail. Such a run would eventually be a translate of $B$ by WallPins §2, so its consecutive angles are positive. At an interior $C_i$ both $A$ contacts make it the lower equilateral apex on $A_{i-1}A_i$. Two such consecutive interior sites have distance greater than one by the strict turn formula of WallPins §2, impossible. Thus there would be infinitely many wall sites, all but one of them touching to their left: a contact on the right at $A_i=(u_i,v_i)$ requires $z_i=u_i-g(v_i)$, increasing by more than one per step as in (2). Every $A_{i-1}$ would then touch $C_i$ since each interior $C_i$ does too. The resulting rhombi force all the $C$ angles on this tail to be positive, so they could never reach a wall again.

Consequently we can use a tail where every active run is finite and contains a $D$. Every left contact has $\lambda_i>0$ in the notation
$$
       A_i=B_i+E(\lambda_i-\omega),\qquad\lambda_i\le\theta_i .
$$
In fact the left contacts in its run are translates from the $D$ with the same offset $\lambda_i=\theta_j$ at that $D_j$. Likewise a right contact has
$$
       A_i=B_{i+1}-E(\omega+\nu_i),\qquad \nu_i\ge\theta_i>0 .
$$
The $AA$ edge angles within each run are positive and nondecreasing, by the rhombi on both sides of its $D$. At two edges incident to the $D$ the angles coincide.

## 3. Contacts at the wall choose a common side

There must be infinitely many wall sites. If all $C_i$ on a tail are interior, every $A_i$ is the upper equilateral apex on $C_i C_{i+1}$. Consecutive upper apices have distance greater than one by (1) and the reflected turn formula. All $A_i$ would be singletons and hence $D_i$. But at two successive such slots the two common neighbors of the $A$ sites are $B_{i+1}$ and $C_{i+1}$. Their rhombus gives $E(2\omega+\phi_i)=A_i-C_{i+1}=B_{i+1}-A_{i+1}=E(2\omega+\theta_{i+1})$. Thus $\phi_i=\theta_{i+1}$ throughout this tail. This contradicts (1).

Consider consecutive wall sites $C_j,C_k$ along the row. Suppose the former touches to its right and the latter to its left. Then all $A_i$, $j\le i<k$, are the upper equilateral apices on their $C$ edges. We claim
$$
                         z_j>h_j,\qquad z_k\le h_k .               \tag{3}
$$
At the last apex, if its contact to $B$ is on its right then
$$
 z_k=x_k+g(v_{k-1})-g(Y_k-v_{k-1})\le h_k
$$
using $v_{k-1}\ge\alpha$. If the contact is on its left then $z_k=x_{k-1}+g(v_{k-1})+g(Y_{k-1}-v_{k-1})<x_{k-1}+1<h_k$ by concavity of $g$ and (2). This proves the second assertion. When $k=j+1$, depth $\alpha$ forbids a left contact by $\lambda_j>0$, and the right contact yields $z_k=h_k$, proving the first assertion also.

When $k>j+1$ the first two apices cannot touch each other by (1). Thus the first apex is at the end of its active run and has a left contact. Then $v_j=Y_j-\sin(\omega-\lambda_j)>Y_j-\alpha$, so
$$
                   z_j=x_j+g(Y_j-v_j)-g(v_j)>h_j .
$$
This proves (3). In view of (2) at most one pair of consecutive wall sites can have this choice of sides. On a further tail all wall sites touch to the same side.

## 4. Excluding the two choices

If all wall sites touch to their right, $A_i$ touches $C_i$ for every $i$, using §2 for the interior sites. Write $A_i=(u_i,v_i)$ throughout. Every $AA$ contact is parallel to the corresponding $C$ edge, so no two successive ones can occur: their angles would be positive and nondecreasing, contrary to (1) since the first positive $C$ angle ends off the wall. Every active run has length at most two.

At a wall $C_i$, if $A_i=D_i$ then $z_i=u_i-g(v_i)$ for the coordinates of this $D_i$. There is at most one such wall contact since these values increase by more than one per step on the entire list of potential $D_i$, by WallPins §6. Otherwise $A_i$ is first in a pair: a preceding $AA$ contact would require a positive $C$ angle ending at the wall. The pair must be $A_i,D_{i+1}$. Its $AA$ angle is $\theta_{i+1}=\phi_i>0$, so $C_{i+1}$ is interior and also touches $A_i$. Thus
$$
                   B_{i+1}-C_i=2E(\omega+\theta_{i+1}) .
$$
Here $z_i=x_{i+1}-\sqrt{4-Y_{i+1}^2}$. Once again these values increase by more than one per step by (2) with the radius doubled. This contradicts infinitely many wall sites.

Finally suppose all wall sites touch to their left. Every $A_{i-1}$ touches $C_i$. As before active runs have length at most two, and the edge $A_{i-1}A_i$, when present, makes angle $\phi_i$.

There must be a wall $C_j$ just after an interior site. Otherwise a tail of $C$ is straight, forcing all $A$ sites to be $D$ and contradicting WallPins §6. At any such return to the wall, $\phi_{j-1}<0$ and $A_{j-1}$ is the upper apex on $C_{j-1}C_j$. We have $v_{j-2}\ge v_{j-1}$. Indeed write $A_{j-2}-C_{j-1}=E(2\omega+\beta)$, with $\beta\le\phi_{j-2}$ by separation. Since $c_{j-2}\ge0$ and $c_j=0$ we have $\phi_{j-2}\le-\phi_{j-1}$, so $\sin(\omega-\beta)\ge\sin(\omega+\phi_{j-1})$, as claimed.

The edge $A_{j-2}A_{j-1}$ cannot occur. Thus $A_{j-2}$ ends a run and has a left contact, and $A_{j-1}$ starts one. The latter cannot be $D$: we would have
$$
 Y_{j-1}=v_{j-1}+\sin(\omega-\theta_{j-1})
              <v_{j-2}+\sin(\omega-\lambda_{j-2})=Y_{j-2}.
$$
So $A_{j-1}$ has only the right contact and is paired with $D_j$. In particular
$$
 \phi_j=\theta_j>0,\qquad
            B_j-C_j=E(2\omega+\phi_{j-1})+E(\omega+\theta_j).       \tag{4}
$$

The new interior site $C_{j+1}$ touches $A_j$ and $A_{j+1}$. By the rhombus from the pair, $A_j-C_{j+1}=E(2\omega+\phi_{j-1})$. The other ray, to the upper apex $A_{j+1}$, is $E(\omega+\phi_{j+1})$. Hence $\phi_{j+1}\le\phi_{j-1}<0$ and $v_{j+1}<v_j$. The preceding argument now applies to $A_j,A_{j+1}$: there is no $AA$ contact between them, and the height comparison forces $A_{j+1}$ to start a pair with $D_{j+2}$. Therefore $\phi_{j+2}=\theta_{j+2}>0$, forcing $C_{j+2}$ to be on the wall by (1). In particular $\phi_{j+1}=-\theta_j$.

Apply (4) again at $j+2$ and subtract. With $p=\theta_j$, $q=\theta_{j+1}$, $r=\theta_{j+2}$ and $d=-\phi_{j-1}$ we obtain
$$
 E(2\omega-p)-E(2\omega-d)+E(\omega+r)-E(\omega+p)
                                      = E(q)-E(-p),
           \qquad 0<d\le p<q<r .
$$
The vertical component gives $.51(p-d+r-p)\ge .99(q+p)$ for sufficiently small angles. Thus $r-p>1.9q+.9p$. In the horizontal component the first difference has magnitude at most $p$, and the second at least $.8(r-p)$. The right side has magnitude at most $q^2$. These inequalities contradict each other for small $q$. This completes the proof. $\square$
