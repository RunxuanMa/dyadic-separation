# Which actual contacts carry a row charge?

The common minimizing test of [LoadCuts](LoadCuts.md) can be chosen to recover the **individual physical edge forces**, even for nonunique contact balances. Consequently an actual contact row with noninteger fee and loads bounded below is necessary in the small loss band on the thin family. Its vertices cannot all vary independently of the neighboring rows. We also give the limiting balance through equal cumulative entries.

## 1. Probing single steps

Adopt [LoadCuts §§1–2](LoadCuts.md) throughout. In particular work at a closed global optimizer in the specified band, with equality of minimum separation, and use the enlarged square. Take **any** nonnegative balance of (3) there, with the indicated sum $N$ and coefficient $0\le\mu\le1$. The two applications are to regular points with $0<L'(d)<\infty$ and $\mu=1/L'(d)\le1$, and to nonzero nonnegative self-stresses with $\mu=0$, including at genuine jumps. The proof uses just the balance, so it applies to any other such admitted coefficient at a closed optimizer. Set
$$
                 \epsilon=1/N+\mu/k,\qquad \rho=W/k .
$$

Use the StepRecovery centers and finite law $u$. A chain with first center $C$ has $m$ columns. For a row $a$ with offset $j$ let
$$
  I_i=C+(i-1)T+j\quad(0\le i\le m+1),\qquad
       G_a=\{TI_i:0\le i\le m\}.
$$
These are the groups of [PairedProgram §1](PairedProgram.md). The $m+1$ consecutive edges in the $Q=T$ direction starting at $I_0,\ldots,I_m$ unfold to diagonal steps of direction $P=1$ starting in $G_a$ after reflection. Write $\lambda_{a,i}$ for the physical load on edge $I_i,I_{i+1}$, using zero on noncontacts. Include the other half of the rows with reversed order. All these edges are in the physical interior in the chosen reflected tile. In sums over the $P$ steps we distribute the physical diagonal loads equally over the reflected starts representing that edge. In particular
$$
                         \lambda_{TI_i}^{P}=\lambda_{a,i}/2 .     \tag{1}
$$
Indeed each interior diagonal has four unoriented reflected segments, two of each direction. Its two $P$ starts are $I,-1-I$ in the $P$ coordinate. The two row groups are reflected into one another. These claims also follow from $T^2=1\bmod N$ and $I\mapsto-I$ on vertices.

Use the notation
$$
                 K=\mathcal Q Ge,\qquad
         \mathcal Q'_k=2\theta'_k A^2,\qquad
                   f_a(u)=\tfrac12\Big(\sum_{i=0}^m
                       (u_{i+1}(j)-u_i(j))^2-1\Big)
$$
with $u_0(j)=0,u_{m+1}(j)=1$. In particular $K$ and $\mathcal Q'_k$ are bounded above and away from zero. Denote the affine price by $B_k(C,w)$ and the law polytope by $\mathcal P$.

**Theorem 1.** There is a single paired coefficient $\gamma$ satisfying [LoadCuts (2)](LoadCuts.md) and
$$
          \sum_a\sum_{i=0}^{m_a}
          \left|\frac{\gamma_a}{m_a+1}-
                    \frac{\mathcal Q'_k}{2K(m_a+1)}\lambda_{a,i}\right|
                                    \le C'\epsilon .             \tag{2}
$$
In particular the forces on the entire row, including both of its outer edges, agree up to $O(\epsilon)$. The errors are uniform on the finite extraction with no assumption on the size of a multiplier.

**Proof.** The paired coefficient polytope $\mathcal D$ of [PairedCuts (4)–(6)](PairedCuts.md) is invariant under reflection of the grid. We may use its symmetric part. Indeed, in the array formulation with multipliers for the diagonal and horizontal inequalities, reflection on the steps is $I\mapsto-1-I$, and on the horizontal starts it is $I\mapsto-Z-I$. It preserves the eligibility conditions, the center exclusions and the binary reference, and the normalization. Equivalently reflect the dual arrays of the linear program before writing them as (4)–(5) there. The costs at symmetric inputs agree with the costs on the symmetric part by averaging. Use symmetric step probes $|z_{a,i}|\le1$, with matching values at reflected starts. Put $\bar z_a=(m_a+1)^{-1}\sum_i z_{a,i}$.

For $w\in\mathcal P$ put
$$
 l_a=f_a(u)+Df_a(u)[w-u],\qquad p=\min_{\gamma\in\mathcal D}
                                     \gamma\cdot(l+\bar z).
$$
In the trial displacement of LoadCuts §4, use the modified requirements
$$
     \widetilde D_{TI_i}^{\mathrm{lin}}
        =D_{TI_i}^{\mathrm{lin}}-\mathcal Q'_k z_{a,i}/(m_a+1)
$$
on each group, unchanged elsewhere. The sum on the group is now $-\mathcal Q'_k(l_a+\bar z_a)$. Thus [PairedProgram §2](PairedProgram.md) applies to the change between averages and individual requirements. The difference has sum zero on each group, is bounded, and the intermediate vertices and their incoming and outgoing horizontals are exempt. The cap estimate and all the bounds in LoadCuts (8) hold with this modified requirement and the new $p$. They use only fixed uniform bounds on the requirements and their symmetry. In particular the trial displacement still has price $B_k(C,w)+O(1/k)$ and need not be a feasible packing.

For clarity, on a group (11) of LoadCuts now has the additional term $-\mathcal Q'_k z_{a,i}/(m_a+1)$ on the right. Multiplication by the diagonal factor $1+O(1/N)$ changes this term by just $O(1/N)$ on the bounded set of steps. The positive square there is unchanged and cancels the same squared vector change to $O(\epsilon)$. Elsewhere all work estimates are unchanged, including the comparison with the uniform mixture on the core. Thus summing over the original physical forces, divided between the copies as in (1), gives the following version of LoadCuts (7):
$$
 p-d-\frac{\mathcal Q'_k}{2K}\sum_{a,i}
             \lambda_{a,i}\frac{z_{a,i}}{m_a+1}
     \ \le\ \mu\big(B_k(C,w)-B_k(C,u)\big)+C_0\epsilon .          \tag{3}
$$
All terms other than $p$ are independent of the paired coefficient.

Maximize the difference of the two sides without the error in (3) over $w,z$ and interchange this maximum with the minimum defining $p$, by finite linear minimax. For the resulting single symmetric $\gamma$, take $z=0$ and use the lower bound $\gamma\cdot f(u)\ge\mathscr P_\infty\ge d-C\epsilon$ from LoadCuts (1). This gives both inequalities of LoadCuts (2). Taking $w=u$ and maximizing over $z$ gives (2), since the coefficient differences are symmetric and the box therefore attains their full absolute sum. $\square$

## 2. The adjacent rows

In this section $J,\bar J$ are the **vectors** of [CornerScale (6)](CornerScale.md), and $P=1,Q=T,Z=1+T$ are the step directions. Write $E_i$ for the actual enlarged edge from $I_i$ to $I_{i+1}$, and $E$ for an arbitrary edge oriented in a positive step direction. All local vectors and gradients are unfolded into the same tile. Write $u_i=u_i(j)$ in the row and set
$$
           g_{a,i}=2u_i-u_{i-1}-u_{i+1},\qquad 1\le i\le m.
$$
Use the closed optimizers and the coefficient of Theorem 1. A **vertex of the list** here means $I_i$ for $1\le i\le m$ and $-R<j\le R$. The fixed extraction keeps each such local patch in the interior and excludes other independent centers from its bounded translates by $1,T$, by the break margins and [GridPressure §1](GridPressure.md). The reflected copies give the same physical statements in their own orientation.

Use the incident $P,Z$ edges, with the following nonnegative weights, zero on noncontacts:
$$
      \pi_E=\frac{\mathcal Q'_k}{2K}
                    \frac{\lambda_E E\cdot J}{B|J|^2 A}.
$$
Use the full physical load here, with no division between copies. Indeed $E\cdot J=1+O(B)$ in both directions.

**Theorem 2.** Uniformly, $\pi_E=O(1)$ on all the indicated edges. At every vertex of the list,
$$
      \sum_{\rm out}\pi_E-\sum_{\rm in}\pi_E
                      =\gamma_a g_{a,i}+O(\epsilon+\mu\rho).      \tag{4}
$$
Put $s_E=(|E|^2-\sigma^2)/(2B)$ with $\sigma=\ell t(d)$. There is the further estimate
$$
    (\lambda_{a,i-1}+\lambda_{a,i})
              \min_{E\ {\rm incident\ of\ type}\ P,Z}s_E
                                        \le C\mu\rho .           \tag{5}
$$
In (5) there is **no** additive $O(1/N)$ error. In particular at a self-stress a vertex incident to even one positively loaded $Q$ edge actually has a $P$ or $Z$ contact. The latter need not be positively loaded.

**Proof.** By [LoadCuts (1), (6)](LoadCuts.md) the restored primitive differs from the finite core by $O(\epsilon)$ uniformly. Apply the local edge formulas of [LocalRows (1), (5)](LocalRows.md) with this error. In particular
$$
 \begin{aligned}
     E_i&=\bar E_0+B(J H_{I_i}+\bar J x_{T I_i}),\\
     E_i\cdot J&=B |J|^2 A(u_{i+1}-u_i-1/2+O(\epsilon)).
 \end{aligned}                                                     \tag{6}
$$
In fact $x_{T I_i}^u=0$ on these groups, and $2\bar E_0\cdot J=-BA|J|^2$. For each outgoing $P$ and $Z$ edge, respectively,
$$
 \begin{split}
   s_E/A &= u_i(j+1)-u_i(j)+O(\epsilon),\\
   s_E/A &= u_{i+1}(j+1)-u_i(j)+H^b_j+O(\epsilon),
 \end{split}                                                       \tag{7}
$$
where $H^b_j$ is zero on low and one on high for the conjugate long label. Include the exterior entries $u_0=0,u_{m+1}=1$, and the initial and final constant rows on columns $1,\ldots,m$. Use the corresponding predecessor for incoming edges. This follows from CornerScale (7) and the core labels of PairedProgram, including at the two end offsets.

The derivative bound
$$
      |\nabla_{I_i}\mathcal L_k\cdot J|\le C N\rho
$$
uses the score derivative at a single vertex of LocalRows §1, $|\Psi_{I_i}|\le C\rho$ by [PricedRows §4](PricedRows.md), and the normalization of $\mathcal L_k$. The unrestricted vertex gradient is $O(N)$. The equality of interior forces in [LoadCuts (3)](LoadCuts.md) gives, with $\Lambda=BK/N$,
$$
   \sum_{\rm out}\lambda_E E\cdot J-\sum_{\rm in}\lambda_E E\cdot J
      =\lambda_{a,i-1} E_{i-1}\cdot J-\lambda_{a,i} E_i\cdot J
                             -\Lambda\mu\,\nabla_{I_i}\mathcal L_k\cdot J
$$
for the $P,Z$ sums on the left. Use (2), (6) and the definition of $\pi$ to obtain (4).

To bound the weights, vary the positions of all vertices of a single chain in one physical patch by $J(\widetilde u_i(j)-u_i(j))$, where $\widetilde u$ is the common uniform probability law on $[-R,R]$ in each column, in cumulative coordinates. Keep every other vertex fixed. The balance is an equality on this variation by interiority, using a sufficiently small scalar multiple if necessary. Every incident $P,Z$ contact has a positive projection of the displacement difference onto the oriented edge, bounded below by a fixed positive constant. In fact the main term in (7) is $O(\epsilon)$ on a contact and is at least $1/(2R+1)$ at the uniform law, including the incoming and outgoing boundary edges. All incident $Q$ terms on the right of the work comparison are $O(B)$ by (6) and the load bound. The applied work is $O(\mu B\rho)$. This proves the bound.

For (5) the only case to check has all four $P,Z$ edges slack. Let $U$ be the unit normal to $E_{i-1}+E_i$ with $U=J/|J|+O(B)$, and put
$$
       r= \min s_E,\qquad d_0= |(E_{i-1}-E_i)\cdot U|/B ,
$$
taking the minimum in (5). A move of this vertex alone by either sign of $BvU$ changes each of the two squared $Q$ lengths by at least $B^2(v^2-d_0 v)$. For a fixed sufficiently small $c>0$, take $v=cr$. Both signs preserve the $P,Z$ constraints, since the enlarged edge lengths are bounded. The step is $O(B)$ by (7) and all other directions have fixed slack. If $v\ge d_0$, both signs are feasible. The score as a function of this single position is strictly convex along the segment, since the other points are not all on its supporting line. This contradicts global optimality. Thus $cr<d_0$. Projecting the force balance onto $U$ now gives
$$
   B(\lambda_{a,i-1}+\lambda_{a,i})d_0/2
                  =\Lambda\mu\,|\nabla_{I_i}\mathcal L_k\cdot U|
                  \le C B\mu\rho.
$$
Here we used the single-vertex derivative estimate and $B=O(1/N)$. This proves (5). $\square$

## 3. Fractional levels with actual force

Pass to limits in a fixed list, retaining all row, charge and weight limits. Use hats to denote limits. By (7), on a fractional entry $0<\widehat u_i(j)<1$ every incident edge of positive $\widehat\pi$ joins another entry at exactly its level. It is either a $P$ edge in the same column or a $Z$ edge across a low link. In both cases the orientation increases $j$ by one. In particular these edges do not go into the constant exterior.

For a fixed fractional level, form the graph on its entries using the edges of positive $\widehat\pi$. Include isolated vertices. On every connected component $H$ of the underlying undirected graph at level $b$ one has
$$
    2 b\sum_{(a,i)\in H}\widehat\gamma_a
     =\sum_{(a,i)\in H}\widehat\gamma_a
           \big(\widehat u_{i-1}(j)+\widehat u_{i+1}(j)\big).       \tag{8}
$$
Indeed sum (4), since $\epsilon+\mu\rho\to0$. If a vertex has positive right side in the limiting equation (4), a path of positive weights leads from it to a vertex with negative right side. Follow outgoing edges until there is no continuation, using the strict increase of $j$. The reverse assertion holds at negative vertices. Thus in either case there is a **different row** with positive limiting $Q$ force, and both rows have **all** their $Q$ edges in contact on sufficiently large grids of the subsequence. If a row of positive limiting charge has no nonzero such sources at its fractional entries, each consecutive run of fractional entries on it interpolates linearly between opposite endpoints zero and one. Indeed the second differences vanish at every internal entry of the run, and equal endpoints are impossible. Its fee is then rational, with a run of $d-1$ fractional entries contributing $1/d$ to the sum of squares in $2f+1$.

**Corollary 3.** Take the infinite family of [PellComparison §6](PellComparison.md) of sufficiently large fixed order, and then sufficiently large grids. At each closed optimizer and each balance of §1 there is a row with the following simultaneous properties, for some $b_0>0$ uniform at fixed seed:

* its finite fee has distance at least $b_0$ from the integers, and some internal entry belongs to $[b_0,1-b_0]$,
* **all** its $m+1$ physical $Q$ edges are contacts with loads at least $b_0$,
* at that internal entry some $P$ or $Z$ edge to an adjacent row has $s_E\le C\mu\rho$. At a self-stress this edge is in exact contact.

In particular on this family a nonintegral charge must occur on the actual loaded network. For almost all continuously attained losses in the sense of [LoadCuts (12)](LoadCuts.md), the last bound is $k^{-3/2+o(1)}$ in the $s_E$ units, or $k^{-7/2+o(1)}$ in enlarged lengths. This is a bound on a single gap, without a claim that a near contact is a contact.

**Proof.** The common coefficient satisfies the near-minimum hypothesis of [OppositeFlows (6)](OppositeFlows.md) by Theorem 1 and LoadCuts (1)–(2). Consequently $\sum_a\gamma_a\operatorname{dist}(f_a,\mathbb Z)>.00014$ eventually, with $f_a=f_a(u)$. The number of rows and all coefficients are bounded at fixed seed, so one row has both factors bounded below. A row of binary entries has integer fee, since the number of transitions between the endpoints is odd. By continuity, with a uniform Lipschitz bound on the finite lists, there is an entry as asserted. Apply (2) and (5), reducing $b_0$ as needed. The length estimate uses $B\asymp k^{-2}$, $\rho=1/\sqrt{k\log k}$ and the definition of $s_E$. $\square$

These conclusions require no hypothesis on the support of the ordinary maximizing angular faces. A balance with $\mu=0$ is only necessary at a genuine jump. We have not proved that it forces the loss to skip any value, or that such a balance occurs in this band.

### Checks

Run
~~~sh
python3 -B scripts/peak_paths/contact_rows.py
~~~
The script tests the reflected groups, the signed step perturbation, the normal displacement identity and the source summation. The passage from grid optimizers to force estimates is analytic.
