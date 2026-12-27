# No rigid passage at a depth strictly beyond the third row

**Theorem 1.** There are absolute constants $\epsilon_*>0$ and $L_*<\infty$ with the following property. In a packing of separation at least one in $[0,\ell]^2$, if the portion in some vertical strip of width $L_*$ has all its sites at depths
$$
                     \min(y,\ell-y)\le \sqrt3+\epsilon_*,
$$
there is no rigid core. One may interchange the axes.

Thus at a genuine jump every maximizing configuration must go deeper than $(\sqrt3+\epsilon_*)t$ from the two horizontal walls in **every** vertical strip of width $L_*t$, and likewise after rotation. In fact each rigid core must do so. The constants are existential. The theorem applies irrespective of the size of a putative jump. It gives a necessary geometric condition and does not locate the depth of the optimizers as a function of $n,t$.

We use [TwoRows](TwoRows.md), [WallPins](WallPins.md) and [WallChains](WallChains.md). The last note bounds the lengths of contact chains near the wall. The problem here is that a sequence of short chains could use the next row to cross all their gaps. We count the extra constraints from wall sites with two supports and show that all but one type can be paired with missing constraints. Equality then forces local patterns at the gaps that are incompatible with the strict turn on the other side of the passage.

## 1. Three lists

Suppose the theorem fails, with widths tending to infinity and $\epsilon\downarrow0$ in place of $\epsilon_*$. Work only with the sites of a rigid core. Use the reduction of WallPins §1, up to and including (2) there. In coordinates of depth increasing inwards from the chosen wall, write
$$
 B_i=(x_i,Y_i),\quad B_{i+1}-B_i=E(\theta_i),\quad
 0<\theta_i<\theta_{i+1},\qquad
 s<Y_i\le s+\epsilon,\quad s=\sqrt3.
$$
Here $E(v)=(\cos v,\sin v)$, $\alpha=s/2$, $\omega=\pi/3$. Use the same local limit along this face, keeping all contact and wall data and the sides of all comparisons used below. Thus $B_i\to(i,s)$. We use a contact only if it occurs on the finite packings. Strict inequalities at small angles are always tested on those packings.

All remaining sites between the face and the wall have depth at most $\alpha+\epsilon$. They split into the lists
$$
 C:\ 0\le y\le10\epsilon,\qquad A:\ s-1\le y\le\alpha+\epsilon .
$$
Indeed a site above $10\epsilon$ with no $B$ contact needs at least three contacts in the two lower rows combined. A contact skipping another site is necessary, and the skipped-edge argument of WallPins §1 gives depth at least $\alpha-2\epsilon$. The two displayed ranges are disjoint for small $\epsilon$. Contacts within a list are between successive sites. A $C$ site off the wall needs **both** neighboring $C$ contacts since with just one the remaining rays to $A$ would all fit with it in a closed semicircle. Thus a gap between successive $C$ sites, meaning a missing contact even if the limiting length is one, has both ends on the wall. A $C$ site has at most two contacts to $A$, one on each side in abscissa. In fact the absolute horizontal projections tend into $[1/2,\sqrt{1-(s-1)^2}]$ and distinct $A$ sites are separated horizontally by more than $.98$.

Here are the facts of WallPins §2 used below. Its proof uses only the geometry next to $B$, the required support at each $B$ and the downward rays from $A$ to $C$, so it still applies with these $C$ sites. Each $A$ is either in slot $i$, meaning its limit is $(i+1/2,\alpha)$, or over a vertex at strictly smaller limiting depth. The latter excludes the two adjacent slots. An $A$ site is active if it touches $B$. An inactive site is in a slot, touches its two $A$ neighbors, and these neighbors are active in the adjacent slots, touching $B_i,B_{i+1}$ respectively.

An active run is a maximal string of active sites joined by successive $AA$ contacts. A run over vertices has no double $B$ contact. In slot $i$ write $L$ for a contact to $B_i$, $R$ for one to $B_{i+1}$, and $D$ for both. The formulas are
$$
 A_i=B_i+E(\lambda_i-\omega)\quad(L),\qquad
 A_i=B_{i+1}-E(\omega+\nu_i)\quad(R),\qquad
                    \lambda_i\le\theta_i\le\nu_i .
$$
At $D$ both offsets equal $\theta_i$ and the depth is strictly greater than $\alpha$. A slot run consists of $R$-only sites, possibly one $D$, then $L$-only sites, allowing empty parts. Depths increase strictly along active runs. Consecutive sites with the same letter are translates of the corresponding $B$ sites, counting $D$ as both letters. A run ending in $R$-only or starting in $L$-only therefore lacks a $D$. Finally, at an inactive site the two neighbors cannot both be $D$ since $|D_{i+1}-D_{i-1}|>2$ by WallChains §2.

## 2. Pairing wall sites with runs

Call a wall site of $C$ double if it has two $A$ contacts. Call an $A$ site low if its depth is strictly less than $\alpha$, even if the difference tends to zero. Split the doubles into three classes.

* In $W_-$ the left contact goes to a low site.
* In $W_+$ only the right contact goes to a low site.
* In $W_0$ neither does.

The classes will also denote their counts. Each $W_-$ is the right end of a gap, since a low left ray would make angle less than $\omega$ with a $C$ contact to the left, even to a raised site. Likewise a $W_+$ starts a gap.

**Pairing claim.** Each $W_0$ and $W_+$ can be assigned its own active run without $D$. The possible assignments use the following ends of runs.

1. For $W_0$, the left contact goes to the last site of a run, $R$-only at depth $\alpha$.
2. For $W_+$ with active right neighbor in $A$, that neighbor starts a run, $L$-only.
3. For $W_+$ with inactive right neighbor in $A$, use either the preceding run if it ends in $R$-only, or the following run if it starts in $L$-only. At least one choice exists. In the first choice the last site has depth strictly greater than $\alpha$.

To prove the claim, for $W_0$ the two depths have to be exactly $\alpha$ by the angle at the wall site. The sites are at horizontal offsets $\pm1/2$ and touch. As in WallChains §1, $B_i$ above their joint slot boundary has to touch the left one. Touching the right one would place $B_{i-1}$ at distance less than one from the left one. The left site cannot be $D$ and the horizontal $AA$ contact cannot be within an active run.

In $W_+$ the left site has limiting depth $\alpha$, in slot $i-1$ say. The wall site has limiting abscissa $i$. The low right site must be in slot $i$. Indeed, if its limit had depth $\sin v<\alpha$, $0<v<\omega$, its limiting position would be $(i+\cos v,\sin v)$. The squared distance to the nearest $B$ site there would be
$$
               (1-\cos v)^2+(s-\sin v)^2=5-4\cos(v-\omega)>1 ,
$$
impossible for an active site, and inactives have limiting depth $\alpha$.

Write $g(y)=\sqrt{1-y^2}$ and
$$
       h_i=x_i+1/2-g(Y_i-\alpha),\qquad
       l_i=x_i-1/2+g(Y_i-\alpha).
$$
Then $h_i>x_i>l_i$, with
$$
           h_{i+1}>h_i+1,\qquad l_i+1-l_{i+1}\ge s\sin\theta_i .       \tag{1}
$$
This uses $-g'\ge s$ above $\alpha$. If the low right site had an $R$ contact and depth $v$, the wall abscissa would satisfy
$$
 z=x_{i+1}-g(Y_{i+1}-v)-g(v)>h_{i+1}-1>h_i .
$$
Here $g(v)+g(Y-v)$ increases up to $Y/2$, and $v<\alpha<Y/2$. In this case the left site must be active to support $B_i$, since the low site cannot be $D$. With left-site depth $w\ge\alpha$, its $R$ contact gives $z=x_i+g(w)-g(Y_i-w)\le h_i$, and its $L$ contact gives $z=x_{i-1}+g(w)+g(Y_{i-1}-w)<x_{i-1}+1<h_i$. Both are impossible. Thus an active low right site is $L$-only. It starts a run since the previous site is higher.

For an inactive low right site the two runs on its sides have the stated letters at their adjacent ends, with at most one $D$ there. Its left neighbor touches it and the wall site. If the low depth is $\sin(\omega-u)$, $u>0$, the equilateral triangle makes the left depth $\sin(\omega+u)>\alpha$. This proves the list.

These assignments never clash, even when either choice in item 3 is made freely. A run cannot start $L$-only and end $R$-only. At an $R$-only end the two possible uses have distinct depths and are each unique. At an $L$-only start, item 2 requires the preceding $A$ to have depth at least $\alpha$, and item 3 requires it to be low. Each use is unique since an $A$ has at most one $C$ contact on the left. This proves the claim.

## 3. What is forced at every gap

On any finite interval of the limiting line write $N,m,c$ for the counts of $B,A,C$, $G$ for the number of gaps and $u_C$ for the number of $C$ sites off the wall. Let $U$ count active runs without $D$, and put
$$
 M=\sum_{\text{wall }C}(1-r_A)^++\sum_{\text{other } C}(2-r_A)
$$
where $r_A$ counts contacts to $A$. Counts on truncated runs or across the two cuts allow uniformly bounded end errors. By WallChains §2, $AA$ and $AB$ contribute together $2m-U+O(1)$ contacts. In detail, with $e_A$ edges in $A$ and $v$ inactive sites, there are $m-e_A+v+O(1)$ active runs, and $m-v+\#D+O(1)$ contacts to $B$. Also $AC$ contributes $c+u_C+W_-+W_++W_0-M$. Freezing all other vertices, the rank required for a rigid core gives
$$
 2(N+m+c)\le N+2m-U+c-G+c-u_C+
                   c+u_C+W_-+W_++W_0-M+O(1).
$$
Consequently
$$
      (U-W_+-W_0)+M+(N-c)+(G-W_-)\le O(1).                     \tag{2}
$$
Each term is bounded below up to end errors. This follows from §2, from nonnegativity, from limiting horizontal spacing at least one in $C$, and from the gap on the left of each $W_-$.

In particular the $C$ sites extend in both directions, with bounded spacings. The sum of their limiting horizontal spacings in excess of one is bounded by $N-c+O(1)$ on each interval, hence finite on the whole line. There are only boundedly many unassigned runs, missed incidences in $M$, and gaps without a $W_-$ at the right. Fix the choices in the pairing. A run adjacent to an inactive $W_+$ as in item 3 cannot be taken by anyone else if it is eligible, even if the other choice is made.

Pass to a further local limit far along the line. More explicitly, recenter on $B$ vertices going to the right, keep successively larger finite windows past the exceptional sites and ends, and take the corresponding finite packings sufficiently far along the original subsequence. The limiting $C$ spacings now all equal one. Keep the finite contact and comparison data on each fixed window along a diagonal subsequence. Apply §§1–3, through (2), afresh to this new limit, including the pairing. This avoids relying on a limiting slot classification being unchanged by recentering. Move to a right tail past all the exceptional sites, the finite unassigned runs and their endpoints, and any finite ends of infinite runs. On this tail we have the following facts.

* Every interior $C$ has two $A$ contacts, every wall $C$ at least one. Every gap ends at a $W_-$.
* Each active run starting or ending on the tail either has a $D$ or is assigned as in §2. In particular an $L$-only start or $R$-only end forces an assignment at that end.
* Gaps occur at bounded intervals by WallChains, which applies to the selected side of the face.

Every $A$ now has limiting depth $\alpha$ since it is within limiting horizontal distance $1/2$ of a $C$. Thus there are only slot sites and the $C$ sites are aligned at the integers, by the existence of $AC$ contacts. Write $C_i=(z_i,c_i)$ with $z_i\to i$. At each gap $C_i,C_{i+1}$ both sites are on the wall and need tangential support towards the gap. This requires the **same** site $A_i$. It has depth $\sin(\omega-u)$ for $u>0$ tending to zero, with the wall abscissas at horizontal offsets $\pm\cos(\omega-u)$. Call it the gap site. Conversely a low site can only be a gap site, since on a $CC$ contact the horizontal distance to the nearer endpoint is at most $1/2$. The right end of the gap is double, so $A_{i+1}$ exists and touches $C_{i+1}$.

We now exclude each possibility for the gap site. All exact comparisons below refer to the finite packings on this last subsequence.

## 4. A gap site cannot have a left contact to $B$

We first give a comparison for a wall $C_i$ touching $A_{i-1}$ of depth $w\ge\alpha$. If $A_{i-1}$ is active then
$$
                              z_i> l_i.                         \tag{3}
$$
For an $R$ contact one has $w=Y_i-\sin(\omega+\nu_{i-1})<Y_i-\alpha$, so
$z_i=x_i+g(w)-g(Y_i-w)>l_i$. For an $L$ contact write $Y=Y_{i-1}$. On $[\alpha,Y-\alpha]$ concavity gives $g(w)+g(Y-w)\ge1/2+g(Y-\alpha)$. If $w>Y-\alpha$ its excess is at most $\theta_{i-1}$ by $\lambda_{i-1}\le\theta_{i-1}$, and the derivative of this sum is $o(1)$ throughout that extension. Thus $z_i\ge l_{i-1}+1-o(\theta_{i-1})>l_i$ by (1).

Suppose $A_i$ over a gap has an $L$ contact. It is $L$-only, with $\lambda_i<0$. It starts an active run since a contact from the preceding $A$ would have incoming angle at most $-u$ by separation from $C_i$. Item 3 of the pairing cannot assign this start since an inactive low preceding site in that item would have a higher right neighbor by the same angular bound at its own gap. Thus item 2 applies. In particular $A_{i-1}$ touches $C_i$ at depth at least $\alpha$. With $v=\sin(\omega-u)$,
$$
                     z_i=x_i+g(Y_i-v)-g(v)<l_i .
$$
By (3), $A_{i-1}$ must be inactive.

Now $A_{i-1}$ touches $A_i$ as well as $C_i$, so it has depth $\sin(\omega+u)$ and the angle to $A_i$ is $-u$. Its incoming $AA$ angle $\psi$ is strictly less than $-u$ by single-site blocking, since it has no upward contacts to $B$. The site $A_{i-2}$ touches $B_{i-1}$ with an $R$ contact of offset $\nu>0$. We obtain
$$
 \begin{aligned}
 Y_{i-1}&=\sin(\omega+u)-\sin\psi+\sin(\omega+\nu),\\
 Y_i&=\sin(\omega-u)+\sin(\omega-\lambda_i).
 \end{aligned}
$$
Since $Y_i>Y_{i-1}$, $-\lambda_i$ is bounded below by a positive constant times $u+|\psi|+\nu$ for small angles. But the horizontal components give
$$
      \cos(\omega+\nu)+\cos(\omega-\lambda_i)
                    =\cos\psi+\cos u-\cos\theta_{i-1}.
$$
The left side is at most $1-.8(\nu-\lambda_i)$, the right side at least $1-(\psi^2+u^2)/2$. This is impossible.

## 5. A gap site cannot have a right contact to $B$

Suppose $A_i$ is $R$-only. Again it starts its active run. If the run ends there, that end cannot be assigned, since an $R$-only end used in §2 has depth at least $\alpha$. Hence there is an active $AA$ successor $A_{i+1}$. Both sites touch $C_{i+1}$, so
$$
             A_{i+1}-C_{i+1}=E(\omega+u),\qquad
             A_{i+1}-A_i=E(u).
$$
This successor cannot be $D$. If it were, the rhombus would give $u=\theta_{i+1}=\nu_i$ and $Y_{i+1}=\sin(\omega-u)+\sin(\omega+u)<s$.

The run cannot end at this successor either. An $L$-only successor would leave a run with no $D$, starting $R$ and ending $L$, so it could have no assignment. This is excluded on the chosen tail. An $R$-only end above $\alpha$ would have to be used by item 3, with $A_{i+1}$ touching the wall site $C_{i+2}$ on its right. But it already touches $C_{i+1}$ and has depth greater than $\alpha$.

If $A_{i+1}$ is $L$-only and the run continues, it will have no $D$ and cannot be assigned at either end. Thus $A_{i+1}$ is $R$-only and $A_{i+2}$ has an $R$ contact as well. Indeed any change to $L$-only before a $D$ gives the same unassigned run. By the rhombi the edge angle to $A_{i+2}$ is $\psi=\theta_{i+2}>\theta_{i+1}=u$.

There cannot be a gap to $C_{i+2}$ since $A_{i+1}$ is too high. If $C_{i+2}$ is off the wall, it has to touch both $A_{i+1}$ and $A_{i+2}$. The two triangles on the $C$ edge and the $A$ edge respectively would give
$$
               A_{i+1}-C_{i+2}=E(2\omega+u)=E(2\omega+\psi),
$$
impossible. If $C_{i+2}$ is on the wall it is one horizontal unit from $C_{i+1}$. Neither site can touch it. The first is too high for both wall sites, and for the second the vector from $C_{i+2}$ is
$$
                        E(\omega+u)+E(\psi)-E(0),
$$
of length strictly greater than one since $E(\omega+u)\cdot(E(\psi)-E(0))>0$ for small positive $\psi$. This contradicts the required wall support.

## 6. An inactive gap site is impossible

At an inactive gap site $A_i$ both $AA$ contacts occur. The neighboring sites have $R$ and $L$ contacts respectively. The previous site has depth at least $\sin(\omega+u)$ by separation from $C_i$, and the next has depth exactly $\sin(\omega+u)$ by contact to $C_{i+1}$. Thus
$$
 Y_i\ \ge\ \sin(\omega+u)+\sin(\omega+\nu_{i-1})
     \ >\ \sin(\omega+u)+\alpha,\qquad
 Y_{i+1}=\sin(\omega+u)+\sin(\omega-\lambda_{i+1}).
$$
It follows that $\lambda_{i+1}<0$. The $L$-only start at $A_{i+1}$ can be assigned only by item 3 at $A_i$. Hence $C_i$ is in $W_+$, the preceding site $A_{i-1}$ touches $C_i$ and has depth $\sin(\omega+u)$. Its $R$ contact must be part of a $D$, since otherwise it is another eligible run at the same inactive site and one of the two runs is unassigned.

In general any inactive site that is not over a gap has depth exactly $\alpha$ and is the right contact at a $W_0$. Indeed at least one of its two neighboring ends lacks a $D$. An $L$-only start following it cannot be assigned by item 2 since §4 excluded active low sites with an $L$ contact, or by item 3 since the inactive site is not low. Thus the preceding end is $R$-only. It can be used only by item 1. At that wall site the contact on its right has to go to the inactive site in the next slot.

Return to $D_{i-1}=A_{i-1}$ just obtained. It has depth above $\alpha$, so $C_{i-1}$ touches $C_i$. There are two cases.

**If $C_{i-1}$ is interior**, it touches both $A_{i-2}$ and $A_{i-1}$. The latter is the upper apex on $C_{i-1}C_i$, whose angle is $-u$. Thus $c_{i-1}=\sin u$. The preceding $CC$ edge has angle $\phi\le u$ since $c_{i-2}\ge0$. Write $A_{i-2}-C_{i-1}=E(2\omega+\beta)$, where $\beta\le\phi$ by separation from $C_{i-2}$. Hence the depth of $A_{i-2}$ satisfies
$$
          v_{i-2}\ge \sin u+\sin(\omega-u)=\sin(\omega+u)=v_{i-1}.
$$
It is active by the preceding paragraph, and cannot touch $A_{i-1}$ because depths on active runs increase strictly. It ends a run. An $R$-only end here could not be assigned, since it is above $\alpha$ and the next site is active. It therefore has an $L$ contact. But then
$$
     Y_{i-2}=v_{i-2}+\sin(\omega-\lambda_{i-2})
      >v_{i-1}+\sin(\omega-\theta_{i-1})=Y_{i-1},
$$
a contradiction.

**If $C_{i-1}$ is on the wall**, $z_{i-1}=z_i-1$. With $v=v_{i-1}$ and $Y=Y_{i-1}$ we have $Y-v=\sin(\omega-\theta_{i-1})<\alpha$, so strict concavity gives
$$
              z_{i-1}=x_{i-1}+g(Y-v)+g(v)-1 < l_{i-1}.
$$
This wall site cannot touch $A_{i-1}$ since that site already touches $C_i$ at depth above $\alpha$. It must touch $A_{i-2}$. The latter cannot be low, since the preceding gap would require $C_{i-1}$ to be double. By (3) it must be inactive. It is then the right contact of a $W_0$ at $C_{i-2}$. The two horizontal half-unit offsets from this site of depth $\alpha$ give
$$
                z_{i-1}=z_{i-2}+1=h_{i-2}+1>l_{i-1},
$$
where the middle equality uses the $R$ contact of item 1. This is the last contradiction.

All gaps sufficiently far along the line have been excluded, contrary to WallChains. This proves Theorem 1. The assertion on jumps follows by the rigid-core criterion of Paper II, since a configuration without such a core is in the closure of configurations of strictly larger separation. $\square$
