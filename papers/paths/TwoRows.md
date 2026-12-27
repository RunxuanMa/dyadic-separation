# No rigid crossing through two long passages of depth at most $\sqrt3$

This is a finite geometric obstruction for **arbitrary** packings. It applies even to a proposed jump of arbitrarily small size. All distances in the proof are in units of the minimum allowed separation.

**Theorem 1.** Take a square $[0,\ell]^2$ and any packing $X$ of mutual distances at least one. Suppose an interval $I\subset[0,\ell]$ of length at least $10^5$ satisfies
$$
    (x,y)\in X,\quad x\in I
          \quad\Longrightarrow\quad
              \min(y,\ell-y)\le \sqrt3.                      \tag{1}
$$
Then $X$ has no rigid core. In particular, if $X$ maximizes the distance sum, after scaling back to the unit square there is no genuine jump at $t=1/\ell$.

One may exchange the axes. There is no crystallinity or uniformity assumption on either passage. In (1) the value on the right is a bound on the distance of **centers** from a wall. It is essential to allow gaps between successive wall contacts. A rank count prevents the single contacts and wall supports from replacing the many double contacts that would be needed.

We use $\alpha=\sqrt3/2$ and $\omega=\pi/3$. Write $E(\theta)=(\cos\theta,\sin\theta)$. In computations local coordinates have tangential axis pointing right and second axis pointing **inwards** from the wall under study. Angles are measured from the first towards the second axis, independently of how the square is oriented on the page.

## 1. Reduction to a slowly rising chain

Suppose to the contrary there is a rigid core. This is a subset with zero cone of velocities satisfying the first-order inequalities on its contacts and walls. All geometric assertions until the last paragraph concern only these core sites. Use the contact drawing with the subdivided walls in [Directions §1](../square/Directions.md). Its bounded faces are strictly convex polygons in the sense that each angle is strictly less than $\pi$. At an interior site each gap between neighboring contact rays is strictly less than $\pi$. At a noncorner wall site both signs of the tangential component are needed among the neighbors, as well as an inward contact. Otherwise a single site has a feasible nonzero velocity.

The open rectangle over the middle half of $I$ and between depths $\sqrt3+1$ from the two walls lies in a single face. Indeed no edge of length one can enter it. A vertex or edge of that face bounding it towards either wall in the middle third of $I$ must stay within the depth bound (1) on that side. To see this, the boundary is a graph there by convexity, its edges are contacts or pieces of that wall, and both endpoints of each contact are in the strip. The long-wall-edge argument of Directions §1 applies to this face. At most one of the opposite walls has a face edge longer than one. Take the other side. Here all graph edges well inside $I$ are contacts, including any wall edge since its endpoints would be sites. The depth graph is convex, with strictly increasing slopes at the vertices. Every other core site near these edges on the same side has depth at most the value of the graph at its abscissa.

On the middle quarter of $I$ the slopes are bounded in magnitude by $24\sqrt3/|I|<.001$ by convexity, using the middle third. At most one edge has slope zero. After reflection if needed one can take more than $10^4$ consecutive whole contacts with angles positive and strictly increasing. Divide the increasing depths at the two levels $\alpha,1$ and discard any equalities. Thus there is a chain $B_0,\ldots,B_{800}$ in one of the three ranges $Y_i<\alpha$, $\alpha<Y_i<1$, $1<Y_i\le2\alpha$ with
$$
    B_i=(x_i,Y_i),\qquad B_{i+1}-B_i=E(\theta_i),\qquad
               0<\theta_0<\cdots<\theta_{799}<.001.               \tag{2}
$$

There is no need for a strict inequality in (1). Put $\lambda=\theta_{599}$ and $\epsilon=\min(.1,2\alpha-Y_{600})$. The last two hundred edges give
$$
                        \epsilon>50\lambda
$$
since $Y_{800}-Y_{600}\ge 200\sin\lambda$. We use only the first six hundred edges from now on, with buffers.

## 2. The second row and the contacts joining the rows

For $x_0\le x\le x_{600}$ list the other core sites between the graph and this wall as $A_j$ in order of increasing first coordinate. Each has depth at most $Y_{600}-\alpha$. Indeed a nearest $B_i$ in tangential coordinate is within $1/2$, hence at vertical distance at least $\alpha$. The other site must be on the wall side since the graph rises by less than $.001$ over that distance. Thus the $A$ sites lie in depth $[0,\alpha-\epsilon]$. Their horizontal separations are at least
$$
             \sqrt{1-(\alpha-\epsilon)^2}\ge1/2+\epsilon .
$$
Any contact within the $A$ row joins consecutive sites and makes angle in $[-\omega+\epsilon,\omega-\epsilon]$ when oriented right, by the derivative of arcsine. In the rest of this section use the interior portion from $x_{20}$ to $x_{580}$, so all local tests have room. Sites on the other side of the face are too far to be neighbors. Nonconsecutive $B$ sites cannot touch.

Call a contact from $A_j$ to $B_i$ a **rung**, and denote its angle by $\beta$. Each $B_i$ needs at least one rung since its two chain contacts alone cannot block it. The separation from the two neighboring $B$ sites implies
$$
                 \omega+\theta_{i-1}\le\beta\le2\omega+\theta_i . \tag{3}
$$
Indeed any two contact rays from a site have angular distance at least $\omega$. At $B_i$ apply this on the side of the two chain rays towards the wall. In particular the rung has horizontal projection of magnitude at most $1/2+\lambda$.

Every $A_j$ off the wall must have both neighboring $A$ contacts. If the left one is missing, for instance, all rays lie between $-\omega+\epsilon$ and $2\omega+\lambda$, an interval shorter than $\pi$. If the right one is missing use the bounds $\omega$ from below and $\pi+\omega-\epsilon$ from above. The same two contacts are required for a wall site with no rung by tangential blocking. An $A$ site off the wall must have a rung, since two contact rays do not suffice.

### Wall sites with rungs

We show they do not occur in the interior of our chain. For $Y_i>1$ this follows from depth. For $Y_i<\alpha$ the wall itself is excluded between consecutive $B_i,B_{i+1}$ by their horizontal spacing. It remains to treat $\alpha<Y_i<1$.

In this case the open horizontal slot $(x_i,x_{i+1})$ contains at most one $A$. There is no $A$ exactly over an endpoint since $Y_i<1$. At depth $a$ an $A$ site in the slot must be horizontally separated from either endpoint by at least $\sqrt{2a-a^2}\ge a$. If two sites of depths $a,b$ were present, their horizontal difference would be strictly less than $1-a-b$, whereas separation requires at least $\sqrt{1-(a-b)^2}\ge1-a-b$. An $A$ contact cannot skip a slot. Across the slot its horizontal span would be at least
$$
   \cos\theta_i+\sqrt{1-Y_i^2}+\sqrt{1-Y_{i+1}^2}>1
$$
since $1-Y_i>\sin\theta_i$. By (3), rungs to $B_i$ can come only from the two slots adjacent to it.

A wall site in slot $i$ cannot touch both $B_i$ and $B_{i+1}$. The equilateral apex towards the wall has depth
$$
                  Y_i+\tfrac12\sin\theta_i-\alpha\cos\theta_i>0.
$$
If it touches only $B_{i+1}$ among the $B$ sites, it must have an $A$ contact to the left. That site in slot $i-1$ must touch $B_i$. The two rungs, the $A$ contact and the $B$ contact form a rhombus, and so the $A$ contact rises by $\sin\theta_i$ to a point of depth zero, which is impossible. Here and below the four unit sides give a simple rhombus since contacts do not cross and the rows are separated.

If the wall site touches $B_i$ it must have an $A$ contact to the right. Its neighbor in slot $i+1$ must touch $B_{i+1}$. By the rhombus the latter rung has the same angle as the first, strictly less than $2\omega$ since $Y_i>\alpha$ and the rung points left towards $B_i$. The neighbor has positive depth $\sin\theta_i$. It cannot touch $B_{i+2}$, since that would make its first rung angle $2\omega+\theta_{i+1}$. Thus the required next $A$ contact goes to a site in slot $i+2$ touching $B_{i+2}$. The next rhombus requires angle $\theta_{i+1}$ on the $A$ row after angle $\theta_i$. At the positive-depth middle site the gap through the wall side would exceed $\pi$ because all rungs point towards the $B$ row. This is impossible.

## 3. Counting constraints

Select $B_{200},\ldots,B_{400}$, and all the $A$ sites with abscissas in $[x_{200},x_{400}]$. Let the two numbers be $N=201$ and $m$. Write $D$ for the number of selected $A$ sites with **two** rungs. More than two are impossible by (3) and the tangential spacing of the $B$ sites. Each double contact is to consecutive $B$ sites and both are selected. Indeed the horizontal projection of any rung is at most $1/2+\lambda$, less than the spacing of consecutive $B$ abscissas.

Freeze all unselected vertices. The constraints involving the selected ones have rank $2(N+m)$ in their velocity coordinates. Otherwise a nonzero kernel vector extended by zero would respect all the active inequalities on the core. An upper bound for the number of rows is obtained as follows.

* The contacts within each row including those at the two cuts number at most $N+1$ and $m+1$, respectively.
* The selected $B$ vertices do not touch the wall. All wall constraints at selected $A$ vertices and all rungs incident to those vertices together number at most $m+D$ by §2.
* A rung from a selected $B$ to an unselected $A$ is possible only at the two endpoint $B$ sites. At most four such rungs need to be counted, by the separation and projection bounds of §2.

It follows that
$$
          2(N+m)\le N+1+m+1+m+D+4,\qquad D\ge N-6.              \tag{4}
$$

## 4. Two consecutive apices

Only the equilateral apex on the wall side of $B_iB_{i+1}$ can have rungs to both these vertices. Thus (4) forces two consecutive such apices. For consecutive indices $i,i+1$ their difference is
$$
 \tfrac12(E(\theta_i)+E(\theta_{i+1}))
          -\alpha J(E(\theta_{i+1})-E(\theta_i)),
$$
where $J$ is rotation by $\pi/2$. It has length
$$
       \cos b+2\alpha\sin b,\qquad b=(\theta_{i+1}-\theta_i)/2 .
$$
This is **strictly larger than one** by (2), and smaller than $1+2\epsilon$ because $0<b<\lambda/2$. Hence no third $A$ site can lie between these two in horizontal order, by the lower spacing $1/2+\epsilon$ in §2. They are nonwall sites by the exclusion of wall rungs. Each must touch its adjacent $A$ site in this direction, contrary to the strict length inequality.

This proves the geometric assertion of Theorem 1. By the rigid-core criterion of [Paper II](../polytopes/SeparationPolytopes.pdf), absence of a rigid core places the entire tuple in the closure of the strictly feasible configurations, which proves the optimal-value assertion. $\square$

## 5. What the obstruction tests

In unit-square coordinates a jump needs, in **every** maximizing tuple and **every** rigid core of that tuple, a point of depth greater than $\sqrt3\,t$ from both horizontal walls in each vertical strip of width $10^5t$, and the rotated condition as well. Indeed the proof applies with the core alone as the input. The length $10^5$ was chosen to give ample buffers, with no claim of sharpness. The theorem concerns a finite number of layers. The potential bound of [MidpointTransition](../square/MidpointTransition.md) by itself has an uncertainty of order $\log n$ layers at the first connection. Thus this test does not assert a new interval of global continuity in terms of $n$ alone.
