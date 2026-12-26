# Independent movable disks at the radii of the strict maxima

Import `Jammed.MovableBand`. The declarations below are in `Jammed.Plane.Movable`. The two main theorems use the unconditional expanded construction from `Jammed.Linear`.

## Statements

Write $\kappa=\pi/(4L^2)$ and $I=[A,B]$ with $(39/2)\kappa<A<B<30\kappa$.
For all sufficiently large integers $n$, `band` gives a finite set of at least $cn$ distinct interior physical radii. Their fractions $n\pi\rho^2$ lie in $I$ and form a $C/n$-net of $I$. Both conclusions below hold for every one of these same radii.

* `Rich` gives at least $\exp(cn)$ inequivalent fully jammed packings of $n$ disks.
* `RichFree` gives a positive integer $t\ge cn$, a list of $t$ sites $z_i$ and at least $\exp(cn)$ pairwise inequivalent fully jammed cores of $n-t$ disks. The sites are common to the cores. For any core $X$, every simultaneous choice of $y_i$ with $\lVert y_i-z_i\rVert_2<\rho$ gives a packing of exactly $n$ disks of radius $\rho$ in the unit square. It is a weak local maximum and fails to be a strict local maximum. The $t$ added disks have no contacts.

Here $c,C>0$ depend only on $I$. The corollary `many_radii` omits the density restriction. Finite sets remove labels, and inequivalence of the jammed cores uses the eight square symmetries. The formal multiplicity count in `RichFree` is for cores. It does not assert a separate cardinality theorem for the quotient of all continuously varying maximizers.

## Proof and module guide

* `MovableSlack` keeps the grid of the strict theorem. Put $g=\sqrt{1/30}$, $u=\sqrt{\kappa/B}$, $v=\sqrt{\kappa/A}$, $\varepsilon=\min\{g,(u-g)/2,(2-39v^2)/72\}$ and $\ell=g+(u-g-\varepsilon)/2$. With $a\le6$ four-site and $b$ seven-site fillings in $M$ cavities, the estimates are
  $$
  b\ge \frac{2-39v^2-36\varepsilon}{28}n,\qquad
  M-a-b\ge\frac{30\ell^2-1}{7}n.
  $$
  Both coefficients are positive. Take $t=\min\{b,M-a-b\}$. The common constant $c$ is the minimum of these coefficients, $(v-u)\varepsilon/16$ and $(\log 2)/120$.
* `MovableSites` replaces $t$ wheels by locked hollow sixes, reserving $t$ empty cavities for the removed hubs. The exact filling count restores $n$ after reinserting the hubs. In construction coordinates the squared contact distance is $8$. Each reserved site has squared distance at least $20$ from the core, and different sites have squared distance greater than $72$. The affine map scales squared distances by $\rho^2/2$. Four rim points certify physical wall distances at least $2\rho$.
* `MovableSpace` proves that these bounds allow the full product of open Euclidean disks, using $\lVert a-c\rVert^2\le 2(\lVert a-b\rVert^2+\lVert b-c\rVert^2)$. `Clear` records strict separation from the walls, the core and each other.
* `MovableMaximum` restricts any putative nearby improvement to the core by a continuous coordinate projection. At a strict maximum with $\rho<1/2$, every disk has a disk contact, since otherwise a nonzero horizontal velocity would satisfy the contact inequalities. Thus a contact-free added disk precludes strictness. The structure `Family` combines all the assertions for a single core and its independent choices.
* `MovableBuild` varies the binary scaffold choices. Uniqueness of grafting and injectivity of normalization preserve distinct finite sets. Removing square symmetries costs a factor of at most eight.
* `MovableBand` applies both constructions on a single grid of physical radii, with the same density error as the strict theorem.
