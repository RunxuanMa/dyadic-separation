import Jammed.AngularFaces

/-! # Exact cancellation at all shared sides of the eight regions

The two residual boundary expressions depend only on the velocity
data and the length of the transverse band. No empty or filled rim
orientation occurs in them.
-/

noncomputable section
namespace Jammed.Plane.Angular.Frame

def edgeFlow (v : Line) (k : ℕ) := flux (v k) (v (next k)) (dir k)

private theorem perimeter_eq (v : Line) :
    perimeter v = edgeFlow v 0 + edgeFlow v 1 + edgeFlow v 2 + edgeFlow v 3 +
      edgeFlow v 4 + edgeFlow v 5 + edgeFlow v 6 + edgeFlow v 7 +
      edgeFlow v 8 + edgeFlow v 9 + edgeFlow v 10 + edgeFlow v 11 := by
  change 0 + edgeFlow v 0 + edgeFlow v 1 + edgeFlow v 2 + edgeFlow v 3 +
      edgeFlow v 4 + edgeFlow v 5 + edgeFlow v 6 + edgeFlow v 7 +
      edgeFlow v 8 + edgeFlow v 9 + edgeFlow v 10 + edgeFlow v 11 = _
  rw [zero_add]

private theorem trail_one (v : Line) (d : Pt) : trail 1 v d = flux (v 0) (v 1) d := by
  change 0 + flux (v 0) (v 1) d = _
  rw [zero_add]

private theorem edge0 (v : Line) :
    flux (v 1) (v 0) (under) = -edgeFlow v 0 := by
  rw [show under = -dir 0 by
    apply Prod.ext <;> norm_num [under, dir, neg_div], flux_reverse]
  rfl

private theorem edge1 (v : Line) :
    flux (v 1) (v 2) (west) = edgeFlow v 1 := by
  rw [show west = dir 1 by
    apply Prod.ext <;> norm_num [west, dir, neg_div]]
  rfl

private theorem edge2 (v : Line) :
    flux (v 3) (v 2) (ex) = -edgeFlow v 2 := by
  rw [show ex = -dir 2 by
    apply Prod.ext <;> norm_num [ex, dir, neg_div], flux_reverse]
  rfl

private theorem edge3 (v : Line) :
    flux (v 4) (v 3) (east) = -edgeFlow v 3 := by
  rw [show east = -dir 3 by
    apply Prod.ext <;> norm_num [east, dir, neg_div], flux_reverse]
  rfl

private theorem edge4 (v : Line) :
    flux (v 4) (v 5) (under-ex) = edgeFlow v 4 := by
  rw [show under-ex = dir 4 by
    apply Prod.ext <;> norm_num [under, ex, dir, neg_div]]
  rfl

private theorem edge5 (v : Line) :
    flux (v 6) (v 5) (ey) = -edgeFlow v 5 := by
  rw [show ey = -dir 5 by
    apply Prod.ext <;> norm_num [ey, dir, neg_div], flux_reverse]
  rfl

private theorem edge6 (v : Line) :
    flux (v 7) (v 6) (above-ex) = -edgeFlow v 6 := by
  rw [show above-ex = -dir 6 by
    apply Prod.ext <;> norm_num [above, ex, dir, neg_div], flux_reverse]
  rfl

private theorem edge7 (v : Line) :
    flux (v 7) (v 8) (east-ey) = edgeFlow v 7 := by
  rw [show east-ey = dir 7 by
    apply Prod.ext <;> norm_num [east, ey, dir, neg_div]]
  rfl

private theorem edge8 (v : Line) :
    flux (v 8) (v 9) (ex) = edgeFlow v 8 := by
  rw [show ex = dir 8 by
    apply Prod.ext <;> norm_num [ex, dir, neg_div]]
  rfl

private theorem edge9 (v : Line) :
    flux (v 10) (v 9) (west-ey) = -edgeFlow v 9 := by
  rw [show west-ey = -dir 9 by
    apply Prod.ext <;> norm_num [west, ey, dir, neg_div], flux_reverse]
  rfl

private theorem edge10 (v : Line) :
    flux (v 10) (v 11) (above) = edgeFlow v 10 := by
  rw [show above = dir 10 by
    apply Prod.ext <;> norm_num [above, dir, neg_div]]
  rfl

private theorem edge11 (v : Line) :
    flux (v 11) (v 0) (ey) = edgeFlow v 11 := by
  rw [show ey = dir 11 by
    apply Prod.ext <;> norm_num [ey, dir, neg_div]]
  rfl

def sideX (f : Frame) (s : Gaps) (i j : ℤ) :=
  -trail (s j) (f.bandY i j 0) ey +
    edgeFlow (f.rim i j) 3 + edgeFlow (f.rim i j) 4 + edgeFlow (f.rim i j) 5 +
    edgeFlow (f.rim i j) 6 + edgeFlow (f.rim i j) 7

def sideY (f : Frame) (s : Gaps) (i j : ℤ) :=
  trail (s i) (fun a => f.bandX i j a 0) ex +
    edgeFlow (f.rim i j) 8 + edgeFlow (f.rim i j) 9 + edgeFlow (f.rim i j) 10 +
    edgeFlow (f.rim (i+1) j) 6 + edgeFlow (f.rim (i+1) j) 7

theorem Joined.divergence {f : Frame} {s : Gaps} (h : f.Joined s) (i j : ℤ) :
    f.area s i j = f.sideX s i j - f.sideX s (i+1) j +
      (f.sideY s i j - f.sideY s i (j+1)) := by
  simp only [area, rectangle, stripFlux, trail_one, h.p00, h.p01, h.p10, h.p11,
    h.x00, h.x01, h.x10, h.x11, h.y00, h.y01, h.y10, h.y11]
  rw [perimeter_eq, edge0, edge1, edge2, edge3, edge4, edge5, edge6, edge7, edge8,
    edge9, edge10, edge11]
  unfold sideX sideY
  ring

end Jammed.Plane.Angular.Frame
