import Jammed.TileSides

/-! # Four diagonal projections at a full cell surrounded by open cells

Each identity is a combination of just five bars. The last summand
accounts for the relation √3² = 3 when expanding the coefficients.
-/

noncomputable section
namespace Jammed.Plane

def plus (p q : Pt) := (p.1 + q.1) + (p.2 + q.2)
def minus (p q : Pt) := (p.1 + q.1) - (p.2 + q.2)

set_option maxHeartbeats 650000 in
theorem link_right {v : Field} (h : Bar bare v) (hp : v 6 = 0) :
    plus (v 8) (v 10) = 0 := by
  have h1 := h.linked (i := 8) (j := 9) (by decide +kernel)
  have h2 := h.linked (i := 10) (j := 9) (by decide +kernel)
  have h3 := h.linked (i := 8) (j := 7) (by decide +kernel)
  have h4 := h.linked (i := 9) (j := 7) (by decide +kernel)
  have h5 := h.linked (i := 7) (j := 6) (by decide +kernel)
  unfold rate at h1 h2 h3 h4 h5
  rw [hp,sub_zero] at h5
  norm_num [dot, P, point, xy, ev] at h1 h2 h3 h4 h5
  unfold plus
  linear_combination (-r*h1 + 3*h2 + 2*r*h3 + 2*r*h4 + 6*h5 +
    ((-2)*(v 8).1 + (-2)*(v 8).2 + (-2)*(v 9).1 + (-2)*(v 9).2 + (4)*(v 7).1 + (4)*(v 7).2) * r_sq) / 6

set_option maxHeartbeats 650000 in
theorem link_left {v : Field} (h : Bar bare v) (hp : v 2 = 0) :
    minus (v 0) (v 18) = 0 := by
  have h1 := h.linked (i := 0) (j := 19) (by decide +kernel)
  have h2 := h.linked (i := 18) (j := 19) (by decide +kernel)
  have h3 := h.linked (i := 0) (j := 1) (by decide +kernel)
  have h4 := h.linked (i := 19) (j := 1) (by decide +kernel)
  have h5 := h.linked (i := 1) (j := 2) (by decide +kernel)
  unfold rate at h1 h2 h3 h4 h5
  rw [hp,sub_zero] at h5
  norm_num [dot, P, point, xy, ev] at h1 h2 h3 h4 h5
  unfold minus
  linear_combination (r*h1 - 3*h2 - 2*r*h3 - 2*r*h4 - 6*h5 +
    ((-2)*(v 0).1 + (2)*(v 0).2 + (-2)*(v 19).1 + (2)*(v 19).2 + (4)*(v 1).1 + (-4)*(v 1).2) * r_sq) / 6

set_option maxHeartbeats 650000 in
theorem link_nw {v : Field} (h : Bar bare v) (hp : v 17 = 0) :
    plus (v 15) (v 13) = 0 := by
  have h1 := h.linked (i := 15) (j := 14) (by decide +kernel)
  have h2 := h.linked (i := 13) (j := 14) (by decide +kernel)
  have h3 := h.linked (i := 15) (j := 16) (by decide +kernel)
  have h4 := h.linked (i := 14) (j := 16) (by decide +kernel)
  have h5 := h.linked (i := 16) (j := 17) (by decide +kernel)
  unfold rate at h1 h2 h3 h4 h5
  rw [hp,sub_zero] at h5
  norm_num [dot, P, point, xy, ev] at h1 h2 h3 h4 h5
  unfold plus
  linear_combination (-r*h1 + 3*h2 + 2*r*h3 + 2*r*h4 + 6*h5 +
    ((-2)*(v 15).1 + (-2)*(v 15).2 + (-2)*(v 14).1 + (-2)*(v 14).2 + (4)*(v 16).1 + (4)*(v 16).2) * r_sq) / 6

set_option maxHeartbeats 650000 in
theorem link_ne {v : Field} (h : Bar bare v) (hp : v 11 = 0) :
    minus (v 13) (v 15) = 0 := by
  have h1 := h.linked (i := 13) (j := 14) (by decide +kernel)
  have h2 := h.linked (i := 15) (j := 14) (by decide +kernel)
  have h3 := h.linked (i := 13) (j := 12) (by decide +kernel)
  have h4 := h.linked (i := 14) (j := 12) (by decide +kernel)
  have h5 := h.linked (i := 12) (j := 11) (by decide +kernel)
  unfold rate at h1 h2 h3 h4 h5
  rw [hp,sub_zero] at h5
  norm_num [dot, P, point, xy, ev] at h1 h2 h3 h4 h5
  unfold minus
  linear_combination (r*h1 - 3*h2 - 2*r*h3 - 2*r*h4 - 6*h5 +
    ((-2)*(v 13).1 + (2)*(v 13).2 + (-2)*(v 14).1 + (2)*(v 14).2 + (4)*(v 12).1 + (-4)*(v 12).2) * r_sq) / 6

end Jammed.Plane
