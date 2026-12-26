import Jammed.AngularFlow

/-! # Positive stress on either orientation of a unit triangle -/

noncomputable section
namespace Jammed.Plane.Angular

/-- The third vertex is obtained by a sixty-degree rotation.
The signed factor c is either r or -r. -/
structure Turn (d f : Pt) (c : ℝ) : Prop where
  sq : c^2 = 3
  fst : f.1 = (d.1 - c*d.2)/2
  snd : f.2 = (d.2 + c*d.1)/2

variable {d f p q z : Pt} {c : ℝ}

theorem Turn.flip (h : Turn d f c) : Turn d (d-f) (-c) := by
  constructor
  · rw [neg_sq, h.sq]
  · rw [Prod.fst_sub, h.fst]
    ring
  · rw [Prod.snd_sub, h.snd]
    ring

theorem turn_under : Turn ex under (-r) := by
  constructor
  · rw [neg_sq, r_sq]
  · norm_num [ex, under]
  · norm_num [ex, under]

theorem turn_above : Turn ex above r := by
  constructor
  · exact r_sq
  · norm_num [ex, above]
  · norm_num [ex, above]

theorem turn_west : Turn ey west r := by
  constructor
  · exact r_sq
  · norm_num [ey, west]
  · norm_num [ey, west]

theorem turn_east : Turn ey east (-r) := by
  constructor
  · rw [neg_sq, r_sq]
  · norm_num [ey, east]
  · norm_num [ey, east]

def tri (p q z d f : Pt) :=
  flux p q d + flux q z (f-d) - flux p z f

theorem Turn.formula (h : Turn d f c) (p q z : Pt) :
    c * tri p q z d f = strain p q d + strain p z f + strain q z (f-d) := by
  simp only [tri, flux, strain, dot, cross, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub, h.fst, h.snd]
  linear_combination (d.1 * (q.1-p.1) + d.2 * (q.2-p.2)) / 2 * h.sq

theorem Turn.tight (h : Turn d f c)
    (ha : Strut p q d) (hb : Strut p z f) (hc : Strut q z (f-d)) :
    Tight (c * tri p q z d f) ((Bar p q d ∧ Bar p z f) ∧ Bar q z (f-d)) := by
  rw [h.formula]
  exact (ha.tight.add hb.tight).add hc.tight

end Jammed.Plane.Angular
