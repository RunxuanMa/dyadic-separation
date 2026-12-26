import Jammed.TileForm

/-! # Side identities and propagation between full cells -/

noncomputable section
namespace Jammed.Plane

def left (v : Field) : ℝ := (v 0).1 + (v 18).1
def right (v : Field) : ℝ := (v 8).1 + (v 10).1
def bottom (v : Field) : ℝ := (v 3).2 + (v 5).2
def top (v : Field) : ℝ := (v 15).2 + (v 13).2
def width (v : Field) := right v - left v

def Frozen (v : Field) : Prop := ∀ k < 20, v k = 0
def MatchX (v w : Field) : Prop := v 8 = w 0 ∧ v 10 = w 18
def MatchY (v w : Field) : Prop := v 15 = w 3 ∧ v 13 = w 5
def BasePin (v : Field) : Prop := (v 0).1 = 0 ∧ (v 18).1 = 0 ∧ (v 3).2 = 0

theorem MatchX.eq {v w : Field} (h : MatchX v w) : right v = left w := by
  rw [right,left,h.1,h.2]

theorem MatchY.eq {v w : Field} (h : MatchY v w) : top v = bottom w := by
  rw [top,bottom,h.1,h.2]

set_option maxHeartbeats 600000 in
theorem fit_width {v : Field} {b : Bool} {a : Pt} {t u : ℝ}
    (h : ∀ i < 20, v i = fit b a t u i) : width v = 4*u := by
  unfold width left right
  rw [h 8 (by decide),h 10 (by decide),h 0 (by decide),h 18 (by decide)]
  cases b <;> norm_num [fit, form, P, F, xy, mode, point, ev, flip, mirror] <;> ring

set_option maxHeartbeats 600000 in
theorem Full.spans {v : Field} (h : Full v) :
    (v 18).2 - (v 0).2 = -H*(width v/2) ∧
    (v 10).2 - (v 8).2 = -H*(width v/2) ∧
    (v 5).1 - (v 3).1 = H*(width v/2) ∧
    (v 13).1 - (v 15).1 = H*(width v/2) := by
  obtain ⟨b,a,t,u,hf⟩ := full_parameters h
  rw [fit_width hf, hf 18 (by decide), hf 0 (by decide), hf 10 (by decide),
    hf 8 (by decide), hf 5 (by decide), hf 3 (by decide), hf 13 (by decide), hf 15 (by decide)]
  cases b <;> norm_num [fit, form, P, F, xy, mode, point, ev, flip, mirror, H] <;>
    exact ⟨by ring,by ring,by ring,by ring⟩

theorem MatchX.sync {v w : Field} (e : MatchX v w) (h : Full v) (g : Full w) :
    width v = width w := by
  have hs := h.spans.2.1
  rw [e.1,e.2,g.spans.1] at hs
  have he := mul_left_cancel₀ (neg_ne_zero.mpr H_pos.ne') hs.symm
  linarith only [he]

def spin (a : Pt) (t : ℝ) (k : ℕ) : Pt :=
  (a.1 - t*((P k).2 - W/2), a.2 + t*((P k).1 - W/2))

theorem flat_fit (b : Bool) (a : Pt) (t : ℝ) {k : ℕ} (hk : k < 20) :
    fit b a t 0 k = spin a t k := by
  cases b
  · simp [fit,form,spin]
  · simp only [fit, if_true, form, flip, spin, mirror_spec (show k < 27 by omega)]
    ext <;> dsimp <;> ring

theorem Full.spin {v : Field} (h : Full v) (hw : width v = 0) :
    ∃ (a : Pt) (t : ℝ), ∀ i < 20, v i = Plane.spin a t i := by
  obtain ⟨b,a,t,u,hf⟩ := full_parameters h
  obtain rfl : u = 0 := by linarith [fit_width hf]
  exact ⟨a,t,fun i hi => (hf _ hi).trans (flat_fit b a t hi)⟩

theorem spin_zero {v : Field} {a : Pt} {t : ℝ} (h : ∀ i < 20, v i = spin a t i)
    (hx : a.1 = 0) (hy : a.2 = 0) (ht : t = 0) : Frozen v := by
  intro k hk
  simp [h _ hk, spin, hx, hy, ht]

theorem Full.first {v : Field} (h : Full v) (hw : width v = 0) (he : BasePin v) :
    Frozen v := by
  obtain ⟨a,t,hf⟩ := h.spin hw
  unfold BasePin at he
  rw [hf 0 (by decide),hf 18 (by decide),hf 3 (by decide)] at he
  norm_num [Plane.spin, P, xy, point, ev] at he
  have ht : t = 0 := by linarith only [he.1,he.2.1]
  rw [ht] at he
  simp only [zero_mul, sub_zero, add_zero] at he
  exact spin_zero hf he.1 he.2.2 ht

theorem spin_two {v : Field} {a : Pt} {t : ℝ} (h : ∀ i < 20, v i = spin a t i)
    {i j : ℕ} (hi : i < 20) (hj : j < 20) (hne : P i ≠ P j)
    (ei : v i = 0) (ej : v j = 0) : Frozen v := by
  rw [h _ hi] at ei
  rw [h _ hj] at ej
  simp only [spin, Prod.mk_eq_zero] at ei ej
  have ht : t = 0 := by
    by_contra hn
    apply hne
    ext
    · apply mul_left_cancel₀ hn
      linarith only [ei.2,ej.2]
    · apply mul_left_cancel₀ hn
      linarith only [ei.1,ej.1]
  simp only [ht,zero_mul,sub_zero,add_zero] at ei
  exact spin_zero h ei.1 ei.2 ht

theorem Full.west {v : Field} (h : Full v) (hi : v 0 = 0) (hj : v 18 = 0) :
    Frozen v := by
  have e := h.spans.1
  rw [hi,hj] at e
  have hw : width v = 0 := by
    simp only [Prod.snd_zero, sub_zero] at e
    have hp := H_pos
    by_contra hn
    exact (mul_ne_zero (neg_ne_zero.mpr hp.ne') (div_ne_zero hn (by norm_num))) e.symm
  obtain ⟨a,t,hf⟩ := h.spin hw
  apply spin_two hf (by decide) (by decide) _ hi hj
  intro hp
  have hp' := congrArg Prod.snd hp
  norm_num [P,xy,point,ev] at hp'

theorem Full.east {v : Field} (h : Full v) (hi : v 8 = 0) (hj : v 10 = 0) :
    Frozen v := by
  have e := h.spans.2.1
  rw [hi,hj] at e
  have hw : width v = 0 := by
    simp only [Prod.snd_zero, sub_zero] at e
    have hp := H_pos
    by_contra hn
    exact (mul_ne_zero (neg_ne_zero.mpr hp.ne') (div_ne_zero hn (by norm_num))) e.symm
  obtain ⟨a,t,hf⟩ := h.spin hw
  apply spin_two hf (by decide) (by decide) _ hi hj
  intro hp
  have hp' := congrArg Prod.snd hp
  norm_num [P,xy,point,ev] at hp'

theorem Full.south {v : Field} (h : Full v) (hi : v 3 = 0) (hj : v 5 = 0) :
    Frozen v := by
  have e := h.spans.2.2.1
  rw [hi,hj] at e
  have hw : width v = 0 := by
    simp only [Prod.fst_zero, sub_zero] at e
    have hp := H_pos
    by_contra hn
    exact (mul_ne_zero hp.ne' (div_ne_zero hn (by norm_num))) e.symm
  obtain ⟨a,t,hf⟩ := h.spin hw
  apply spin_two hf (by decide) (by decide) _ hi hj
  intro hp
  have hp' := congrArg Prod.fst hp
  norm_num [P,xy,point,ev] at hp'

end Jammed.Plane
