import Jammed.TilePin

/-! # The four parameters of a full cell -/

noncomputable section
namespace Jammed.Plane

def form (a : Pt) (t u : ℝ) (i : ℕ) : Pt :=
  (a.1 - t*((P i).2 - W/2) + u*(F i).1,
   a.2 + t*((P i).1 - W/2) + u*(F i).2)

theorem form_bar (a : Pt) (t u : ℝ) : Bar full (form a t u) := by
  intro e he
  have eq := F_bar _ he
  simp only [form, rate, dot, Prod.fst_sub, Prod.snd_sub] at eq ⊢
  linear_combination u * eq

theorem Bar.minus {E : List Edge} {v w : Field} (h : Bar E v) (g : Bar E w) :
    Bar E (v - w) := by
  intro e he
  have h1 := h _ he
  have h2 := g _ he
  simp only [Pi.sub_apply, rate, dot, Prod.fst_sub, Prod.snd_sub] at h1 h2 ⊢
  linear_combination h1 - h2

/-- Translation, rotation and one scalar internal mode suffice. -/
theorem decompose {v : Field} (hv : Bar full v) :
    ∃ (a : Pt) (t u : ℝ), ∀ i < 27, v i = form a t u i := by
  let a := v 26
  let t := (a.1 - (v 22).1)/2
  let b := (v 1).1 - a.1 + t*((P 1).2 - W/2)
  let u := b / (1+r)
  have h26 : (v - form a t u) 26 = 0 := by
    have hc : P 26 = (W/2,W/2) := by
      ext <;> norm_num [W_eq, P, xy, point, ev] <;> ring
    simp [form, hc, a, F, mode, point]
  have h22 : ((v - form a t u) 22).1 = 0 := by
    norm_num [t, form, W_eq, P, F, xy, point, mode, ev]
    ring
  have h1 : ((v - form a t u) 1).1 = 0 := by
    have hb : u * (F 1).1 = b := by
      have hf : (F 1).1 = 1+r := by norm_num [F, point, mode, ev]
      rw [hf]
      exact div_mul_cancel₀ _ (by linarith [r_pos])
    simp only [Pi.sub_apply, Prod.fst_sub, form, hb]
    unfold b
    ring
  refine ⟨a,t,u,fun i hi => ?_⟩
  exact sub_eq_zero.mp (full_pinned (hv.minus (form_bar a t u)) h26 h22 h1 i hi)

def flip (v : Pt) : Pt := (v.1,-v.2)
def orient (b : Bool) (v : Field) : Field :=
  if b then fun k => flip (v (mirror k)) else v

def idx (b : Bool) (k : ℕ) : ℕ := if b then mirror k else k

theorem mirrored_dist {i j : ℕ} (hi : i < 27) (hj : j < 27) :
    dist2 (P (mirror i)) (P (mirror j)) = dist2 (P i) (P j) := by
  rw [mirror_spec hi,mirror_spec hj]
  simp only [dist2]
  ring

theorem mirrored_rate (v : Field) {i j : ℕ} (hi : i < 27) (hj : j < 27) :
    rate (orient true v) i j = rate v (mirror i) (mirror j) := by
  simp only [orient, if_true, flip, rate, dot, mirror_spec hi, mirror_spec hj,
    Prod.fst_sub, Prod.snd_sub]
  ring

theorem flux_orient (v : Field) (b : Bool) : flux (orient b v) = flux v := by
  cases b
  · rfl
  · norm_num [orient, mirror, flux, flip]
    ring

theorem mirror_frame {k : ℕ} (h : k < 20) :
    mirror k < 20 ∧ mirror (mirror k) = k := by
  unfold mirror
  split_ifs <;> omega

def Full (v : Field) : Prop := ∃ b : Bool, Bar full (orient b v)

def fit (b : Bool) (a : Pt) (t u : ℝ) : Field :=
  if b then fun k => flip (form (flip a) (-t) u (mirror k)) else form a t u

theorem full_parameters {v : Field} (hv : Full v) :
    ∃ (b : Bool) (a : Pt) (t u : ℝ), ∀ i < 20, v i = fit b a t u i := by
  obtain ⟨b,hb⟩ := hv
  obtain ⟨a,t,u,hu⟩ := decompose hb
  cases b
  · exact ⟨false,a,t,u,fun i hi => hu i (by omega)⟩
  · refine ⟨true,flip a,-t,u,fun i hi => ?_⟩
    have e := congrArg flip (hu (mirror i) (by have := (mirror_frame hi).1; omega))
    simpa [orient, fit, flip, (mirror_frame hi).2] using e

end Jammed.Plane
