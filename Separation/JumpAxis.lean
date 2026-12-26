import Separation.JumpAxisChain
import Separation.EnvelopeFormula

/-! # Axis-parallel maximizers at downward changes lie on a square grid -/
noncomputable section
namespace Separation.Square.Jump
open Geometry Cube
open scoped RealInnerProductSpace Classical
variable {n k : ℕ} {t : ℝ} {x : Fin n → Plane}

private lemma zero_motion (ht : t ∈ breaks n)
    (hx : Old (allPairs (Fin n)) N B t x) (v : Fin n → Plane)
    (he : ∀ i j, edge x (t^2) i j → ⟪x i-x j,v i-v j⟫ = 0)
    (hw : ∀ i a, x i a = 0 ∨ x i a = 1 → v i a = 0) : v = 0 := by
  have H := zero_eligible (Fin n) (by simpa using two_of_break ht)
  have hd : LeftData (allPairs (Fin n)) N B t :=
    ⟨H.list,H.wide,pos_of_break ht,H.compact,x,hx.1⟩
  apply active_rank H.list H.wide (pow_pos (pos_of_break ht) 2) hx.1
    ⟨1,one_pos,fun _ _ h => (hd.max (r := t) h).trans_eq hx.2.symm⟩
  rw [map_zero]
  funext e
  rcases e with ⟨e,h⟩|⟨w,h⟩
  · change A x e v = 0
    rw [A_apply,he _ _ ((mem_pairs _ _).mp h),mul_zero]
  change Geometry.B N w v = 0
  have h' := (mem_walls _ _).mp h
  change ⟪N w.2,x w.1⟫ = B w.2 at h'
  rcases w with ⟨i,a|a⟩
  · rw [lower] at h'
    rw [B_apply,lower]
    exact hw i a (Or.inl h')
  rw [upper] at h'
  rw [B_apply,upper,hw i a (Or.inr (neg_injective h')),neg_zero]

/-- Shifting off-grid coordinates preserves all contact rows and all wall rows.
Full rank therefore forces every site onto the same grid. -/
theorem axis_grid (ht : t ∈ breaks n) (hx : Old (allPairs (Fin n)) N B t x)
    (ha : Axis x t) (hk : (k:ℝ)*t = 1) :
    ∃ f : Fin n → Fin 2 → Fin (k+1), Function.Injective f ∧
      ∀ i a, x i a = ((f i a).val:ℝ)*t := by
  have hp := pos_of_break ht
  let P (i : Fin n) (a : Fin 2) := ∃ m : ℕ, x i a = (m:ℝ)*t
  have he (a i j) (hs : AxisStep x t a i j) : P i a ↔ P j a := by
    constructor
    · rintro ⟨m,hm⟩
      exact ⟨m+1,by rw [Nat.cast_succ,add_mul,one_mul,hs.1,hm]⟩
    rintro ⟨m,hm⟩
    cases m with
    | zero =>
      rw [Nat.cast_zero,zero_mul] at hm
      linarith only [hm,hs.1,hp,(inside_iff.mpr (hx.1.2 i) a).1]
    | succ m =>
      rw [Nat.cast_succ,add_mul,one_mul] at hm
      exact ⟨m,by linarith only [hm,hs.1]⟩
  let v (i : Fin n) : Plane := WithLp.toLp 2 (fun a => if P i a then (0:ℝ) else 1)
  have hv (i a) : v i a = if P i a then 0 else 1 := rfl
  have hz : v = 0 := by
    apply zero_motion ht hx
    · intro i j h
      rw [← mul_zero t]
      apply axis_inner ha h
      intro a i j hs
      rw [hv,hv,he a i j hs,sub_self]
    intro i a h
    rw [hv,if_pos]
    rcases h with h|h
    · exact ⟨0,by simpa using h⟩
    exact ⟨k,h.trans hk.symm⟩
  have grid (i a) : ∃ r : Fin (k+1), x i a = (r.val:ℝ)*t := by
    have h : P i a := by
      by_contra h
      have h' := hv i a
      rw [hz,if_neg h] at h'
      exact zero_ne_one h'
    obtain ⟨m,hm⟩ := h
    have hm' : m ≤ k := Nat.cast_le.mp ((mul_le_mul_iff_left₀ hp).mp
      (hm.symm.trans_le (((inside_iff.mpr (hx.1.2 i)) a).2.trans_eq hk.symm)))
    exact ⟨⟨m,Nat.lt_succ_of_le hm'⟩,hm⟩
  choose f hf using grid
  refine ⟨f,?_,hf⟩
  intro i j hij
  by_contra h
  have h' : x i = x j := by
    ext a
    rw [hf,hij,hf]
  have hd := hx.1.1 i j h
  rw [h',sub_self,norm_zero] at hd
  nlinarith only [hd,hp]

theorem axis_break (ht : t ∈ breaks n) (hx : Old (allPairs (Fin n)) N B t x)
    (ha : Axis x t) :
    ∃ k : ℕ, 0 < k ∧ t = 1/(k:ℝ) ∧ n ≤ (k+1)^2 ∧ Straight x t k := by
  obtain ⟨k,hk⟩ := axis_straight ht hx ha
  have hp : 0 < k := Nat.pos_of_ne_zero (fun h => by simpa [h] using hk.1)
  obtain ⟨f,hf,_⟩ := axis_grid ht hx ha hk.1
  refine ⟨k,hp,(eq_div_iff (by positivity : (k:ℝ) ≠ 0)).mpr
    ((mul_comm _ _).trans hk.1),?_,hk⟩
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f hf

theorem axis_spacing (ht : t ∈ breaks n) (hx : Old (allPairs (Fin n)) N B t x)
    (ha : Axis x t) : t * Real.sqrt n ≤ 1+t := by
  obtain ⟨k,_,_,he,hk⟩ := axis_break ht hx ha
  have hn : (n:ℝ) ≤ ((k:ℝ)+1)^2 := by exact_mod_cast he
  have hu := Real.sqrt_le_iff.mpr ⟨by positivity,hn⟩
  linarith only [hk.1,mul_le_mul_of_nonneg_left hu (pos_of_break ht).le]

theorem dense_break_oblique (ht : t ∈ breaks n) (hx : Old (allPairs (Fin n)) N B t x)
    (hd : 1+t < t * Real.sqrt n) :
    ∃ i j, edge x (t^2) i j ∧ x i 0 ≠ x j 0 ∧ x i 1 ≠ x j 1 := by
  by_contra! h
  apply hd.not_ge (axis_spacing ht hx _)
  intro i j he
  exact or_iff_not_imp_left.mpr (h i j he)

end Separation.Square.Jump
