import Separation.JumpAxis
import Separation.JumpBudget

/-! # A finite downward turn requires an oblique contact -/
noncomputable section
namespace Separation.Square.Jump
open Geometry Cube Filter Topology Distance
open scoped RealInnerProductSpace Classical
variable {n k : ℕ} {t : ℝ} {x v : Fin n → Plane}

lemma AxisStep.velocity {a : Fin 2} {i j : Fin n} (h : AxisStep x t a i j)
    (ht : 0 < t) (hv : Advance N B t x v) : v i a + 1 ≤ v j a := by
  have he : edge x (t^2) i j := by
    obtain ⟨h₁,h₂⟩ := h
    refine ⟨fun hij => ?_,?_⟩
    · rw [hij] at h₁
      linarith
    rw [norm_eq,PiLp.sub_apply,PiLp.sub_apply]
    fin_cases a
    · change x i 1 = x j 1 at h₂
      change x j 0 = x i 0 + t at h₁
      rw [h₁,h₂]
      ring
    change x i 0 = x j 0 at h₂
    change x j 1 = x i 1 + t at h₁
    rw [h₁,h₂]
    ring
  have hm := hv.1 (i,j) ((mem_pairs _ _).mpr he)
  rw [A_apply] at hm
  change 2*t ≤ 2*⟪x i-x j,v i-v j⟫ at hm
  rw [h.inner v] at hm
  apply (mul_le_mul_iff_right₀ ht).mp
  linarith only [hm]

theorem Straight.no_advance (hc : Straight x t k) (ht : 0 < t) :
    ¬ Advance N B t x v := by
  intro hv
  obtain ⟨hk,a,b,h⟩ := hc
  have inc (r : ℕ) (hr : r ≤ k) :
      ∃ i, x i a = (r:ℝ)*t ∧ x i a.rev = b ∧ (r:ℝ) ≤ v i a := by
    induction r with
    | zero =>
      obtain ⟨i,hi,hi'⟩ := h 0 hr
      refine ⟨i,hi,hi',?_⟩
      have hw := hv.2 (i,.inl a) ((mem_walls _ _).mpr (by
        change ⟪N (.inl a),x i⟫ = 0
        rw [lower,hi,Nat.cast_zero,zero_mul]))
      rw [B_apply] at hw
      change 0 ≤ ⟪N (.inl a),v i⟫ at hw
      rw [Nat.cast_zero]
      rwa [lower] at hw
    | succ r ih =>
      obtain ⟨i,hi,hi',hv'⟩ := ih (by omega)
      obtain ⟨j,hj,hj'⟩ := h (r+1) hr
      have hs : AxisStep x t a i j := ⟨by rw [hi,hj,Nat.cast_succ,add_mul,one_mul],
        hi'.trans hj'.symm⟩
      exact ⟨j,hj,hj',by rw [Nat.cast_succ]; linarith only [hv',hs.velocity ht hv]⟩
  obtain ⟨i,hi,_,hv'⟩ := inc k le_rfl
  have hw := hv.2 (i,.inr a) ((mem_walls _ _).mpr (by
    change ⟪N (.inr a),x i⟫ = -1
    rw [upper,hi,hk]))
  rw [B_apply] at hw
  change 0 ≤ ⟪N (.inr a),v i⟫ at hw
  rw [upper] at hw
  have hp : 0 < (k:ℝ) := pos_of_mul_pos_left (by rw [hk];exact one_pos : 0 < (k:ℝ)*t) ht.le
  linarith

/-- This applies to every advancing maximizer, allowing arbitrary ties. -/
theorem advancing_oblique (ht : t ∈ breaks n)
    (hx : Old (allPairs (Fin n)) N B t x) (hv : Advance N B t x v) :
    ∃ i j, edge x (t^2) i j ∧ x i 0 ≠ x j 0 ∧ x i 1 ≠ x j 1 := by
  by_contra! h
  have ha : Axis x t := fun i j he => or_iff_not_imp_left.mpr (h i j he)
  obtain ⟨_,hc⟩ := axis_straight ht hx ha
  exact hc.no_advance (pos_of_break ht) hv

theorem finite_turn_oblique (ht : t ∈ finiteTurns n) :
    ∃ x v, Old (allPairs (Fin n)) N B t x ∧ Advance N B t x v ∧
      ∃ i j, edge x (t^2) i j ∧ x i 0 ≠ x j 0 ∧ x i 1 ≠ x j 1 := by
  obtain ⟨hT,hv⟩ := mem_finiteTurns.mp ht
  obtain ⟨_,_,hr⟩ := hT.2.2.2
  obtain ⟨r,_,hr'⟩ := hr.resolve_left (fun h => hv ⟨hT,h⟩)
  have hb : t ∈ breaks n := Or.inr hT
  have H := zero_eligible (Fin n) (by simpa using two_of_break hb)
  obtain ⟨s,hs,hs'⟩ := hT.2.1
  have hd : LeftData (allPairs (Fin n)) N B t :=
    ⟨H.list,H.wide,hT.1,H.compact,hs'.mono (nested hT.1.le hs.le)⟩
  have hlim : Tendsto (fun h => (best (allPairs (Fin n)) N B (t+h) -
      best (allPairs (Fin n)) N B t) / h) (𝓝[>] 0) (𝓝 (2*r)) := by
    refine (hr'.const_mul 2).congr' (Eventually.of_forall fun h => ?_)
    unfold quotient value
    ring
  obtain ⟨x,v,hx,ha,_⟩ := (finite_right_slope hd hT.2.1 hlim).1
  exact ⟨x,v,hx,ha,advancing_oblique hb hx ha⟩

end Separation.Square.Jump
