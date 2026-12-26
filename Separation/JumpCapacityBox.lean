import Separation.JumpHall

/-! # Tiling and counting finite packings in squares -/
noncomputable section
namespace Separation.Square.Jump
open Finset
open scoped Classical

variable {V : Type} [Fintype V] {t s W : ℝ} {P Q : Finset Plane}

/-- Divide a large square into half-open unit cells. Every cell contains at
most as many points as a largest packing of the closed unit square. -/
theorem unit_cells (x : V → Plane) (hs : 0 < s) (hW : 0 ≤ W)
    (hx : ∀ i a, 0 ≤ x i a ∧ x i a ≤ W)
    (hd : ∀ i j, i ≠ j → s < ‖x i-x j‖)
    (hm : ∀ Q', Pack s Q' → Q'.card ≤ Q.card) :
    (Fintype.card V : ℝ) ≤ (W+1)^2 * Q.card := by
  let C := Fin 2 → Fin (⌊W⌋₊ + 1)
  let cell (i : V) (a : Fin 2) : Fin (⌊W⌋₊ + 1) :=
    ⟨⌊x i a⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (hx i a).2)⟩
  have hb (j : C) : (univ.filter fun i => cell i = j).card ≤ Q.card := by
    let z : Plane := WithLp.toLp 2 (fun a => ((j a).val : ℝ))
    rw [← Fintype.card_subtype]
    apply fits hs hm (fun i : {i // cell i = j} => x i.val - z)
    · intro i a
      have he : z a = (⌊x i.val a⌋₊:ℝ) := by
        change ((j a).val : ℝ) = _
        exact (congrArg (fun d : C => ((d a).val:ℝ)) i.property).symm
      rw [PiLp.sub_apply, he]
      exact ⟨sub_nonneg.mpr (Nat.floor_le (hx i.val a).1),
        by linarith only [Nat.lt_floor_add_one (x i.val a)]⟩
    intro i k h
    rw [sub_sub_sub_cancel_right]
    exact hd _ _ (fun he => h (Subtype.ext he))
  have hi : Fintype.card V ≤ (⌊W⌋₊ + 1)^2 * Q.card := by
    have h := sum_le_sum (s := univ) (fun j _ => hb j)
    rw [sum_card_fiberwise_eq_card_filter] at h
    simpa [C, Fintype.card_fun] using h
  have h' : (Fintype.card V : ℝ) ≤ ((⌊W⌋₊ : ℝ) + 1)^2 * (Q.card : ℝ) := by
    exact_mod_cast hi
  exact h'.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (add_le_add_right (Nat.floor_le hW) 1) _) (by positivity))

/-- Scaled version: cell side length `t/s`. -/
theorem box_capacity (x : V → Plane) (ht : 0 < t) (hs : 0 < s) (hW : 0 ≤ W)
    (hx : ∀ i a, 0 ≤ x i a ∧ x i a ≤ W)
    (hd : ∀ i j, i ≠ j → t < ‖x i-x j‖)
    (hm : ∀ Q', Pack s Q' → Q'.card ≤ Q.card) :
    (Fintype.card V : ℝ) ≤ ((s/t)*W+1)^2 * Q.card := by
  have hst : 0 < s/t := by positivity
  refine unit_cells (fun i => (s/t) • x i) hs (mul_nonneg hst.le hW) ?_ ?_ hm
  · intro i a
    change 0 ≤ s/t * x i a ∧ s/t * x i a ≤ s/t * W
    exact ⟨mul_nonneg hst.le (hx i a).1, mul_le_mul_of_nonneg_left (hx i a).2 hst.le⟩
  intro i j h
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hst.le]
  exact (div_mul_cancel₀ s ht.ne').symm.trans_lt (mul_lt_mul_of_pos_left (hd i j h) hst)

/-- Repeat the pattern k times per direction with period D. A period
strictly greater than `1 + t` makes all cross-block distances strict. -/
theorem tile_capacity (ht : 0 < t) (hs : 0 < s) (hp : Pack t P)
    (hm : ∀ Q', Pack s Q' → Q'.card ≤ Q.card) (k : ℕ) {D : ℝ} (hD : 1 + t < D) :
    (k:ℝ)^2 * P.card ≤ ((s/t)*((k:ℝ)*D)+1)^2 * Q.card := by
  let V := (Fin 2 → Fin k) × P
  let v (i : Fin 2 → Fin k) : Plane := WithLp.toLp 2 (fun a => (i a).val * D)
  let x (i : V) : Plane := v i.1 + i.2.val
  have he (i : V) (a : Fin 2) : x i a = ((i.1 a).val : ℝ)*D + i.2.val a := rfl
  have hD0 : 0 < D := by linarith
  have hx (i : V) (a : Fin 2) : 0 ≤ x i a ∧ x i a ≤ k*D := by
    rw [he]
    obtain ⟨h₁,h₂⟩ := hp.1 i.2.val i.2.property a
    have hk : ((i.1 a).val:ℝ)+1 ≤ k := by exact_mod_cast (i.1 a).isLt
    exact ⟨by positivity, by linarith [mul_le_mul_of_nonneg_right hk hD0.le]⟩
  have hc (i j : V) (a : Fin 2) (h : i.1 a < j.1 a) : t < ‖x i-x j‖ := by
    have ha : ((i.1 a).val:ℝ) + 1 ≤ (j.1 a).val := by
      exact_mod_cast (show (i.1 a).val + 1 ≤ (j.1 a).val from h)
    apply lt_of_lt_of_le _ (side_bound _ _ a)
    apply lt_of_lt_of_le _ (neg_le_abs _)
    rw [he, he]
    linarith [(hp.1 i.2.val i.2.property a).2, (hp.1 j.2.val j.2.property a).1,
      mul_le_mul_of_nonneg_right ha hD0.le]
  have hd (i j : V) (h : i ≠ j) : t < ‖x i-x j‖ := by
    by_cases heq : i.1 = j.1
    · unfold x
      rw [heq, add_sub_add_left_eq_sub]
      exact hp.2 _ i.2.property _ j.2.property (fun hh => h (Prod.ext heq (Subtype.ext hh)))
    obtain ⟨a, ha⟩ := Function.ne_iff.mp heq
    rcases lt_or_gt_of_ne ha with ha|ha
    · exact hc i j a ha
    rw [norm_sub_rev]
    exact hc j i a ha
  have hb := box_capacity x ht hs (by positivity : (0:ℝ) ≤ k*D) hx hd hm
  simpa [V, Fintype.card_fun] using hb

end Separation.Square.Jump
