import Separation.JumpWidth

/-! # Upper bound on the total width of supporting slopes

All slopes at an earlier point lie above every slope at a later point.
Their intervals can meet at endpoints without increasing the total width.
-/
noncomputable section
namespace Separation.Square.Jump
open Set
open scoped Classical

lemma sum_extents_le (S : Finset ℝ) (f : ℝ → Set ℝ) {l r : ℝ}
    (hl : l ≤ r) (h : ∀ t ∈ S, ∀ p ∈ f t, l ≤ p ∧ p ≤ r)
    (ho : ∀ t ∈ S, ∀ u ∈ S, t < u → ∀ p ∈ f t, ∀ q ∈ f u, q ≤ p) :
    ∑ t ∈ S, (sSup (f t)-sInf (f t)) ≤ r-l := by
  induction S using Finset.induction_on_min generalizing r with
  | h0 => simpa using sub_nonneg.mpr hl
  | step t S ht ih =>
    have hts : t ∉ S := fun e => (ht t e).false
    have hs (u : ℝ) (hu : u ∈ S) : u ∈ insert t S := Finset.mem_insert_of_mem hu
    have h₀ := h t (Finset.mem_insert_self t S)
    have h₁ := fun u hu => h u (hs u hu)
    have h₂ := fun u hu v hv => ho u (hs u hu) v (hs v hv)
    rw [Finset.sum_insert hts]
    rcases (f t).eq_empty_or_nonempty with he|he
    · rw [he,Real.sSup_empty,Real.sInf_empty,sub_zero,zero_add]
      exact ih hl h₁ h₂
    have hlo : l ≤ sInf (f t) := le_csInf he fun p hp => (h₀ p hp).1
    have hup : sSup (f t) ≤ r := csSup_le he fun p hp => (h₀ p hp).2
    have hs' (u : ℝ) (hu : u ∈ S) (q : ℝ) (hq : q ∈ f u) : q ≤ sInf (f t) :=
      le_csInf he fun p hp => ho t (Finset.mem_insert_self _ _) u (hs u hu)
        (ht u hu) p hp q hq
    have hr := ih hlo (fun u hu q hq => ⟨(h₁ u hu q hq).1,hs' u hu q hq⟩) h₂
    linarith only [hup,hr]

/-- Slopes at two distinct points are ordered in the opposite direction.
Both supports must be taken over one common interval. -/
lemma supports_antitone {n : ℕ} {A D t u p q : ℝ}
    (ht : t ∈ Icc A D) (hu : u ∈ Icc A D) (htu : t < u)
    (hp : p ∈ supports n A D t) (hq : q ∈ supports n A D u) : q ≤ p := by
  apply le_of_mul_le_mul_right _ (sub_pos.mpr htu)
  linarith only [hp u hu,hq t ht]

lemma turnWidth_le_range {n : ℕ} {A D l r : ℝ} {W : Set ℝ}
    (h : ∀ t ∈ W, ∀ p ∈ supports n A D t, l ≤ p ∧ p ≤ r)
    (hl : l ≤ r) (hW : W ⊆ Icc A D) :
    turnWidth n A D W ≤ r-l := by
  refine sum_extents_le _ (supports n A D) hl (fun t ht => h t (Finset.mem_filter.mp ht).2) ?_
  intro t ht u hu htu p hp q hq
  exact supports_antitone (hW (Finset.mem_filter.mp ht).2) (hW (Finset.mem_filter.mp hu).2)
    htu hp hq

/-- If the supporting slopes in a window are bounded on both sides, their
total width at all continuous turns is bounded by the same range. -/
theorem width_sum_le {n : ℕ} {A D a b l r : ℝ}
    (h : ∀ t ∈ Ioo a b, ∀ p ∈ supports n A D t, l ≤ p ∧ p ≤ r)
    (hl : l ≤ r) (hA : A ≤ a) (hD : b ≤ D) :
    turnWidth n A D (Ioo a b) ≤ r-l := by
  exact turnWidth_le_range h hl fun _ ht => ⟨hA.trans ht.1.le,ht.2.le.trans hD⟩

end Separation.Square.Jump
