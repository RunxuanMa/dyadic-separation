import Separation.JumpExposed
import Separation.JumpLocalBudget

/-! # Counting disjoint windows under a common supporting-line test

Exposure is always tested on the full interval `[A,D]`. Each window is
charged only for supporting contacts that lie in its interior.
-/
noncomputable section
namespace Separation.Square.Jump
open Set
open scoped Classical

private lemma capped_exposed_part {n : ℕ} {A D a b B : ℝ} {W : Set ℝ}
    (hB : 0 < B) (hW : Ioo a b ⊆ W) (h : B ≤ exposedPart n A D a b) :
    1 ≤ partSum ((finiteTurns n).filter (· ∈ exposedWindow n A D W))
      (fun t => min 1 ((leftRate n t-rightRate n t)/B)) a b := by
  have hs : ((finiteTurns n).filter (· ∈ exposedWindow n A D W)).filter (· ∈ Ioo a b) =
      (finiteTurns n).filter (fun t => t ∈ Ioo a b ∧ exposed n A D t) := by
    ext t
    simp only [Finset.mem_filter,exposedWindow,mem_setOf_eq]
    exact ⟨fun ht => ⟨ht.1.1,ht.2,ht.1.2.2⟩, fun ht => ⟨⟨ht.1,hW ht.2.1,ht.2.2⟩,ht.2.1⟩⟩
  have hh := (one_le_div hB).mpr h
  unfold exposedPart at hh
  unfold partSum
  rw [Finset.sum_div] at hh
  rw [hs]
  by_contra! hlt
  apply hlt.not_ge
  refine hh.trans (Finset.sum_le_sum fun t ht => ?_)
  have hc : min 1 ((leftRate n t-rightRate n t)/B) < 1 :=
    lt_of_le_of_lt (Finset.single_le_sum (f := fun s =>
      min 1 ((leftRate n s-rightRate n s)/B))
      (fun _ he => le_min zero_le_one
        (div_nonneg (rate_gap_pos (Finset.mem_filter.mp he).1).le hB.le)) ht) hlt
  exact le_min ((min_lt_iff.mp hc).resolve_left (lt_irrefl _)).le le_rfl

/-- Each window contains an exposed jump, an exposed vertical turn or
at least `B` of exposed finite loss. The cap charges each turn at most once. -/
theorem exposed_local_budget {n r : ℕ} {u v : Fin r → ℝ} {B A D : ℝ} {W : Set ℝ}
    (hB : 0 < B)
    (hsep : Pairwise (fun i j => Disjoint (Ioo (u i) (v i)) (Ioo (u j) (v j))))
    (hW : ∀ i, Ioo (u i) (v i) ⊆ W)
    (h : ∀ i, (∀ t ∈ Ioo (u i) (v i), exposed n A D t → ¬ Event n t) →
      (∀ t ∈ Ioo (u i) (v i), exposed n A D t → ¬ vertical n t) →
        B ≤ exposedPart n A D (u i) (v i)) :
    (r:ℝ) ≤ ((eventsOn n (exposedWindow n A D W)).card:ℝ) +
      ((verticalsOn n (exposedWindow n A D W)).card:ℝ) +
      cappedLoss n (exposedWindow n A D W) B := by
  let E := exposedWindow n A D W
  let e := eventsOn n E
  let z := verticalsOn n E
  let s := (finiteTurns n).filter (· ∈ E)
  let f := fun t => min 1 ((leftRate n t-rightRate n t)/B)
  have hf : ∀ t ∈ s, 0 ≤ f t := fun _ ht => le_min zero_le_one
    (div_nonneg (rate_gap_pos (Finset.mem_filter.mp ht).1).le hB.le)
  calc
    (r:ℝ) = ∑ _i : Fin r, (1:ℝ) := by simp
    _ ≤ ∑ i, (partSum e (fun _ => 1) (u i) (v i) + partSum z (fun _ => 1) (u i) (v i) +
        partSum s f (u i) (v i)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have he : 0 ≤ partSum e (fun _ => 1) (u i) (v i) :=
        partSum_nonneg (fun _ _ => zero_le_one) _ _
      have hz : 0 ≤ partSum z (fun _ => 1) (u i) (v i) :=
        partSum_nonneg (fun _ _ => zero_le_one) _ _
      have hl := partSum_nonneg hf (u i) (v i)
      by_cases hj : ∃ t ∈ Ioo (u i) (v i), exposed n A D t ∧ Event n t
      · obtain ⟨t,ht,hx,hj⟩ := hj
        have ht' : t ∈ e := Finset.mem_filter.mpr
          ⟨(Set.Finite.mem_toFinset _).mpr hj,hW i ht,hx⟩
        exact ((partSum_one ht' ht).trans (le_add_of_nonneg_right hz)).trans
          (le_add_of_nonneg_right hl)
      by_cases hv : ∃ t ∈ Ioo (u i) (v i), exposed n A D t ∧ vertical n t
      · obtain ⟨t,ht,hx,hv⟩ := hv
        have ht' : t ∈ z := Finset.mem_filter.mpr
          ⟨(Set.Finite.mem_toFinset _).mpr hv,hW i ht,hx⟩
        exact ((partSum_one ht' ht).trans (le_add_of_nonneg_left he)).trans
          (le_add_of_nonneg_right hl)
      push_neg at hj hv
      exact (capped_exposed_part hB (hW i) (h i hj hv)).trans
        (le_add_of_nonneg_left (add_nonneg he hz))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      refine add_le_add (add_le_add ?_ ?_) (sum_parts hsep s f hf)
      · simpa using sum_parts hsep e (fun _ => 1) (fun _ _ => zero_le_one)
      · simpa using sum_parts hsep z (fun _ => 1) (fun _ _ => zero_le_one)

end Separation.Square.Jump
