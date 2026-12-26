import Separation.JumpBudget

/-! # A local counting bound with slope losses capped at one per turn

In a family of disjoint windows, an individual turn can pay for at most
one window, regardless of its slope loss. Only events and turns in the
prescribed set of spacings enter the estimate.
-/
noncomputable section
namespace Separation.Square.Jump
open Set
open scoped Classical

def eventsOn (n : ℕ) (W : Set ℝ) : Finset ℝ :=
  (event_finite n).toFinset.filter (· ∈ W)

def verticalsOn (n : ℕ) (W : Set ℝ) : Finset ℝ :=
  (vertical_finite n).toFinset.filter (· ∈ W)

def cappedLoss (n : ℕ) (W : Set ℝ) (B : ℝ) : ℝ :=
  ∑ t ∈ (finiteTurns n).filter (· ∈ W), min 1 ((leftRate n t-rightRate n t)/B)

theorem cappedLoss_le {B : ℝ} (n : ℕ) (W : Set ℝ) (hB : 0 < B) :
    cappedLoss n W B ≤ L n / B := by
  unfold cappedLoss L
  rw [Finset.sum_div]
  refine (Finset.sum_le_sum (fun _ _ => min_le_right _ _)).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ ht _ => div_nonneg (rate_gap_pos ht).le hB.le

private lemma capped_part {n : ℕ} {a b B : ℝ} {W : Set ℝ} (hB : 0 < B)
    (hW : Ioo a b ⊆ W) (hv : ∀ t ∈ Ioo a b, ¬ vertical n t)
    (h : B ≤ loss n a b) :
    1 ≤ partSum ((finiteTurns n).filter (· ∈ W))
      (fun t => min 1 ((leftRate n t-rightRate n t)/B)) a b := by
  have hs : ((finiteTurns n).filter (· ∈ W)).filter (· ∈ Ioo a b) =
      (finiteTurns n).filter (· ∈ Ioo a b) := by
    ext t
    simp only [Finset.mem_filter]
    exact ⟨fun ht => ⟨ht.1.1,ht.2⟩, fun ht => ⟨⟨ht.1,hW ht.2⟩,ht.2⟩⟩
  rw [loss_eq_partSum hv] at h
  have hh := (one_le_div hB).mpr h
  unfold partSum at hh ⊢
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

theorem local_budget {n r : ℕ} {u v : Fin r → ℝ} {B : ℝ} {W : Set ℝ}
    (hB : 0 < B)
    (hsep : Pairwise (fun i j => Disjoint (Ioo (u i) (v i)) (Ioo (u j) (v j))))
    (hW : ∀ i, Ioo (u i) (v i) ⊆ W)
    (h : ∀ i, (∀ t ∈ Ioo (u i) (v i), ¬ Event n t) →
      (∀ t ∈ Ioo (u i) (v i), ¬ vertical n t) → B ≤ loss n (u i) (v i)) :
    (r:ℝ) ≤ ((eventsOn n W).card:ℝ) + ((verticalsOn n W).card:ℝ) + cappedLoss n W B := by
  let e := eventsOn n W
  let z := verticalsOn n W
  let s := (finiteTurns n).filter (· ∈ W)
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
      by_cases hj : ∃ t ∈ Ioo (u i) (v i), Event n t
      · obtain ⟨t,ht,hj⟩ := hj
        have ht' : t ∈ e := Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hj,hW i ht⟩
        exact ((partSum_one ht' ht).trans (le_add_of_nonneg_right hz)).trans
          (le_add_of_nonneg_right hl)
      by_cases hv : ∃ t ∈ Ioo (u i) (v i), vertical n t
      · obtain ⟨t,ht,hv⟩ := hv
        have ht' : t ∈ z := Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hv,hW i ht⟩
        exact ((partSum_one ht' ht).trans (le_add_of_nonneg_left he)).trans
          (le_add_of_nonneg_right hl)
      push_neg at hj hv
      exact (capped_part hB (hW i) hv (h i hj hv)).trans (le_add_of_nonneg_left (add_nonneg he hz))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      refine add_le_add (add_le_add ?_ ?_) (sum_parts hsep s f hf)
      · simpa using sum_parts hsep e (fun _ => 1) (fun _ _ => zero_le_one)
      · simpa using sum_parts hsep z (fun _ => 1) (fun _ _ => zero_le_one)

end Separation.Square.Jump
