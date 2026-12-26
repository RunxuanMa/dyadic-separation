import Separation.JumpLoss

/-! # Counting disjoint windows by jumps, vertical turns and finite slope loss -/
noncomputable section
namespace Separation.Square.Jump
open Set
open scoped Classical

/-- Number of continuous downward turns with infinite right slope. -/
def V (n : ℕ) := {t | vertical n t}.ncard

theorem vertical_finite (n : ℕ) : {t | vertical n t}.Finite :=
  (turn_finite n).subset fun _ h => h.1

/-- Downward turns where both one-sided slopes are finite. -/
def finiteTurns (n : ℕ) :=
  (turn_finite n).toFinset.filter (fun t => ¬ vertical n t)

lemma mem_finiteTurns {n : ℕ} {t : ℝ} :
    t ∈ finiteTurns n ↔ Turn n t ∧ ¬ vertical n t := by
  simp [finiteTurns]

lemma rate_gap_pos {n : ℕ} {t : ℝ} (ht : t ∈ finiteTurns n) :
    0 < leftRate n t - rightRate n t := by
  obtain ⟨hT,hv⟩ := mem_finiteTurns.mp ht
  obtain ⟨l,hl,hr⟩ := hT.2.2.2
  obtain ⟨r,hlt,hr'⟩ := hr.resolve_left (fun h => hv ⟨hT,h⟩)
  exact sub_pos.mpr (hr'.limUnder_eq.trans_lt (hlt.trans_eq hl.limUnder_eq.symm))

/-- Total finite slope loss in the original spacing and objective units. -/
def L (n : ℕ) := ∑ t ∈ finiteTurns n, (leftRate n t - rightRate n t)

theorem L_nonneg (n : ℕ) : 0 ≤ L n :=
  Finset.sum_nonneg fun _ ht => (rate_gap_pos ht).le

private def partSum (s : Finset ℝ) (f : ℝ → ℝ) (a b : ℝ) :=
  ∑ t ∈ s.filter (fun x => x ∈ Ioo a b), f t

private lemma partSum_nonneg {s : Finset ℝ} {f : ℝ → ℝ} (hf : ∀ t ∈ s, 0 ≤ f t)
    (a b : ℝ) : 0 ≤ partSum s f a b :=
  Finset.sum_nonneg fun t ht => hf t (Finset.mem_filter.mp ht).1

private lemma partSum_one {s : Finset ℝ} {t a b : ℝ} (hs : t ∈ s) (ht : t ∈ Ioo a b) :
    1 ≤ partSum s (fun _ => 1) a b :=
  Finset.single_le_sum (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
    (Finset.mem_filter.mpr ⟨hs,ht⟩)

private lemma sum_parts {r : ℕ} {u v : Fin r → ℝ}
    (hsep : Pairwise (fun i j => Disjoint (Ioo (u i) (v i)) (Ioo (u j) (v j))))
    (s : Finset ℝ) (f : ℝ → ℝ) (hf : ∀ t ∈ s, 0 ≤ f t) :
    ∑ i, partSum s f (u i) (v i) ≤ ∑ t ∈ s, f t := by
  unfold partSum
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun t ht => ?_
  by_cases h : ∃ i, t ∈ Ioo (u i) (v i)
  · obtain ⟨i,hi⟩ := h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) ?_, if_pos hi]
    intro j _ hji
    exact if_neg (fun hj => disjoint_left.mp (hsep hji) hj hi)
  · push_neg at h
    simp only [if_neg (h _),Finset.sum_const_zero]
    exact hf t ht

private lemma loss_eq_partSum {n : ℕ} {a b : ℝ}
    (hv : ∀ t ∈ Ioo a b, ¬ vertical n t) :
    loss n a b = partSum (finiteTurns n) (fun t => leftRate n t - rightRate n t) a b := by
  have h : turnsIn n a b = (finiteTurns n).filter (fun t => t ∈ Ioo a b) := by
    ext t
    rw [mem_turnsIn, Finset.mem_filter, mem_finiteTurns]
    exact ⟨fun e => ⟨⟨e.2, hv t e.1⟩, e.1⟩,fun e => ⟨e.2,e.1.1⟩⟩
  unfold loss partSum
  rw [h]

/-- In each open interval a jump or a vertical turn pays for one unit.
All other intervals must carry at least `B` of finite slope loss. -/
theorem interval_budget {n r : ℕ} {u v : Fin r → ℝ} {B : ℝ} (hB : 0 < B)
    (hsep : Pairwise (fun i j => Disjoint (Ioo (u i) (v i)) (Ioo (u j) (v j))))
    (h : ∀ i, (∀ t ∈ Ioo (u i) (v i), ¬ Event n t) →
      (∀ t ∈ Ioo (u i) (v i), ¬ vertical n t) → B ≤ loss n (u i) (v i)) :
    (r:ℝ) ≤ (J n:ℝ) + (V n:ℝ) + L n / B := by
  let e := (event_finite n).toFinset
  let z := (vertical_finite n).toFinset
  let f := fun t => leftRate n t - rightRate n t
  have hf : ∀ t ∈ finiteTurns n, 0 ≤ f t := fun _ ht => (rate_gap_pos ht).le
  have he := sum_parts hsep e (fun _ => 1) (fun _ _ => zero_le_one)
  have hz := sum_parts hsep z (fun _ => 1) (fun _ _ => zero_le_one)
  have hl := sum_parts hsep (finiteTurns n) f hf
  calc
    (r:ℝ) = ∑ _i : Fin r, (1:ℝ) := by simp
    _ ≤ ∑ i, (partSum e (fun _ => 1) (u i) (v i) + partSum z (fun _ => 1) (u i) (v i) +
        partSum (finiteTurns n) f (u i) (v i) / B) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have he₀ : 0 ≤ partSum e (fun _ => 1) (u i) (v i) :=
        partSum_nonneg (fun _ _ => zero_le_one) _ _
      have hz₀ : 0 ≤ partSum z (fun _ => 1) (u i) (v i) :=
        partSum_nonneg (fun _ _ => zero_le_one) _ _
      have hl₀ := div_nonneg (partSum_nonneg hf (u i) (v i)) hB.le
      by_cases hj : ∃ t ∈ Ioo (u i) (v i), Event n t
      · obtain ⟨t,ht,hj⟩ := hj
        have ht' : t ∈ e := (Set.Finite.mem_toFinset _).mpr hj
        exact ((partSum_one ht' ht).trans (le_add_of_nonneg_right hz₀)).trans
          (le_add_of_nonneg_right hl₀)
      by_cases hv : ∃ t ∈ Ioo (u i) (v i), vertical n t
      · obtain ⟨t,ht,hv⟩ := hv
        have ht' : t ∈ z := (Set.Finite.mem_toFinset _).mpr hv
        exact ((partSum_one ht' ht).trans (le_add_of_nonneg_left he₀)).trans
          (le_add_of_nonneg_right hl₀)
      push_neg at hj hv
      have hcost := h i hj hv
      rw [loss_eq_partSum hv] at hcost
      exact ((one_le_div hB).mpr hcost).trans (le_add_of_nonneg_left (add_nonneg he₀ hz₀))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div]
      refine add_le_add (add_le_add ?_ ?_) (div_le_div_of_nonneg_right hl hB.le)
      · rw [J, ncard_eq_toFinset_card _ (event_finite n)]
        simpa using he
      · rw [V, ncard_eq_toFinset_card _ (vertical_finite n)]
        simpa using hz

end Separation.Square.Jump
