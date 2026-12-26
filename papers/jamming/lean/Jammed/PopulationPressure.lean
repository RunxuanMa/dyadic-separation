import Jammed.PopulationGibbs
import Jammed.PopulationGaps

/-! # Strict supporting lines of the log partition function -/

noncomputable section
namespace Jammed.Population.Entropy
open Finset

variable {α : Type*} {w : α → ℕ} {Q : ℕ}

structure Extremes (w : α → ℕ) (Q : ℕ) : Prop where
  pos : 0 < Q
  lo : ∃ a, w a = 0
  hi : ∃ a, w a = Q
  bound : ∀ a, w a ≤ Q

theorem cavity_extremes : Extremes Gaps.weight 7 := by
  obtain ⟨b⟩ : Nonempty (Gaps.Pattern 5) := Fintype.card_pos_iff.mp
    (by rw [Gaps.card_six]; decide)
  refine ⟨by decide,⟨.inl (),rfl⟩,⟨.inr (.inr (.inr (.inr (.inr b)))),rfl⟩,?_⟩
  rintro (_|p|p|p|p|p) <;> simp [Gaps.weight]

variable [Fintype α]

theorem Extremes.bounds (h : Extremes w Q) (θ : ℝ) : 0 < slope w θ ∧ slope w θ < Q := by
  obtain ⟨a,ha⟩ := h.lo
  obtain ⟨b,hb⟩ := h.hi
  haveI : Nonempty α := ⟨a⟩
  have hQ : 0 < (Q:ℝ) := by exact_mod_cast h.pos
  unfold slope mean
  constructor
  · refine sum_pos' (fun i _ => mul_nonneg (gibbs_nonneg w θ i) (Nat.cast_nonneg _))
      ⟨b,mem_univ _,?_⟩
    rw [hb]
    exact mul_pos (gibbs_pos w θ b) hQ
  · have hlt : (∑ i, gibbs w θ i * (w i:ℝ)) < ∑ i, gibbs w θ i * (Q:ℝ) := by
      refine sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (h.bound i)) (gibbs_nonneg w θ i)) ⟨a,mem_univ _,?_⟩
      rw [ha,Nat.cast_zero]
      exact mul_lt_mul_of_pos_left hQ (gibbs_pos w θ a)
    rwa [← sum_mul,gibbs_sum,one_mul] at hlt

/-- The tilt giving a prescribed mean uniquely minimizes the dual expression. -/
theorem Extremes.tangent (h : Extremes w Q) {θ η : ℝ} (hne : θ ≠ η) :
    pressure w θ + slope w θ*(η-θ) < pressure w η := by
  obtain ⟨a,ha⟩ := h.lo
  obtain ⟨b,hb⟩ := h.hi
  haveI : Nonempty α := ⟨a⟩
  let y (i : α) := (w i:ℝ)*(η-θ) - (pressure w η - pressure w θ)
  have hn : ∃ i, y i ≠ 0 := by
    by_contra! hn
    have h₁ := hn a
    have h₂ := hn b
    simp only [y,ha,hb,Nat.cast_zero,zero_mul] at h₁ h₂
    have hQ : 0 < (Q:ℝ) := by exact_mod_cast h.pos
    exact hne (sub_eq_zero.mp ((mul_eq_zero.mp
      (show (Q:ℝ)*(η-θ) = 0 by linarith only [h₁,h₂])).resolve_left hQ.ne')).symm
  have he (i : α) : gibbs w η i = gibbs w θ i * Real.exp (y i) := by
    unfold gibbs y
    rw [← Real.exp_add]
    congr 1
    ring
  have hlt : (∑ i, gibbs w θ i * (y i+1)) < ∑ i, gibbs w η i := by
    apply sum_lt_sum
    · intro i _
      rw [he i]
      exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (gibbs_nonneg w θ i)
    · obtain ⟨i,hi⟩ := hn
      refine ⟨i,mem_univ i,?_⟩
      rw [he i]
      exact mul_lt_mul_of_pos_left (Real.add_one_lt_exp hi) (gibbs_pos w θ i)
  have hf (i : α) : gibbs w θ i * (y i + 1) =
      gibbs w θ i * (w i:ℝ) * (η-θ) - gibbs w θ i * (pressure w η - pressure w θ)
      + gibbs w θ i := by unfold y; ring
  simp only [hf,sum_add_distrib,sum_sub_distrib,← sum_mul,gibbs_sum] at hlt
  unfold slope mean
  linarith only [hlt]

theorem Extremes.strictMono (h : Extremes w Q) : StrictMono (slope w) := by
  intro θ η hlt
  have h₁ := h.tangent hlt.ne
  have h₂ := h.tangent hlt.ne'
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr hlt).le
  linarith only [h₁,h₂]

end Jammed.Population.Entropy
