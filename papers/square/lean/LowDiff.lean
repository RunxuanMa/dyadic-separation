import Clip

/-! Variation after selecting windows containing at most one rounded jump. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {s : Stairs j} {v : ℤ → ℝ} {M ε : ℝ}

def lowDiff (s : Stairs j) (v : ℤ → ℝ) (t i : ℤ) :=
  if s.q (i+t) ≤ s.q i+1 then inc v i t else 0

def lowNeg (s : Stairs j) (v : ℤ → ℝ) (t i : ℤ) := deficit (lowDiff s v t i)

def Limited (j : ℕ) (v : ℤ → ℝ) (M : ℝ) :=
  Cyclic (P j) v ∧ (∀ i, |v i| ≤ M) ∧ phaseTV j v ≤ 20*M

lemma Limited.cap (h : Limited j v M) (t i : ℤ) : |inc v i t| ≤ 2*M :=
  (abs_sub _ _).trans (by linarith [h.2.1 (i+t),h.2.1 i])

lemma Limited.nonneg (h : Limited j v M) : 0 ≤ M := (abs_nonneg _).trans (h.2.1 0)

lemma Limited.ld_cap (h : Limited j v M) (s : Stairs j) (t i : ℤ) :
    |lowDiff s v t i| ≤ 2*M := by
  unfold lowDiff; split
  · exact h.cap _ _
  simp; linarith [h.nonneg]

lemma lowDiff_per (s : Stairs j) (hp : Cyclic (P j) v) (t : ℤ) :
    Cyclic (P j) (lowDiff s v t) := by
  rintro i l ⟨z,hz⟩
  rw [lowDiff,lowDiff,inc,inc,hp i l ⟨z,hz⟩,hp (i+t) (l+t)
    ⟨z,by rw [add_sub_add_right_eq_sub,hz]⟩,show i=l+P j*z by linarith,
    add_right_comm l (P j*z),s.period,s.period]
  split_ifs <;> first | rfl | omega

lemma lowNeg_per (s : Stairs j) (hp : Cyclic (P j) v) (t : ℤ) :
    Cyclic (P j) (lowNeg s v t) := by
  intro i l hi
  unfold lowNeg; rw [lowDiff_per s hp t _ _ hi]

def levelVar (s : Stairs j) (v : ℤ → ℝ) (M : ℝ) (i : ℤ) :=
  |v (i+1)-v i| + 4*M*s.wt i

lemma Limited.levelVar_sum (h : Limited j v M) (s : Stairs j) :
    phaseMass j (levelVar s v M) ≤ 36*M := by
  unfold phaseMass levelVar
  rw [sum_add_distrib,← mul_sum,s.wt_total]
  have hv := h.2.2
  unfold phaseTV at hv
  linarith

lemma levelVar_per (s : Stairs j) (hp : Cyclic (P j) v) (M : ℝ) :
    Cyclic (P j) (levelVar s v M) := by
  intro i l hi
  unfold levelVar
  rw [hp _ _ hi,hp (i+1) (l+1) (by rwa [add_sub_add_right_eq_sub]),s.wt_per _ _ hi]

lemma Limited.step (h : Limited j v M) (s : Stairs j) (i : ℤ) :
    |v (i+1)-v i| ≤ levelVar s v M i :=
  le_add_of_nonneg_right (mul_nonneg (by linarith [h.nonneg]) (s.wt_nn i))

lemma Limited.fee (h : Limited j v M) (s : Stairs j) {i : ℤ}
    (hi : s.q (i+1) ≠ s.q i) : 4*M ≤ levelVar s v M i := by
  unfold levelVar
  linarith [mul_le_mul_of_nonneg_left (s.wt_pos hi) h.nonneg,abs_nonneg (v (i+1)-v i)]

lemma Limited.var_nn (h : Limited j v M) (s : Stairs j) (i : ℤ) : 0 ≤ levelVar s v M i :=
  (abs_nonneg _).trans (h.step s i)

lemma Limited.ld_step (h : Limited j v M) (s : Stairs j) (t i : ℤ) :
    |lowDiff s v t (i+1)-lowDiff s v t i| ≤ levelVar s v M i + levelVar s v M (i+t) := by
  have hb := (abs_sub (lowDiff s v t (i+1)) (lowDiff s v t i)).trans
    (add_le_add (h.ld_cap _ _ _) (h.ld_cap _ _ _))
  by_cases ha : s.q (i+1) = s.q i
  · by_cases hc : s.q (i+t+1) = s.q (i+t)
    · unfold lowDiff inc
      rw [show i+1+t=i+t+1 by ring,ha,hc]
      split
      · rw [abs_le]; constructor <;> linarith [abs_le.mp (h.step s i),abs_le.mp (h.step s (i+t))]
      rw [sub_self,abs_zero]; exact add_nonneg (h.var_nn s _) (h.var_nn s _)
    linarith [h.fee s hc,h.var_nn s i]
  linarith [h.fee s ha,h.var_nn s (i+t)]

lemma Limited.ld_widen (h : Limited j v M) (s : Stairs j) (t i : ℤ) :
    |lowDiff s v (t+1) i-lowDiff s v t i| ≤ levelVar s v M (i+t) := by
  by_cases hc : s.q (i+t+1) = s.q (i+t)
  · unfold lowDiff inc
    rw [← add_assoc,hc]
    split
    · rw [sub_sub_sub_cancel_right]; exact h.step _ _
    rw [sub_self,abs_zero]; exact h.var_nn _ _
  exact (abs_sub _ _).trans ((add_le_add (h.ld_cap _ _ _) (h.ld_cap _ _ _)).trans
    (by linarith [h.fee s hc]))

lemma Limited.ld_variation (h : Limited j v M) (s : Stairs j) (t : ℤ) :
    phaseTV j (lowDiff s v t) ≤ 72*M := by
  apply (sum_le_sum (s := residues (P j)) (fun i _ => h.ld_step s t i)).trans
  rw [sum_add_distrib,sum_shift (p_pos j) (levelVar_per s h.1 M)]
  have hh := h.levelVar_sum s
  unfold phaseMass at hh; linarith

lemma Limited.neg_variation (h : Limited j v M) (s : Stairs j) (t : ℤ) :
    phaseTV j (lowNeg s v t) ≤ 72*M :=
  (sum_le_sum (fun _ _ => deficit_diff _ _)).trans (h.ld_variation s t)

lemma Limited.neg_widen (h : Limited j v M) (s : Stairs j) :
    phaseMass j (lowNeg s v (Y j)) ≤ phaseMass j (lowNeg s v (X j)) + 36*M := by
  have hh (i : ℤ) : lowNeg s v (Y j) i ≤ lowNeg s v (X j) i + levelVar s v M (i+Y j) := by
    unfold lowNeg; rw [← diag_step]
    linarith [(abs_le.mp ((deficit_diff _ _).trans (h.ld_widen s (Y j) i))).1]
  apply (sum_le_sum (s := residues (P j)) (fun i _ => hh i)).trans
  rw [sum_add_distrib,sum_shift (p_pos j) (levelVar_per s h.1 M)]
  exact add_le_add le_rfl (h.levelVar_sum s)

end Separation.Square.InfiniteJumps.Grid
