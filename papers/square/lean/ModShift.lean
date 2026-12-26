import ModMass

/-! Small mean error for one long rotation propagates to all phase shifts. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {B D ε : ℝ}

def modDrift (p : Params j) (f : ℤ → ℝ) (t : ℤ) :=
  ∑ i ∈ residues (P j), miss p.A (primitive p f (i+t)-primitive p f i)

lemma modDrift_zero (p : Params j) (f : ℤ → ℝ) : modDrift p f 0 = 0 := by
  simp [modDrift,miss]

lemma modDrift_per (hj : 3 ≤ j) (p : Params j) (hf : Cyclic (P j) f) (t z : ℤ) :
    modDrift p f (t+P j*z) = modDrift p f t := by
  unfold modDrift
  refine sum_congr rfl fun i _ => ?_
  rw [← add_assoc,prim_period hj p hf,add_sub_right_comm,miss_translate (amp_pos p)]

lemma modDrift_step (p : Params j) (f : ℤ → ℝ) (t s : ℤ) :
    |modDrift p f (t+s)-modDrift p f t| ≤
    ∑ i ∈ residues (P j), miss p.A (primitive p f (i+t+s)-primitive p f (i+t)) := by
  rw [modDrift,modDrift,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [← add_assoc]
  simpa only [sub_sub_sub_cancel_right] using miss_diff (amp_pos p)
    (primitive p f (i+t+s)-primitive p f i) (primitive p f (i+t)-primitive p f i)

lemma Challenger.modDrift_unit (h : Challenger p B f) (t : ℤ) :
    |modDrift p f (t+1)-modDrift p f t| ≤ 1000*B^2 := by
  apply (modDrift_step p f t 1).trans
  have hh (i : ℤ) : miss p.A (primitive p f (i+t+1)-primitive p f (i+t)) ≤
      |density p f (i+t)| := by
    rw [prim_step]; simpa using miss_min (amp_pos p) (density p f (i+t)) 0
  apply (sum_le_sum (fun i _ => hh i)).trans
  rw [sum_shift (p_pos j) (h.per.absD p)]
  exact h.d_total

lemma Challenger.modDrift_rot (h : Challenger p B f) (t : ℤ) :
    |modDrift p f (t+Y j)-modDrift p f t| ≤
      ∑ i ∈ residues (P j), |losses p f i| := by
  apply (modDrift_step p f t (Y j)).trans
  have hh (i : ℤ) : miss p.A (primitive p f (i+t+Y j)-primitive p f (i+t)) ≤
      |losses p f (i+t)| := by
    rw [prim_window]
    exact (miss_min (amp_pos p) _ _).trans (windowLevel_error h.size p f (i+t))
  apply (sum_le_sum (fun i _ => hh i)).trans
  exact (sum_shift (p_pos j) (show Cyclic (P j) (fun i => |losses p f i|) by
    intro i l hi; dsimp; rw [h.per.losses p _ _ hi]) t).le

theorem modDrift_small (hb : 100 ≤ B) (D : ℝ) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (p : Params j) (f : ℤ → ℝ), Challenger p B f →
      expense p f ≤ D → ∀ t, modDrift p f t ≤ ε*P j := by
  have hB : 0 < B := by linarith
  let η := ε/(1000*B^2)
  have hy : 0 < η := by unfold η; positivity
  have heq : η*(1000*B^2) = ε := by unfold η; field_simp
  obtain ⟨a,ha⟩ := phase_cover (show 0 < η/4 by positivity)
  have hd : 0 < ε/(2*((a:ℝ)+1)) := by positivity
  filter_upwards [ha,absorb_period (2*(a:ℝ)) (show 0 < η/4 by positivity),
    penalty_small hb D hd] with j hh ht hl
  intro p f hc h t
  have hpair : stepPair j 1 (Y j) := .inl ⟨rfl,rfl⟩
  obtain ⟨d,z,u,hz,hd',hu,hu'⟩ := hpair.cover hh ht 0 t
  have hd'' : |(d:ℝ)| ≤ (a:ℝ)+1 := by
    have hh' : |(d:ℝ)| ≤ a := by exact_mod_cast hd'
    linarith
  have h₁ := (abs_le.mp (iterate_shift _ _ _ hc.modDrift_unit (0+d*Y j+P j*z) u)).2
  rw [mul_one,← hz,modDrift_per hc.size p hc.per,abs_of_nonneg
    (by exact_mod_cast hu : (0:ℝ) ≤ u)] at h₁
  have h₂ := (abs_le.mp (iterate_shift _ _ _ hc.modDrift_rot 0 d)).2
  rw [modDrift_zero] at h₂
  have h₃ := hl p f hc h
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h₃
  have hn := sum_nonneg (s := residues (P j)) (fun i _ => abs_nonneg (losses p f i))
  linarith [mul_le_mul_of_nonneg_right hd'' hn,
    mul_le_mul_of_nonneg_right hu' (sq_nonneg B),congrArg (fun c => c*(P j:ℝ)) heq]

def AlmostLevels (p : Params j) (f : ℤ → ℝ) (b ε : ℝ) : Prop :=
  ∑ i ∈ residues (P j), miss p.A (primitive p f i-b) ≤ ε*P j

lemma anchor_of_shifts (hj : 3 ≤ j) (p : Params j) (hf : Cyclic (P j) f)
    (h : ∀ t, modDrift p f t ≤ ε*P j) :
    ∃ b : ℝ, AlmostLevels p f b ε := by
  have hm := sum_le_sum (s := residues (P j)) (fun t _ => h t)
  unfold modDrift at hm
  rw [sum_comm] at hm
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le ⟨_,res_emod (p_pos j) 0⟩ hm
  refine ⟨primitive p f i,?_⟩
  unfold AlmostLevels
  rw [← sum_shift (p_pos j) (prim_mod hj p hf (primitive p f i)) i]
  simpa only [add_comm i] using hi

theorem almost_levels (hb : 100 ≤ B) (D : ℝ) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (p : Params j) (f : ℤ → ℝ), Challenger p B f →
      expense p f ≤ D → ∃ b : ℝ, AlmostLevels p f b ε := by
  filter_upwards [modDrift_small hb D he] with j h
  intro p f hc hd
  exact anchor_of_shifts hc.size p hc.per (h p f hc hd)

end Separation.Square.InfiniteJumps.Grid
