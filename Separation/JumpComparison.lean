import Separation.JumpApprox

/-! # Uniform comparison of normalized values across populations

A single largest strict packing at spacing `1/n` compares the two auxiliary
grids with an error of order `1/n`. The approximation of the original
values then gives a uniform comparison of order `1/√n`.
-/
noncomputable section
namespace Separation.Square.Jump
open JumpWeights Filter

private lemma common_grid {n k : ℕ} {s : ℝ} {P : Finset Plane}
    (hn : 0 < n) (hnk : n ≤ k) (hs : 1/2 ≤ s) (hs' : s < 1)
    (hp : Pack (1/(n:ℝ)) P) (hmax : ∀ Q, Pack (1/(n:ℝ)) Q → Q.card ≤ P.card)
    (hc : 0 < P.card) :
    |optimum (fun i : P => i.val) (prob P) (s^2) / (s^2)^2 -
      benchmark k (s^2)/s^4| ≤ 112/(n:ℝ) := by
  have hk := hn.trans_le hnk
  have hs₀ : 0 < s := by linarith
  have hsq : 1/4 ≤ s^2 := by nlinarith
  have h6 : 6/((8*k:ℕ):ℝ) ≤ 1/(n:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hnk' : (n:ℝ) ≤ k := by exact_mod_cast hnk
    push_cast
    linarith
  have h := grid_error (by positivity : 0 < 1/(n:ℝ)) (show 0 < 8*k by positivity)
    hp hmax hc (sq_pos_of_pos hs₀) (pow_le_one₀ hs₀.le hs'.le)
  rw [show s^4 = (s^2)^2 by ring]
  refine h.trans ((div_le_iff₀ (by positivity)).mpr ?_)
  rw [show 112/(n:ℝ) = 112*(1/(n:ℝ)) by ring]
  linarith only [h6,mul_le_mul_of_nonneg_left hsq (show 0 ≤ 1/(n:ℝ) by positivity)]

theorem benchmark_comparison {n m : ℕ} {s : ℝ}
    (hn : 0 < n) (hnm : n ≤ m) (hs : 1/2 ≤ s) (hs' : s < 1) :
    |benchmark n (s^2)/s^4 - benchmark m (s^2)/s^4| ≤ 224/(n:ℝ) := by
  obtain ⟨P,hp,hmax⟩ := largest (by positivity : 0 < 1/(n:ℝ))
  have hc : 0 < P.card := by
    have h : Pack (1/(n:ℝ)) {0} := by simp [Pack,Inside]
    simpa using hmax _ h
  have h₁ := common_grid hn le_rfl hs hs' hp hmax hc
  have h₂ := common_grid hn hnm hs hs' hp hmax hc
  rw [show 224/(n:ℝ) = 2*(112/(n:ℝ)) by ring]
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

theorem scaled_comparison {ρ A : ℝ} (hd : Density ρ) (hA : 1/2 < A) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → ∀ s : ℝ, A ≤ s → s < 1 →
    |scaled n (step ρ n) s - scaled m (step ρ m) s| ≤ E / Real.sqrt n := by
  have hA₀ : 0 < A := by linarith
  have hC : 0 < approxConstant ρ A := by unfold approxConstant; positivity
  refine ⟨2*approxConstant ρ A + 224,by positivity,?_⟩
  filter_upwards [eventually_small hd.1,eventually_ge_atTop 2] with n ht hn
  intro m hnm s hs hs'
  have hn₀ : 0 < n := by omega
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hsn : Real.sqrt n ≤ n := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have hnm' : Real.sqrt n ≤ Real.sqrt m := Real.sqrt_le_sqrt (by exact_mod_cast hnm)
  have htm : step ρ m ≤ 1 :=
    (div_le_div_of_nonneg_left (Real.sqrt_nonneg ρ) (by positivity) hnm').trans ht
  have h₁ := approximation hd hn ht hA₀ hs hs'
  have h₂ := benchmark_comparison hn₀ hnm (hA.le.trans hs) hs'
  have h₃ := approximation hd (hn.trans hnm) htm hA₀ hs hs'
  rw [abs_sub_comm] at h₃
  refine (triangle_err h₁ h₂ h₃).trans ?_
  have he := div_le_div_of_nonneg_left hC.le (by positivity) hnm'
  have he' := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 224) (by positivity) hsn
  rw [add_div,mul_div_assoc]
  linarith only [he,he']

end Separation.Square.Jump
