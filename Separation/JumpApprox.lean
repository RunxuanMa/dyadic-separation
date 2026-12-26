import Separation.JumpGridError
import Separation.JumpFill
import Separation.JumpScale

/-! # A uniform finite-dimensional approximation without integrals

The calibration constant is obtained by comparing finite packings at
different scales. Its numerical value is immaterial. At normalized spacing s
the target occupancy is s². The error bound remains uniform up to s < 1.
-/
noncomputable section
namespace Separation.Square.Jump
open JumpWeights JumpMesh Filter Set Topology

def Density (ρ : ℝ) : Prop :=
  0 < ρ ∧ ∀ t : ℝ, 0 < t → ∀ P : Finset Plane, Pack t P →
    (∀ Q, Pack t Q → Q.card ≤ P.card) →
    ρ ≤ (P.card:ℝ)*t^2 ∧ (P.card:ℝ)*t^2 ≤ ρ*(1+t)^2

theorem density_exists : ∃ ρ, Density ρ := capacity_density

variable {n : ℕ} {s a b ρ κ : ℝ}

theorem density_room (hd : Density ρ) (hn : 0 < n) (hs : 0 < s) (hs' : s < 1) :
    Room n (s*step ρ n) := by
  have ht := mul_pos hs (step_pos hd.1 hn)
  obtain ⟨P,hp,hm⟩ := largest ht
  obtain ⟨hl,hu⟩ := hd.2 _ ht P hp hm
  exact (mass_bounds hd.1 hn hs hs' hp hl hu).1

def approxConstant (ρ a : ℝ) := 56*Real.sqrt ρ + 2 + 2*(13*Real.sqrt ρ + 1)/a^2

private lemma cost_bound (hn : 2 ≤ n) (ha : 0 < a) (hs : a ≤ s) (hs' : s < 1) :
    let t := s*step ρ n
    26*t + 2/(n:ℝ) + 30*t + 2*(13*t+6/((8*n:ℕ):ℝ))/s^2 ≤
      approxConstant ρ a/Real.sqrt n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0 < (n:ℝ) := by linarith
  have hv : 0 < Real.sqrt n := by positivity
  have hsn : Real.sqrt n ≤ n := by
    exact (Real.sqrt_le_iff.mpr ⟨hx.le,by nlinarith⟩)
  have h1 : (2:ℝ)/n ≤ 2/Real.sqrt n := div_le_div_of_nonneg_left (by norm_num) hv hsn
  have h2 : (6:ℝ)/((8*n:ℕ):ℝ) ≤ 1/Real.sqrt n := by
    rw [div_le_div_iff₀ (by positivity) hv]
    push_cast
    linarith
  have ht : s*step ρ n ≤ Real.sqrt ρ /Real.sqrt n :=
    mul_le_of_le_one_left (by unfold step; positivity) hs'.le
  have h3 := div_le_div₀ (by positivity) (show 2*(13*(s*step ρ n)+6/((8*n:ℕ):ℝ)) ≤
      2*(13*(Real.sqrt ρ/Real.sqrt n)+1/Real.sqrt n) by linarith only [ht,h2])
    (by positivity : 0 < a^2) (pow_le_pow_left₀ ha.le hs 2)
  dsimp only
  calc
    _ ≤ 56*(Real.sqrt ρ / Real.sqrt n) + 2/Real.sqrt n +
        2*(13*(Real.sqrt ρ/Real.sqrt n)+1/Real.sqrt n)/a^2 := by linarith only [ht,h1,h3]
    _ = _ := by unfold approxConstant;ring

/-- Explicit estimate for each n and each s in [a,1). -/
theorem approximation (hd : Density ρ) (hn : 2 ≤ n) (hstep : step ρ n ≤ 1)
    (ha : 0 < a) (hs : a ≤ s) (hs' : s < 1) :
    |scaled n (step ρ n) s - benchmark n (s^2)/s^4| ≤ approxConstant ρ a/Real.sqrt n := by
  have hn₀ : 0 < n := by omega
  have hs₀ := ha.trans_le hs
  have ht := mul_pos hs₀ (step_pos hd.1 hn₀)
  have ht' := (mul_le_of_le_one_left (step_pos hd.1 hn₀).le hs'.le).trans hstep
  obtain ⟨P,hp,hm⟩ := largest ht
  obtain ⟨hl,hu⟩ := hd.2 _ ht P hp hm
  obtain ⟨hr,hfit,hba,hrel⟩ := mass_bounds hd.1 hn₀ hs₀ hs' hp hl hu
  have hc := hn₀.trans_le hfit
  have hps : ∑ i, prob P i = 1 := by
    simp only [prob,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_coe]
    exact mul_inv_cancel₀ (by positivity)
  have h₁ := packing_error hn ht hr hp hm
  have h₂ := fill_error (prob_nonneg _) hps (fun i : P => hp.1 _ i.property) (by positivity)
    hba (by nlinarith) ht ht' hrel
  have h₃ := grid_error ht (show 0 < 8*n by omega) hp hm hc
    (sq_pos_of_pos hs₀) (by nlinarith)
  rw [show s^4 = (s^2)^2 by ring]
  exact (triangle_err h₁ h₂ h₃).trans (cost_bound hn ha hs hs')

/-- For this statement the benchmark is allowed to vary with n. -/
theorem observed_rate (hd : Density ρ) (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hk : 0 < κ)
    (hc : ∀ᶠ n : ℕ in atTop, Bend (fun s => benchmark n (s^2)/s^4) a b κ) :
    Growth (fun n => (observed n (step ρ n) a b).ncard) ∧ Growth (fun n => J n + K n) := by
  have hC : 0 < approxConstant ρ a := by unfold approxConstant;positivity
  have h : Growth (fun n => (observed n (step ρ n) a b).ncard) := by
    apply count_rate hab hk hC
    filter_upwards [hc,eventually_small hd.1,eventually_ge_atTop 2] with n hc' hs hn
    have hn₀ : 0 < n := by omega
    exact square_error_floor hn (step_pos hd.1 hn₀) ha hab
      (density_room hd hn₀ (ha.trans hab) hb) hc'
      (fun _ hx => approximation hd hn hs ha hx.1 (hx.2.trans_lt hb))
  refine ⟨h,?_⟩
  obtain ⟨c,hc',he⟩ := h
  refine ⟨c,hc',?_⟩
  filter_upwards [he,eventually_gt_atTop 0] with n hn hp
  exact hn.trans (Nat.cast_le.mpr (observed_le n (step_pos hd.1 hp)).2)

end Separation.Square.Jump
