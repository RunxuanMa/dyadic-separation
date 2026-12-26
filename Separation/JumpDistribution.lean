import Separation.JumpMassLower

/-! # A two-sided local distribution law for supported slope changes

Uniformity includes moving windows of arbitrary length. A single event
contributes at most a constant times the inverse fourth root of n.
-/
noncomputable section
namespace Separation.Square.Jump
open JumpMesh Filter Set Topology

structure Distribution (ρ A D a b c M : ℝ) : Prop where
  start : 1/2 < A
  left : A < a
  length : a < b
  right : b < D
  stop : D < 1
  rate : 0 < c
  upper : 0 < M
  large : ∀ᶠ n : ℕ in atTop, ∀ u v : ℝ, a ≤ u → u < v → v ≤ b →
    let P := jumpMass ρ n A D u v
    let Q := turnMass ρ n A D u v
    0 ≤ P ∧ 0 ≤ Q ∧
    P ≤ ((eventsOn n (spacingWindow ρ n u v)).card:ℝ)*(M/root n) ∧
    c*(v-u) - M/root n ≤ P+Q ∧ P+Q ≤ M*((v-u)+1/root n)

variable {ρ A D a b c M δ : ℝ}

lemma interior_exists (h : A < D) (hδ : 0 < δ) :
    ∃ a b : ℝ, A < a ∧ a < b ∧ b < D ∧ ∀ᶠ n : ℕ in atTop, Interior n A D a b δ := by
  let a := (A+D)/2
  let r := min ((D-A)/4) δ
  have hr : 0 < r := lt_min (by linarith) hδ
  have hr' : r ≤ (D-A)/4 := min_le_left _ _
  have ha : a = (A+D)/2 := rfl
  refine ⟨a,a+r,by linarith,by linarith,by linarith,?_⟩
  filter_upwards [root_top.eventually (eventually_ge_atTop (2/r)),eventually_gt_atTop 0]
    with n hn hn'
  refine ⟨by linarith,?_,by linarith [show r ≤ δ from min_le_right _ _],by linarith,by linarith⟩
  rw [← mul_div_assoc,div_le_iff₀ (by unfold root;positivity)]
  linarith only [(div_le_iff₀ hr).mp hn]

theorem distribution_of_shape {κ C H : ℝ} (hA : 1/2 < A)
    (ha : A < a) (hab : a < b) (hb : b < D) (hD : D < 1)
    (hk : 0 < κ) (hC : 0 < C) (hH : 0 < H)
    (hh : ∀ᶠ n : ℕ in atTop, Shape n (step ρ n) A D κ C H δ ∧ Interior n A D a b δ) :
    Distribution ρ A D a b (κ/4) (κ+6*C+8*H) := by
  let M := κ+6*C+8*H
  have hM : 0 < M := by unfold M;positivity
  refine ⟨hA,ha,hab,hb,hD,by positivity,hM,?_⟩
  filter_upwards [hh] with n hn
  obtain ⟨h,h₃⟩ := hn
  intro u v hu huv hv P Q
  have hn' : 0 < n := by have := h.many;omega
  have hroot : 0 < root n := by unfold root;positivity
  have hstep := h.pos
  obtain ⟨hp,hq,he⟩ := (h.narrow h₃).bounds hn' hstep hH hu hv
  refine ⟨div_nonneg (mul_nonneg hp hstep.le) (sq_nonneg _),
    div_nonneg (mul_nonneg hq hstep.le) (sq_nonneg _),
    he.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by linarith) hroot.le) (Nat.cast_nonneg _)),?_⟩
  dsimp only [P,Q,jumpMass,turnMass,spacingWindow]
  rw [← add_div,← add_mul]
  constructor
  · exact le_trans (sub_le_sub_left (div_le_div_of_nonneg_right
      (show κ+6*C ≤ M by unfold M;linarith) hroot.le) _) (h.sum_lower h₃ hu huv hv)
  refine (h.sum_upper h₃ hu huv hv).trans ?_
  have hp' := sub_pos.mpr huv
  exact mul_le_mul (by linarith) (by linarith) (by positivity) hM.le

theorem distribution_exists (hd : Density ρ) :
    ∃ A D a b c M : ℝ, Distribution ρ A D a b c M := by
  obtain ⟨A,D,κ,C,hA,hAD,hD,hk,hC,hcurve⟩ := curve_exists hd
  obtain ⟨H,δ,hH,hδ,hce⟩ := ceiling_exists hd hA hD hC
  obtain ⟨a,b,ha,hab,hb,hi⟩ := interior_exists hAD hδ
  refine ⟨A,D,a,b,_,_,distribution_of_shape (δ := δ) hA ha hab hb hD hk hC hH (by
    filter_upwards [hcurve,hce,hi,eventually_ge_atTop 2] with n h₁ h₂ h₃ hn
    have hn' : 0 < n := by omega
    exact ⟨⟨hn,step_pos hd.1 hn',by linarith,density_room hd hn' (by linarith) hD,
      hk,hC,hH,h₁,h₂⟩,h₃⟩)⟩

end Separation.Square.Jump
