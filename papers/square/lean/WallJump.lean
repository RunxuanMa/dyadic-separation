import Minimum

/-! The signed loss in the model direction on crossing a wall. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset

def modelAxis (w v x y : ℤ) := ∑ d ∈ Icc 0 v, spanRad w v x (y-d)

variable {w v : ℤ}

lemma modelApprox (hw : 0 < w) (hv : 0 < v) (hwv : w ≤ 2*v)
    {x y u z : ℤ} (hx : |x-u| ≤ 2) (hy : |y-z| ≤ 2) :
    |axisSum w v x y - modelAxis w v u z| ≤ ((v:ℝ)+1)*8 := by
  rw [axisSum,modelAxis,← sum_sub_distrib]
  apply line_bound hv.le
  intro d _
  exact slice_error hw hv hwv hx (by rwa [sub_sub_sub_cancel_right])

lemma model_tangent (w v x : ℤ) : modelAxis w v x v = modelAxis w v x 0 := by
  unfold modelAxis
  rw [← sum_flip v true (fun d => spanRad w v x (0-d))]
  refine sum_congr rfl fun d _ => ?_
  simp only [flip,if_true,zero_sub,spanRad,Int.cast_neg,neg_div,radial,neg_sq]

lemma model_normal (hw : 0 < w) (hv : 0 < v) {y : ℤ} (hy : 0 ≤ y ∧ y ≤ v) :
    (w:ℝ)*((v:ℝ)+1)*3/10 ≤ modelAxis w v w y - modelAxis w v 0 y := by
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  rw [modelAxis,modelAxis,← sum_sub_distrib,
    show (w:ℝ)*((v:ℝ)+1)*3/10 = ((v:ℝ)+1)*((w:ℝ)*3/10) by ring,
    ← card_line hv.le,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro d hd
  rw [mem_Icc] at hd
  let u := ((y-d:ℤ):ℝ)/v
  have ht : |u| ≤ 1 := by
    unfold u
    rw [abs_div,abs_of_pos hv',div_le_iff₀ hv',one_mul]
    exact_mod_cast (show |y-d| ≤ v by rw [abs_le]; omega)
  have hh : 3/10 ≤ radial 1 u - |u| := by
    have hg := (gap_range (abs_nonneg _) ht).1
    simp only [gap,abs_abs,radial,sq_abs] at hg
    unfold radial; linarith
  simp only [spanRad,sub_self,zero_sub,Int.cast_neg,Int.cast_zero,neg_div,
    div_self hw'.ne',zero_div,radial_zero,radial_flip]
  change _ ≤ (w:ℝ)/2*(radial 1 u - |u|) - (w:ℝ)/2*(|u| - radial 1 u)
  linarith [mul_le_mul_of_nonneg_left hh hw'.le]

lemma model_wrap (hw : 0 < w) (hv : 0 < v) {x y : ℤ}
    (hx : 0 ≤ x ∧ x ≤ w) (hy : 0 ≤ y ∧ y ≤ v) :
    (if x = w then (w:ℝ)*((v:ℝ)+1)*3/10 else 0) ≤
      modelAxis w v x y - modelAxis w v (x%w) (y%v) := by
  have he (a : ℤ) : modelAxis w v a (y%v) = modelAxis w v a y := by
    rcases hy.2.eq_or_lt with h|h
    · rw [h,Int.emod_self,model_tangent]
    rw [Int.emod_eq_of_lt hy.1 h]
  rw [he]
  rcases hx.2.eq_or_lt with h|h
  · rw [h,if_pos rfl,Int.emod_self]
    exact model_normal hw hv hy
  rw [if_neg h.ne,Int.emod_eq_of_lt hx.1 h,sub_self]

variable {j : ℕ}

def modelFlux (j : ℕ) (b : ℝ) (x y : ℤ) :=
  modelAxis (W j) (V j) x y + b*modelAxis (V j) (W j) y x

lemma modelFlux_error (hj : 3 ≤ j) (p : Params j)
    {x y u z : ℤ} (hx : |x-u| ≤ 2) (hy : |y-z| ≤ 2) :
    |flux j (slope j p.t) x y - modelFlux j (slope j p.t) u z| ≤ cornerError j := by
  have hw : 0 < W j := by have := geom_bounds hj; omega
  have hv : 0 < V j := by have := geom_bounds hj; omega
  have h₁ := modelApprox hw hv (dims hj).1 hx hy
  have h₂ := modelApprox hv hw (dims hj).2 hy hx
  rw [flux_axes,modelFlux,add_sub_add_comm,← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul,cornerError,add_comm (((W j:ℝ)+1)*8)]
  exact add_le_add h₁ ((mul_le_of_le_one_left (abs_nonneg _) (p.bRange hj).2.2).trans h₂)

lemma modelFlux_wrap (hj : 3 ≤ j) (p : Params j) {x y : ℤ}
    (hx : 0 ≤ x ∧ x ≤ W j) (hy : 0 ≤ y ∧ y ≤ V j) :
    (if x = W j ∨ y = V j then side j/10 else 0) ≤
    modelFlux j (slope j p.t) x y - modelFlux j (slope j p.t) (x%W j) (y%V j) := by
  have hw : 0 < W j := by have := geom_bounds hj; omega
  have hv : 0 < V j := by have := geom_bounds hj; omega
  have h₁ := model_wrap hw hv hx hy
  have h₂ := model_wrap hv hw hy hx
  have ht := (p.bRange hj).1
  have hp : 0 ≤ slope j p.t := by linarith
  have h₃ := mul_le_mul_of_nonneg_left h₂ hp
  have hw' : (0:ℝ) < W j := by exact_mod_cast hw
  have hv' : (0:ℝ) < V j := by exact_mod_cast hv
  have hh := mul_le_mul_of_nonneg_right ht (show 0 ≤ (V j:ℝ)*((W j:ℝ)+1) by positivity)
  have hs := mul_pos hw' hv'
  unfold modelFlux side
  split_ifs at * <;> first | tauto | linarith

def trialSlope (p : Params j) (m : ℤ) :=
  coeff p * flux j (slope j p.t) (m%W j) (m%V j)

lemma trialSlope_bound (hj : 3 ≤ j) (p : Params j) (m : ℤ) :
    |trialSlope p m| ≤ 800 := by
  have hp := (coeff_bounds hj p).1
  rw [trialSlope,abs_mul,abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left (flux_bound j (p.bRange hj).2.2 _ _) hp.le).trans
    (by linarith [coeffUpper hj p])

lemma advance {w : ℤ} (hw : 0 < w) (m : ℤ) :
    let x := m%w+1
    (0 ≤ x ∧ x ≤ w) ∧ x%w = (m+1)%w ∧ (x=w ↔ w ∣ m+1) := by
  have hl := Int.emod_nonneg m hw.ne'
  have hu := Int.emod_lt_of_pos m hw
  have he : (m%w+1)%w = (m+1)%w := by
    rw [show m%w+1 = m+1+w*(-(m/w)) by linarith [Int.emod_add_mul_ediv m w],
      Int.add_mul_emod_self_left]
  refine ⟨by omega,he,?_⟩
  rw [Int.dvd_iff_emod_eq_zero,← he]
  by_cases h : m%w+1 = w
  · simp [h]
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ m%w+1) (by omega : m%w+1 < w)]; omega

def Controlled (p : Params j) (δ : ℝ) : Prop :=
  ∀ m : ℤ, trialSlope p (m+1) - trialSlope p m ≤ δ ∧
    (¬ InteriorIndex j (m+1) → trialSlope p (m+1) - trialSlope p m ≤ δ-4)

lemma controlled (hj : 3 ≤ j) (p : Params j) {δ : ℝ}
    (he : 2*coeff p*cornerError j ≤ δ) : Controlled p δ := by
  intro m
  have hw : 0 < W j := by have := geom_bounds hj; omega
  have hv : 0 < V j := by have := geom_bounds hj; omega
  obtain ⟨hx,ex,hx'⟩ := advance hw m
  obtain ⟨hy,ey,hy'⟩ := advance hv m
  let x := m%W j+1
  let y := m%V j+1
  have h₁ := (abs_le.mp (modelFlux_error hj p
    (show |m%W j-x| ≤ 2 by unfold x; rw [abs_le]; omega)
    (show |m%V j-y| ≤ 2 by unfold y; rw [abs_le]; omega))).1
  have h₂ := (abs_le.mp (modelFlux_error hj p
    (show |x%W j-x%W j| ≤ 2 by simp) (show |y%V j-y%V j| ≤ 2 by simp))).2
  have hc := (coeff_bounds hj p).1.le
  have h₃ := modelFlux_wrap hj p hx hy
  change (if x = W j ∨ y = V j then side j/10 else 0) ≤
    modelFlux j (slope j p.t) x y - modelFlux j (slope j p.t) (x%W j) (y%V j) at h₃
  have he' : (m+1)%W j = x%W j := ex.symm
  have he'' : (m+1)%V j = y%V j := ey.symm
  unfold trialSlope
  rw [he',he'']
  split at h₃
  · have hl : 40 ≤ coeff p*side j := by linarith [coeff_side hj p,p.amp.1]
    constructor
    · linarith [mul_le_mul_of_nonneg_left h₁ hc,mul_le_mul_of_nonneg_left h₂ hc,
        mul_le_mul_of_nonneg_left h₃ hc]
    · intro _
      linarith [mul_le_mul_of_nonneg_left h₁ hc,mul_le_mul_of_nonneg_left h₂ hc,
        mul_le_mul_of_nonneg_left h₃ hc]
  next h =>
    constructor
    · linarith [mul_le_mul_of_nonneg_left h₁ hc,mul_le_mul_of_nonneg_left h₂ hc,
        mul_le_mul_of_nonneg_left h₃ hc]
    · exact fun hn => False.elim (hn ⟨fun hx => h (.inl (hx'.mpr hx)),fun hy => h (.inr (hy'.mpr hy))⟩)

open Filter

theorem controlled_eventually {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ j in atTop, ∀ p : Params j, Controlled p δ := by
  filter_upwards [eventually_ge_atTop 3,grid_grows (10000/δ)] with j hj h
  intro p
  apply controlled hj
  have hw := (div_le_iff₀ hd).mp h.1
  have hv := (div_le_iff₀ hd).mp h.2.1
  obtain ⟨hm,hk,-⟩ := sizes hj
  have hs : 200*cornerError j ≤ δ*side j := by
    unfold cornerError side
    linarith [mul_le_mul_of_nonneg_right hw (show (0:ℝ) ≤ V j by linarith),
      mul_le_mul_of_nonneg_right hv (show (0:ℝ) ≤ W j by linarith)]
  have hc : coeff p*side j ≤ 100 := by linarith [coeff_side hj p,p.amp.2]
  apply le_of_mul_le_mul_right _ (side_pos hj)
  linarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ cornerError j by unfold cornerError; linarith)]

end Separation.Square.InfiniteJumps.Grid
