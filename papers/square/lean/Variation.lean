import Sparse

/-! Bounded variation of a projected direction along either coordinate line. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset

def axis (x y : ℝ) := x / Real.sqrt (x^2+y^2)

lemma axis_pos {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : 0 ≤ axis x y :=
  div_nonneg hx (Real.sqrt_nonneg _)

lemma axis_abs (x y : ℝ) : |axis x y| ≤ 1 := by
  have hx := Real.sqrt_le_sqrt (show x^2 ≤ x^2+y^2 by nlinarith)
  rw [Real.sqrt_sq_eq_abs] at hx
  unfold axis
  rcases (Real.sqrt_nonneg (x^2+y^2)).eq_or_lt with h|h
  · rw [← h]; norm_num
  rw [abs_div,abs_of_pos h,div_le_iff₀ h,one_mul]; exact hx

lemma axis_neg (x y : ℝ) : axis (-x) y = -axis x y := by
  simp [axis,neg_div]

lemma axis_inc' {x z : ℝ} (hx : 0 ≤ x) (h : x ≤ z) (y : ℝ) :
    axis x y ≤ axis z y := by
  rcases hx.eq_or_lt with h₀|h₀
  · rw [← h₀,show axis 0 y = 0 by simp [axis]]
    exact axis_pos (hx.trans h) y
  have hz := h₀.trans_le h
  unfold axis
  rw [div_le_div_iff₀ (by positivity) (by positivity),← sq_le_sq₀ (by positivity) (by positivity),
    mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h 2) (sq_nonneg y)]

lemma axis_inc {x z : ℝ} (h : x ≤ z) (y : ℝ) : axis x y ≤ axis z y := by
  rcases le_total 0 x with hx|hx
  · exact axis_inc' hx h y
  rcases le_total z 0 with hz|hz
  · have he := axis_inc' (neg_nonneg.mpr hz) (neg_le_neg h) y
    rwa [axis_neg,axis_neg,neg_le_neg_iff] at he
  have he := axis_pos (neg_nonneg.mpr hx) y
  rw [axis_neg] at he; linarith [axis_pos hz y]

lemma transverse {x z : ℝ} (h : x^2 ≤ z^2) (y : ℝ) :
    |axis y z| ≤ |axis y x| := by
  by_cases hy : y = 0
  · simp [axis,hy]
  have h₁ : 0 < Real.sqrt (y^2+x^2) := by positivity
  have h₂ := Real.sqrt_le_sqrt (add_le_add_left h (y^2))
  simp only [axis,abs_div,abs_of_pos h₁,abs_of_pos (h₁.trans_le h₂)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) h₁ h₂

def rise (x y : ℝ) := if x ≤ 0 then |axis y x| else 2 - |axis y x|

lemma rise_bound (x y : ℝ) : |rise x y| ≤ 2 := by
  unfold rise; split <;> rw [abs_le] <;> constructor <;>
    linarith [axis_abs y x,abs_nonneg (axis y x)]

lemma rise_inc {x z : ℝ} (h : x ≤ z) (y : ℝ) :
    |axis y z - axis y x| ≤ rise z y - rise x y := by
  have he : |axis y z - axis y x| = abs (|axis y z| - |axis y x|) := by
    rcases le_total 0 y with hy|hy
    · rw [abs_of_nonneg (axis_pos hy z),abs_of_nonneg (axis_pos hy x)]
    have h₁ := axis_pos (neg_nonneg.mpr hy) z
    have h₂ := axis_pos (neg_nonneg.mpr hy) x
    rw [axis_neg,neg_nonneg] at h₁ h₂
    rw [abs_of_nonpos h₁,abs_of_nonpos h₂,neg_sub_neg,abs_sub_comm]
  rw [he,abs_le,rise,rise]
  split_ifs with hz hx hx
  · constructor <;> linarith [transverse (show z^2 ≤ x^2 by nlinarith) y]
  · linarith
  · constructor <;> linarith [axis_abs y x,axis_abs y z]
  · constructor <;> linarith [transverse (show x^2 ≤ z^2 by nlinarith) y]

def varAxis (x y : ℝ) := axis x y + rise x y

lemma varAxis_abs (x y : ℝ) : |varAxis x y| ≤ 3 := by
  unfold varAxis
  exact (abs_add_le _ _).trans (by linarith [axis_abs x y,rise_bound x y])

lemma total_variation {x z a b : ℝ} (h : x ≤ z) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (y : ℝ) : |a*axis z y + b*axis y z - (a*axis x y + b*axis y x)| ≤
      varAxis z y - varAxis x y := by
  rw [show a*axis z y + b*axis y z - (a*axis x y + b*axis y x) =
      a*(axis z y-axis x y) + b*(axis y z-axis y x) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have h₁ := mul_le_of_le_one_left (abs_nonneg (axis z y-axis x y)) ha
  have h₂ := mul_le_of_le_one_left (abs_nonneg (axis y z-axis y x)) hb
  rw [abs_of_nonneg (sub_nonneg.mpr (axis_inc h y))] at h₁ ⊢
  unfold varAxis; linarith [rise_inc h y]

def Regular (f : ℤ → ℝ) : Prop :=
  (∀ i, |f i| ≤ 2) ∧ ∃ g : ℤ → ℝ, (∀ i, |g i| ≤ 3) ∧
    ∀ i, |f i - f (i-2)| ≤ g i - g (i-2)

lemma proj_axes (b x y : ℝ) : proj b x y = axis x y + b * axis y x := by
  unfold proj axis
  rw [add_comm (y^2)]
  ring

lemma reg_horiz {j : ℕ} (hj : 3 ≤ j) {b : ℝ} (hb : |b| ≤ 1) (a l : ℤ) :
    Regular (fun i => gated j b (i-a) l) := by
  let x := fun i : ℤ => ((i-a:ℤ):ℝ)/W j
  let y := (l:ℝ)/V j
  refine ⟨fun _ => gated_abs j hb _ _,fun i => varAxis (x i) y,fun _ => varAxis_abs _ _,?_⟩
  intro i
  have he : (i-2-a-l)%2 = (i-a-l)%2 := by omega
  have hx : x (i-2) ≤ x i := by
    have hw := (sizes hj).1
    exact div_le_div_of_nonneg_right (by push_cast; linarith) (by linarith)
  have h := total_variation hx (by norm_num : |(1:ℝ)| ≤ 1) hb y
  simp only [gated,he,ray,proj_axes,one_mul] at h ⊢
  split
  · exact h
  rw [sub_self,abs_zero]
  exact (abs_nonneg _).trans h

lemma reg_vert {j : ℕ} (hj : 3 ≤ j) {b : ℝ} (hb : |b| ≤ 1) (a l : ℤ) :
    Regular (fun i => gated j b l (i-a)) := by
  let x := fun i : ℤ => ((i-a:ℤ):ℝ)/V j
  let y := (l:ℝ)/W j
  refine ⟨fun _ => gated_abs j hb _ _,fun i => varAxis (x i) y,fun _ => varAxis_abs _ _,?_⟩
  intro i
  have he : (l-(i-2-a))%2 = (l-(i-a))%2 := by omega
  have hx : x (i-2) ≤ x i := by
    have hv := (sizes hj).2.1
    exact div_le_div_of_nonneg_right (by push_cast; linarith) (by linarith)
  have h := total_variation hx hb (by norm_num : |(1:ℝ)| ≤ 1) y
  simp only [gated,he,ray,proj_axes,one_mul] at h ⊢
  split
  · rw [add_comm (b*axis (x i) y),add_comm (b*axis (x (i-2)) y)] at h
    exact h
  rw [sub_self,abs_zero]
  exact (abs_nonneg _).trans h

theorem Regular.variation {f : ℤ → ℝ} (h : Regular f) {n : ℤ} (hn : 0 ≤ n) :
    ∑ i ∈ Icc 0 n, |f i - f (i-2)| ≤ 12 := by
  obtain ⟨g,hg,he⟩ := h.2
  apply (sum_le_sum (fun i _ => he i)).trans
  rw [sum_sub_distrib,← neg_sub,translate_two hn]
  linarith [(abs_le.mp (border_bound n g 3 (fun i _ => hg i))).1]

end Separation.Square.InfiniteJumps.Grid
