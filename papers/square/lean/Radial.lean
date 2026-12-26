import BorderError

/-! One-coordinate supporting lines and the two-step source boundary. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

def radial (x y : ℝ) := Real.sqrt (x^2+y^2)

lemma radial_sq (x y : ℝ) : radial x y ^ 2 = x^2+y^2 := Real.sq_sqrt (by positivity)
lemma radial_nn (x y : ℝ) : 0 ≤ radial x y := Real.sqrt_nonneg _
lemma radial_flip (x y : ℝ) : radial (-x) y = radial x y := by simp [radial]
lemma radial_swap (x y : ℝ) : radial x y = radial y x := by unfold radial; rw [add_comm]
lemma radial_zero (x : ℝ) : radial 0 x = |x| := by simp [radial,Real.sqrt_sq_eq_abs]

lemma radial_dot (x y a b : ℝ) : x*a+y*b ≤ radial x y*radial a b := by
  have hn := mul_nonneg (radial_nn x y) (radial_nn a b)
  have hs : (x*a+y*b)^2 ≤ (radial x y*radial a b)^2 := by
    rw [mul_pow,radial_sq,radial_sq]; nlinarith [sq_nonneg (x*b-y*a)]
  nlinarith

lemma tangent (x u y : ℝ) : axis x y*(u-x) ≤ radial u y - radial x y := by
  rcases (radial_nn x y).eq_or_lt with h|h
  · change x / radial x y * (u-x) ≤ _
    rw [← h,div_zero,zero_mul,sub_zero]; exact radial_nn _ _
  change x / radial x y * (u-x) ≤ _
  rw [div_mul_eq_mul_div,div_le_iff₀ h]
  linarith [radial_dot x y u y,radial_sq x y]

lemma radial_le (x u y : ℝ) : radial x y - radial u y ≤ |x-u| := by
  have ht := tangent x u y
  have h := (abs_le.mp (show |axis x y * (u-x)| ≤ |u-x| by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (axis_abs x y))).1
  rw [abs_sub_comm x u]
  linarith

lemma radial_dist (x y u v : ℝ) : |radial x y - radial u v| ≤ |x-u| + |y-v| := by
  have h₁ := radial_le y v u
  have h₂ := radial_le v y u
  have h₃ := radial_le x u y
  have h₄ := radial_le u x y
  rw [radial_swap y u,radial_swap v u] at h₁ h₂
  rw [abs_sub_comm v y] at h₂
  rw [abs_sub_comm u x] at h₄
  rw [abs_le]; constructor <;> linarith

/-- A line through a corner, including just one parity of the sources. -/
def radialPart (w v x y i : ℤ) : ℝ :=
  if (x-i-y)%2 = 0 then radial (((x-i:ℤ):ℝ)/w) ((y:ℝ)/v) else 0

def axisPart (w v x y i : ℤ) : ℝ :=
  if (x-i-y)%2 = 0 then axis (((x-i:ℤ):ℝ)/w) ((y:ℝ)/v) else 0

variable {w v : ℤ}

lemma part_squeeze (hw : 0 < w) (v x y i : ℤ) :
    (w:ℝ)/2 * (radialPart w v x y i - radialPart w v x y (i+2)) ≤ axisPart w v x y i ∧
    axisPart w v x y i ≤ (w:ℝ)/2 * (radialPart w v x y (i-2) - radialPart w v x y i) := by
  have he : (x-(i-2)-y)%2 = (x-i-y)%2 := by omega
  have he' : (x-(i+2)-y)%2 = (x-i-y)%2 := by omega
  unfold radialPart axisPart
  rw [he,he']
  split
  · have hw' : (0:ℝ) < w := by exact_mod_cast hw
    have h (q : ℤ) := mul_le_mul_of_nonneg_right
      (tangent (((x-i:ℤ):ℝ)/w) (((x-q:ℤ):ℝ)/w) ((y:ℝ)/v)) hw'.le
    have h₁ := h (i+2)
    have h₂ := h (i-2)
    rw [mul_assoc,sub_mul,div_mul_cancel₀ _ hw'.ne',div_mul_cancel₀ _ hw'.ne'] at h₁ h₂
    rw [show ((x-(i+2):ℤ):ℝ)-((x-i:ℤ):ℝ) = -2 by push_cast; ring] at h₁
    rw [show ((x-(i-2):ℤ):ℝ)-((x-i:ℤ):ℝ) = 2 by push_cast; ring] at h₂
    constructor <;> linarith
  simp

open Finset

lemma slice_squeeze (hw : 0 < w) (v x y : ℤ) :
    (w:ℝ)/2 * border w (fun i => radialPart w v x y (i+2)) ≤
        ∑ i ∈ Icc 0 w, axisPart w v x y i ∧
    ∑ i ∈ Icc 0 w, axisPart w v x y i ≤ (w:ℝ)/2 * border w (radialPart w v x y) := by
  rw [← translate_two hw.le, ← translate_two hw.le]
  simp only [sub_add_cancel,← sum_sub_distrib,mul_sum]
  exact ⟨sum_le_sum (fun i _ => (part_squeeze hw v x y i).1),
    sum_le_sum (fun i _ => (part_squeeze hw v x y i).2)⟩

lemma part_pair (w v x y a : ℤ) :
    ∃ i : ℤ, (i = a ∨ i = a+1) ∧ radialPart w v x y a + radialPart w v x y (a+1) =
      radial (((x-i:ℤ):ℝ)/w) ((y:ℝ)/v) := by
  by_cases h : (x-a-y)%2 = 0
  · exact ⟨a,.inl rfl,by simp [radialPart,h,show (x-(a+1)-y)%2 ≠ 0 by omega]⟩
  exact ⟨a+1,.inr rfl,by simp [radialPart,h,show (x-(a+1)-y)%2 = 0 by omega]⟩

def spanRad (w v u z : ℤ) := (w:ℝ)/2 *
  (radial ((u:ℝ)/w) ((z:ℝ)/v) - radial (((u-w:ℤ):ℝ)/w) ((z:ℝ)/v))

lemma end_error (hw : 0 < w) (hv : 0 < v) (hwv : w ≤ 2*v)
    {x y u z : ℤ} (hx : |x-u| ≤ 4) (hy : |y-z| ≤ 2) :
    |(w:ℝ)*(radial ((x:ℝ)/w) ((y:ℝ)/v)-radial ((u:ℝ)/w) ((z:ℝ)/v))| ≤ 8 := by
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have hu' : (w:ℝ) ≤ 2*v := by exact_mod_cast hwv
  have hx' : |(x:ℝ)-u| ≤ 4 := by exact_mod_cast hx
  have hy' : |(y:ℝ)-z| ≤ 2 := by exact_mod_cast hy
  rw [abs_mul,abs_of_pos hw']
  apply (mul_le_mul_of_nonneg_left (radial_dist _ _ _ _) hw'.le).trans
  rw [← sub_div, ← sub_div,abs_div,abs_div,abs_of_pos hw',abs_of_pos hv',mul_add,
    mul_div_cancel₀ _ hw'.ne']
  have h₂ : (w:ℝ) * (|(y:ℝ)-z| / (v:ℝ)) ≤ 4 := by
    rw [← mul_div_assoc,div_le_iff₀ hv']
    nlinarith [mul_le_mul_of_nonneg_left hy' hw'.le]
  linarith

lemma span_error (hw : 0 < w) (hv : 0 < v) (hwv : w ≤ 2*v)
    {x y u z q : ℤ} (hx : |x-u| ≤ 2) (hy : |y-z| ≤ 2) (hq : 0 ≤ q ∧ q ≤ 2) :
    |(w:ℝ)/2 * border w (fun i => radialPart w v x y (i+q)) - spanRad w v u z| ≤ 8 := by
  obtain ⟨a,ha,he⟩ := part_pair w v x y (-2+q)
  obtain ⟨d,hd,he'⟩ := part_pair w v x y (w-1+q)
  rw [show -2+q+1 = -1+q by ring] at he
  rw [show w-1+q+1 = w+q by ring] at he'
  have ha' : |x-a-u| ≤ 4 := by rw [abs_le] at hx ⊢; omega
  have hd' : |x-d-(u-w)| ≤ 4 := by rw [abs_le] at hx ⊢; omega
  have hl := end_error hw hv hwv ha' hy
  have hr := end_error hw hv hwv hd' hy
  unfold border spanRad
  rw [he,sub_sub,he']
  simp only [abs_le] at hl hr ⊢
  constructor <;> linarith

theorem slice_error (hw : 0 < w) (hv : 0 < v) (hwv : w ≤ 2*v)
    {x y u z : ℤ} (hx : |x-u| ≤ 2) (hy : |y-z| ≤ 2) :
    |(∑ i ∈ Icc 0 w, axisPart w v x y i) - spanRad w v u z| ≤ 8 := by
  obtain ⟨hl,hr⟩ := slice_squeeze hw v x y
  have he := (abs_le.mp (span_error hw hv hwv hx hy (show 0 ≤ (2:ℤ) ∧ 2 ≤ 2 by decide))).1
  have he' := (abs_le.mp (span_error hw hv hwv hx hy (show 0 ≤ (0:ℤ) ∧ 0 ≤ 2 by decide))).2
  simp only [add_zero] at he'
  rw [abs_le]; constructor <;> linarith

end Separation.Square.InfiniteJumps.Grid
