import Radial

/-! The two unsigned axis contributions at a corner. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset

def wall (w : ℤ) (b : Bool) := if b then w else 0
def orient (b : Bool) : ℝ := if b then 1 else -1
def gap (t : ℝ) := radial 1 t - |t|
def mass (w v : ℤ) := (w:ℝ)/2 * ∑ d ∈ Icc 0 v, gap ((d:ℝ)/v)

lemma sum_flip (v : ℤ) (b : Bool) (f : ℤ → ℝ) :
    ∑ d ∈ Icc 0 v, f (flip v b d) = ∑ d ∈ Icc 0 v, f d := by
  have hf (i : ℤ) (h : i ∈ Icc 0 v) : flip v b i ∈ Icc 0 v := by
    rw [mem_Icc] at h ⊢; unfold flip; split <;> omega
  exact sum_bij' (fun i _ => flip v b i) (fun i _ => flip v b i) hf hf
    (fun i _ => undo _ _ _) (fun i _ => undo _ _ _) (fun _ _ => rfl)

lemma gap_neg (t : ℝ) : gap (-t) = gap t := by simp [gap,radial]

variable {w v : ℤ}

lemma mass_line (hw : 0 < w) (v : ℤ) (b c : Bool) (d : ℤ) :
    spanRad w v (wall w b) (wall v c-d) =
      orient b * ((w:ℝ)/2) * gap (((flip v c d):ℝ)/v) := by
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  have he : gap (((wall v c-d:ℤ):ℝ)/v) = gap (((flip v c d):ℝ)/v) := by
    cases c <;> simp [wall,flip,neg_div,gap_neg]
  rw [← he]
  cases b <;> simp only [orient,wall,Bool.false_eq_true,if_true,if_false,spanRad,gap,
      zero_sub,sub_self,Int.cast_zero,Int.cast_neg,zero_div,neg_div,div_self hw'.ne',
      radial_flip,radial_zero] <;> ring

lemma mass_formula (hw : 0 < w) (v : ℤ) (b c : Bool) :
    ∑ d ∈ Icc 0 v, spanRad w v (wall w b) (wall v c-d) = orient b * mass w v := by
  simp only [mass_line hw,← mul_sum,mass]
  rw [sum_flip v c (fun i => gap ((i:ℝ)/v)),mul_assoc]

def axisSum (w v x y : ℤ) := ∑ d ∈ Icc 0 v, ∑ a ∈ Icc 0 w, axisPart w v x (y-d) a

lemma axisSum_bound (hw : 0 < w) (hv : 0 < v) (hwv : w ≤ 2*v)
    (b c : Bool) {x y : ℤ} (hx : |x-wall w b| ≤ 2) (hy : |y-wall v c| ≤ 2) :
    |axisSum w v x y - orient b * mass w v| ≤ ((v:ℝ)+1)*8 := by
  rw [axisSum,← mass_formula hw v b c,← sum_sub_distrib]
  apply line_bound hv.le
  intro d _
  exact slice_error hw hv hwv hx (by rwa [sub_sub_sub_cancel_right])

lemma gap_range {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    9/10-6/10*t ≤ gap t ∧ gap t ≤ 1-t/2 := by
  rw [gap,abs_of_nonneg ht]
  have he := radial_sq 1 t
  have hn := radial_nn 1 t
  constructor
  · have h : 9/10+4/10*t ≤ radial 1 t := by
      rw [← sq_le_sq₀ (by positivity) hn,he]
      nlinarith [sq_nonneg (4-9*t)]
    linarith
  · have h : radial 1 t ≤ 1+t/2 := by
      rw [← sq_le_sq₀ hn (by positivity),he]
      nlinarith
    linarith

lemma gap_pair (hv : 0 < v) (d : ℤ) (hd : d ∈ Icc 0 v) :
    6/5 ≤ gap ((d:ℝ)/v) + gap (((flip v true d):ℝ)/v) ∧
    gap ((d:ℝ)/v) + gap (((flip v true d):ℝ)/v) ≤ 3/2 := by
  rw [mem_Icc] at hd
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have hd' : (0:ℝ) ≤ d ∧ (d:ℝ) ≤ v := by exact_mod_cast hd
  have h₁ : 0 ≤ (d:ℝ)/v := div_nonneg hd'.1 hv'.le
  have h₂ : (d:ℝ)/v ≤ 1 := (div_le_one hv').mpr hd'.2
  have ha := gap_range h₁ h₂
  have hb := gap_range (sub_nonneg.mpr h₂) (show 1-(d:ℝ)/v ≤ 1 by linarith)
  simp only [flip,if_true,Int.cast_sub,sub_div,div_self hv'.ne']
  constructor <;> linarith

theorem mass_bounds (hw : 100 ≤ w) (hv : 0 < v) :
    59/100*(((w:ℝ)+1)*((v:ℝ)+1)/2) ≤ mass w v ∧
    mass w v ≤ 3/4*(((w:ℝ)+1)*((v:ℝ)+1)/2) := by
  have hw' : (100:ℝ) ≤ w := by exact_mod_cast hw
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have h₁ := sum_le_sum (s := Icc 0 v) (fun d hd => (gap_pair hv d hd).1)
  have h₂ := sum_le_sum (s := Icc 0 v) (fun d hd => (gap_pair hv d hd).2)
  rw [sum_add_distrib,sum_flip v true (fun i => gap ((i:ℝ)/v)),
    sum_const,nsmul_eq_mul,card_line hv.le] at h₁ h₂
  have hh := mul_le_mul_of_nonneg_right hw' (show 0 ≤ (v:ℝ)+1 by linarith)
  unfold mass
  have hn : (0:ℝ) ≤ w := by linarith
  constructor <;> linarith [mul_le_mul_of_nonneg_left h₁ hn,mul_le_mul_of_nonneg_left h₂ hn]

def cornerScale (j : ℕ) (b : ℝ) := mass (W j) (V j) - b * mass (V j) (W j)

theorem cornerScale_lower {j : ℕ} (hj : 3 ≤ j) {b : ℝ} (hu : b ≤ 58/100) :
    15/100 * (population j:ℝ) ≤ cornerScale j b := by
  obtain ⟨hw,hv,_⟩ := geom_bounds hj
  have h₁ := mass_bounds (show 100 ≤ W j by omega) (show 0 < V j by omega)
  have h₂ := mass_bounds (show 100 ≤ V j by omega) (show 0 < W j by omega)
  rw [mul_comm ((V j:ℝ)+1),← population_area] at h₂
  rw [← population_area] at h₁
  have hn : 0 ≤ mass (V j) (W j) := by linarith [Nat.cast_nonneg (α := ℝ) (population j)]
  unfold cornerScale
  linarith [mul_le_mul_of_nonneg_right hu hn]

end Separation.Square.InfiniteJumps.Grid
