import Mass

/-! The sixteen target corner sums and their signed axis coefficients. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset
variable {j : ℕ}

def cornersOp (f : Bool → ℤ → ℝ) :=
  f false (-2) + f false (-1) - f true (-1) - f true 0

lemma border_eq (w : ℤ) (f : ℤ → ℝ) :
    border w f = cornersOp (fun b t => f (wall w b+t)) := by
  simp [border,cornersOp,wall,sub_eq_add_neg]

lemma corners_sub (f g : Bool → ℤ → ℝ) (c : ℝ)
    (h : ∀ b t, -2 ≤ t → t ≤ 0 → |f b t - g b t| ≤ c) :
    |cornersOp f - cornersOp g| ≤ 4*c := by
  have h₁ := h false (-2) le_rfl (by decide)
  have h₂ := h false (-1) (by decide) (by decide)
  have h₃ := h true (-1) (by decide) (by decide)
  have h₄ := h true 0 (by decide) le_rfl
  simp only [abs_le,cornersOp] at *
  constructor <;> linarith

def flux (j : ℕ) (b : ℝ) (x y : ℤ) :=
  ∑ a ∈ Icc 0 (W j), ∑ d ∈ Icc 0 (V j), gated j b (x-a) (y-d)

lemma gated_axis (j : ℕ) (b : ℝ) (x y a d : ℤ) :
    gated j b (x-a) (y-d) =
      axisPart (W j) (V j) x (y-d) a + b*axisPart (V j) (W j) y (x-a) d := by
  have he : (y-d-(x-a))%2 = (x-a-(y-d))%2 := by omega
  simp only [gated,ray,proj_axes,axisPart,he]
  split <;> ring

lemma flux_axes (j : ℕ) (b : ℝ) (x y : ℤ) :
    flux j b x y = axisSum (W j) (V j) x y + b*axisSum (V j) (W j) y x := by
  unfold flux axisSum
  simp only [gated_axis,sum_add_distrib,← mul_sum]
  rw [sum_comm (s := Icc 0 (W j)) (t := Icc 0 (V j))
    (f := fun a d => axisPart (W j) (V j) x (y-d) a)]

def ideal (j : ℕ) (b : ℝ) (p q : Bool) :=
  orient p * mass (W j) (V j) + b*(orient q * mass (V j) (W j))

def cornerError (j : ℕ) := ((W j:ℝ)+1)*8 + ((V j:ℝ)+1)*8

lemma dims (hj : 3 ≤ j) : W j ≤ 2*V j ∧ V j ≤ 2*W j := by
  have hh := ratio_range hj
  have hv : (0:ℝ) < V j := by linarith [(sizes hj).2.1]
  unfold ratio at hh
  rw [lt_div_iff₀ hv,div_lt_iff₀ hv] at hh
  exact_mod_cast (show (W j:ℝ) ≤ 2*V j ∧ (V j:ℝ) ≤ 2*W j by constructor <;> linarith)

lemma flux_error (hj : 3 ≤ j) {b : ℝ} (hb : |b| ≤ 1) (p q : Bool)
    {t u : ℤ} (ht : -2 ≤ t) (ht' : t ≤ 0) (hu : -2 ≤ u) (hu' : u ≤ 0) :
    |flux j b (wall (W j) p+t) (wall (V j) q+u) - ideal j b p q| ≤ cornerError j := by
  have hw : 0 < W j := by have := geom_bounds hj; omega
  have hv : 0 < V j := by have := geom_bounds hj; omega
  have hx : |wall (W j) p+t-wall (W j) p| ≤ 2 := by rw [abs_le]; omega
  have hy : |wall (V j) q+u-wall (V j) q| ≤ 2 := by rw [abs_le]; omega
  have h₁ := axisSum_bound hw hv (dims hj).1 p q hx hy
  have h₂ := axisSum_bound hv hw (dims hj).2 q p hy hx
  rw [flux_axes,ideal,add_sub_add_comm,← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul,cornerError,add_comm (((W j:ℝ)+1)*8)]
  exact add_le_add h₁ ((mul_le_of_le_one_left (abs_nonneg _) hb).trans h₂)

lemma wall_phase (j : ℕ) (p q : Bool) (t u m : ℤ) :
    wave j (phase j (wall (W j) p+t) (wall (V j) q+u)-m) = wave j (phase j t u-m) := by
  let a : ℤ := (if p then (L j:ℤ) else 0) - (if q then (H j:ℤ) else 0)
  have he : phase j (wall (W j) p+t) (wall (V j) q+u)-m =
      phase j t u-m + P j/2*a := by
    rw [period_area]
    cases p <;> cases q <;> simp [wall,phase,a] <;> ring
  rw [he,wave_period]

def atCorner (j : ℕ) (b : ℝ) (m x y : ℤ) := flux j b x y * wave j (phase j x y - m)

lemma corner_id (j : ℕ) (b : ℝ) (m : ℤ) :
    corner j b m = -cornersOp (fun p t => cornersOp (fun q u =>
      flux j b (wall (W j) p+t) (wall (V j) q+u) * wave j (phase j t u-m))) := by
  have he (x : ℤ) : ∑ a ∈ Icc 0 (W j), tgt (V j) (summand j b m x a) =
      border (V j) (atCorner j b m x) := by
    unfold tgt
    rw [sum_border (W j) (V j) (fun a y => ∑ d ∈ Icc 0 (V j), summand j b m x a y d)]
    congr 1
    funext y
    simp only [atCorner,flux,summand,sum_mul]
  unfold corner crossOp tgt
  simp only [tgt] at he
  simp only [he]
  simp only [border_eq,atCorner,wall_phase]

def cornerMain (j : ℕ) (b : ℝ) (m : ℤ) :=
  -cornersOp (fun p t => cornersOp (fun q u => ideal j b p q * wave j (phase j t u-m)))

lemma corner_estimate (hj : 3 ≤ j) {b : ℝ} (hb : |b| ≤ 1) (m : ℤ) :
    |corner j b m - cornerMain j b m| ≤ 16*cornerError j := by
  rw [corner_id,cornerMain,neg_sub_neg,abs_sub_comm,show 16*cornerError j =
    4*(4*cornerError j) by ring]
  refine corners_sub _ _ _ ?_
  intro p t ht ht'
  refine corners_sub _ _ _ ?_
  intro q u hu hu'
  rw [← sub_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (wave_abs hj _)).trans
    (flux_error hj hb p q ht ht' hu hu')

end Separation.Square.InfiniteJumps.Grid
