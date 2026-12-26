import Cyclic

/-! Exact squared separation in the reflected basis. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

/-- All lengths here are in the square of side M*k. -/
def radius (j : ℕ) : ℝ := 39 / (8 * V j : ℝ)
def rate (j : ℕ) : ℝ := 1 / (P j : ℝ)
def ratio (j : ℕ) : ℝ := (W j : ℝ) / V j
def C (j : ℕ) : ℝ := 39 * ratio j / 16
def slope (j : ℕ) (t : ℝ) : ℝ := (1+2*t*rate j) / ratio j

/-- Squared target distance with a dimensionless separation parameter u. -/
def threshold (j : ℕ) (u : ℝ) : ℝ :=
  (V j:ℝ)^2 + (W j:ℝ)^2 + (39/2)*u*rate j

variable {j : ℕ}

lemma sizes (hj : 3 ≤ j) :
    10000 ≤ (W j : ℝ) ∧ 7000 ≤ (V j : ℝ) ∧ 140000000 ≤ (P j : ℝ) := by
  exact_mod_cast geom_bounds hj

lemma square_defect (j : ℕ) : (W j : ℝ)^2 + 39 = 3 * (V j : ℝ)^2 := by
  unfold W V
  exact_mod_cast pell j

lemma rate_range (hj : 3 ≤ j) : 0 < rate j ∧ rate j ≤ 1/100000000 := by
  have hp := (sizes hj).2.2
  have h : 0 < (P j:ℝ) := by linarith
  unfold rate
  exact ⟨by positivity,(div_le_iff₀ h).mpr (by linarith)⟩

lemma mul_rate (hj : 3 ≤ j) : (P j:ℝ) * rate j = 1 := by
  have hp := (sizes hj).2.2
  unfold rate
  field_simp

lemma ratio_range (hj : 3 ≤ j) :
    173204/100000 < ratio j ∧ ratio j < 173206/100000 := by
  obtain ⟨hw,hk,_⟩ := sizes hj
  have hv : (0:ℝ) < V j := by linarith
  have hn : (7000:ℝ)^2 ≤ (V j:ℝ)^2 := by nlinarith
  unfold ratio
  rw [lt_div_iff₀ hv, div_lt_iff₀ hv]
  constructor <;> by_contra! h
  · have ha := mul_self_le_mul_self (by linarith) h
    linarith [square_defect j]
  · have ha := mul_self_le_mul_self (by linarith) h
    linarith [square_defect j]

lemma C_range (hj : 3 ≤ j) : 42218/10000 < C j ∧ C j < 4222/1000 := by
  unfold C
  constructor <;> linarith [(ratio_range hj).1,(ratio_range hj).2]

lemma slope_range (hj : 3 ≤ j) {t : ℝ} (ht : -50 ≤ t) (ht' : t ≤ 50) :
    57734/100000 < slope j t ∧ slope j t < 57736/100000 := by
  obtain ⟨ha,hb⟩ := ratio_range hj
  obtain ⟨he,hf⟩ := rate_range hj
  have hr : 0 < ratio j := by linarith
  unfold slope
  rw [lt_div_iff₀ hr, div_lt_iff₀ hr]
  constructor <;> nlinarith

lemma slope_sq_range (hj : 3 ≤ j) {t : ℝ} (ht : -50 ≤ t) (ht' : t ≤ 50) :
    3333/10000 < slope j t ^ 2 ∧ slope j t ^ 2 < 3334/10000 := by
  obtain ⟨ha,hb⟩ := slope_range hj ht ht'
  constructor <;> nlinarith

lemma rad_range (hj : 3 ≤ j) : 0 < radius j ∧ radius j < 1/1000 := by
  have hv := (sizes hj).2.1
  have h : (0:ℝ) < 8 * V j := by linarith
  unfold radius
  exact ⟨div_pos (by norm_num) h,(div_lt_iff₀ h).mpr (by linarith)⟩

lemma z_range (hj : 3 ≤ j) :
    27518078/100000000 < X j * rate j ∧ X j * rate j < 27518080/100000000 := by
  obtain ⟨ha,hb⟩ := ratio_bounds hj
  have hl : 27518078 * (P j:ℝ) < 100000000 * (X j:ℝ) := by exact_mod_cast ha
  have hu : 100000000 * (X j:ℝ) < 27518080 * (P j:ℝ) := by exact_mod_cast hb
  have hr := (rate_range hj).1
  constructor <;> linarith [mul_rate hj,mul_lt_mul_of_pos_right hl hr,
    mul_lt_mul_of_pos_right hu hr]

lemma y_range (hj : 3 ≤ j) :
    2751807/10000000 < Y j * rate j ∧ Y j * rate j < 2751809/10000000 := by
  have h : (Y j:ℝ) + 1 = X j := by exact_mod_cast diag_step j
  obtain ⟨ha,hb⟩ := z_range hj
  rw [← h,add_mul,one_mul] at ha hb
  constructor <;> linarith [(rate_range hj).1,(rate_range hj).2]

lemma transition_range (hj : 3 ≤ j) :
    1 < Y j ∧ Y j < X j ∧ 2 * X j < P j := by
  have h := geom_bounds hj
  have hz := ratio_bounds hj
  have he := diag_step j
  unfold Y X P at *
  omega

lemma threshold_range (hj : 3 ≤ j) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 12) :
    0 < threshold j u ∧ threshold j u < (2 * (V j : ℝ))^2 := by
  obtain ⟨he,hf⟩ := rate_range hj
  have hv := (sizes hj).2.1
  unfold threshold
  constructor
  · nlinarith [sq_nonneg (W j : ℝ), mul_nonneg hu he.le]
  · nlinarith [square_defect j,mul_le_mul_of_nonneg_left hf hu]

lemma wide (hj : 3 ≤ j) : (V j:ℝ) + 2 < W j := by
  have hv := (sizes hj).2.1
  have hm := (ratio_range hj).1
  rw [ratio, lt_div_iff₀ (by linarith : (0:ℝ) < V j)] at hm
  linarith

def edge (j : ℕ) (t x y : ℝ) : ℝ :=
  (P j + t) * x - t*y + C j * ((x+y)^2 + slope j t ^ 2 * (x-y)^2)

def base (j : ℕ) (x : ℝ) : ℝ := 2*P j + P j*x + C j*x^2

lemma normalize (hj : 3 ≤ j) :
    (V j:ℝ)*radius j = 39/8 ∧
    (P j:ℝ) * radius j^2 = (39/2) * C j := by
  have hv : (0:ℝ) < V j := by linarith [(sizes hj).2.1]
  have hp : (P j:ℝ) = 2*(W j:ℝ)*V j := by exact_mod_cast area j
  unfold radius C ratio
  rw [hp]
  constructor <;> field_simp
  ring

lemma normalize_slope (hj : 3 ≤ j) (t : ℝ) :
    P j * W j * radius j * slope j t = (39/8) * ((P j:ℝ)+2*t) := by
  have hv : (0:ℝ) < V j := by linarith [(sizes hj).2.1]
  have hw : (0:ℝ) < W j := by linarith [(sizes hj).1]
  have hp : (0:ℝ) < P j := by linarith [(sizes hj).2.2]
  unfold slope ratio radius rate
  field_simp

lemma edge_identity (hj : 3 ≤ j) (t x y u : ℝ) :
    (P j:ℝ) * (((V j:ℝ) + radius j*(x+y))^2 +
      ((W j:ℝ) + radius j*slope j t*(x-y))^2 - threshold j u) =
      (39/2) * (edge j t x y - u) := by
  have h₁ := congrArg (fun w : ℝ => 2*(P j:ℝ)*w*(x+y)) (normalize hj).1
  have h₂ := congrArg (fun w : ℝ => w*((x+y)^2 + slope j t^2*(x-y)^2)) (normalize hj).2
  have h₃ := congrArg (fun w : ℝ => 2*w*(x-y)) (normalize_slope hj t)
  have h₄ := congrArg (fun w : ℝ => (39/2)*u*w) (mul_rate hj)
  unfold threshold edge
  dsimp at h₁ h₂ h₃ h₄
  push_cast at *
  linarith only [h₁,h₂,h₃,h₄]

lemma base_identity (hj : 3 ≤ j) (x u : ℝ) :
    (P j:ℝ)*((2*(V j:ℝ) + radius j*x)^2 - threshold j u) =
      (39/2)*(base j x - u) := by
  have h₁ := congrArg (fun w : ℝ => 4*(P j:ℝ)*w*x) (normalize hj).1
  have h₂ := congrArg (fun w : ℝ => w*x^2) (normalize hj).2
  have h₃ := congrArg (fun w : ℝ => (P j:ℝ)*w) (square_defect j)
  have h₄ := congrArg (fun w : ℝ => (39/2)*u*w) (mul_rate hj)
  unfold threshold base
  dsimp at h₁ h₂ h₃ h₄
  push_cast at *
  linarith only [h₁,h₂,h₃,h₄]

lemma edge_bound (hj : 3 ≤ j) {t x y u : ℝ} (hu : u ≤ edge j t x y) :
    threshold j u ≤ ((V j:ℝ) + radius j*(x+y))^2 +
      ((W j:ℝ) + radius j*slope j t*(x-y))^2 := by
  have h : 0 < (P j:ℝ) := by linarith [(sizes hj).2.2]
  apply le_of_mul_le_mul_left _ h
  linarith [edge_identity hj t x y u]

lemma base_bound (hj : 3 ≤ j) {x u : ℝ} (hu : u ≤ base j x) :
    threshold j u ≤ (2*(V j:ℝ) + radius j*x)^2 := by
  have h : 0 < (P j:ℝ) := by linarith [(sizes hj).2.2]
  apply le_of_mul_le_mul_left _ h
  linarith [base_identity hj x u]

def inc (f : ℤ → ℝ) (m r : ℤ) := f (m+r) - f m

/-- Conditions on the phase function that certify all pairwise distances. -/
structure Pattern (j : ℕ) (t u : ℝ) (f : ℤ → ℝ) : Prop where
  speed : -50 ≤ t ∧ t ≤ 50
  target : 0 ≤ u ∧ u ≤ 12
  per : Cyclic (P j) f
  odd : ∀ x, f (-x) = -f x
  bounded : ∀ x, |f x| ≤ 100
  horizontal : ∀ m n, u ≤ base j (inc f m (X j) + inc f n (X j))
  slant : ∀ m n, Paired j m n → u ≤ edge j t (inc f m 1) (inc f n (Y j))

end Separation.Square.InfiniteJumps.Grid
