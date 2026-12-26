import Duplicate
import RoomWave
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecificLimits.Basic

/-! The two scalar equations for the four jumps, on a finite grid. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Set
def excess (j : ℕ) : ℝ := 4 * (X j:ℝ) * rate j - 1

/-- When the two slant lengths agree, the amplitude is t / denom. -/
def denom (j : ℕ) (t : ℝ) :=
  C j * ((1-2*excess j)*(1 + slope j t^2) + 16*rate j*slope j t^2)
def amplitude (j : ℕ) (t : ℝ) := t / denom j t

def slantValue (j : ℕ) (t A : ℝ) := edge j t (drift j A) (low j A (Y j))
def rowValue (j : ℕ) (A : ℝ) := base j (2 * low j A (X j))
def tiltSet : Set ℝ := Icc (4461/100) (4465/100)

variable {j : ℕ} {t A : ℝ}

lemma excess_bounds (hj : 3 ≤ j) :
    10072/100000 < excess j ∧ excess j < 10073/100000 := by
  unfold excess
  constructor <;> linarith [(z_range hj).1,(z_range hj).2]

lemma tilt_bounds (ht : t ∈ tiltSet) : -50 ≤ t ∧ t ≤ 50 := by
  unfold tiltSet at ht
  constructor <;> linarith [ht.1,ht.2]

lemma denom_bounds (hj : 3 ≤ j) (ht : t ∈ tiltSet) :
    4494/1000 ≤ denom j t ∧ denom j t ≤ 4496/1000 := by
  obtain ⟨he,hf⟩ := excess_bounds hj
  obtain ⟨hs,hu⟩ := slope_sq_range hj (tilt_bounds ht).1 (tilt_bounds ht).2
  obtain ⟨ha,hb⟩ := rate_range hj
  have hl : (1-2*(10073/100000:ℝ))*(1 + 3333/10000) ≤
      (1-2*excess j)*(1 + slope j t^2) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have hh : (1-2*excess j)*(1 + slope j t^2) ≤
      (1-2*(10072/100000:ℝ))*(1 + 3334/10000) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
  have hq := mul_le_mul hb hu.le (sq_nonneg _) (by norm_num)
  have hn : 0 ≤ 16*rate j*slope j t^2 := by positivity
  unfold denom
  constructor
  · refine le_trans ?_ (mul_le_mul (C_range hj).1.le
      (le_trans hl (le_add_of_nonneg_right hn)) (by norm_num) ?_)
    · norm_num
    · linarith [(C_range hj).1]
  · refine le_trans (mul_le_mul (C_range hj).2.le
      (add_le_add hh (show 16*rate j*slope j t^2 ≤
        16*(1/100000000)*(3334/10000) by linarith)) (by linarith) (by norm_num)) ?_
    norm_num

lemma denom_pos (hj : 3 ≤ j) (ht : t ∈ tiltSet) : 0 < denom j t := by
  linarith [(denom_bounds hj ht).1]

lemma amplitude_bounds (hj : 3 ≤ j) (ht : t ∈ tiltSet) :
    992/100 ≤ amplitude j t ∧ amplitude j t ≤ 994/100 := by
  have h := denom_pos hj ht
  obtain ⟨ha,hb⟩ := denom_bounds hj ht
  unfold amplitude
  rw [le_div_iff₀ h, div_le_iff₀ h]
  unfold tiltSet at ht
  constructor <;> linarith [ht.1,ht.2]

lemma low_eq (j : ℕ) (A : ℝ) :
    low j A (X j) = -A*excess j := by unfold low excess; ring

lemma low_add (j : ℕ) (A : ℝ) :
    drift j A + low j A (Y j) = low j A (X j) := by
  have h : (Y j : ℝ)+1 = X j := by exact_mod_cast diag_step j
  unfold low drift
  rw [← h]
  ring

lemma balance_identity (j : ℕ) (t A : ℝ) :
    edge j t (drift j A) (low j A (Y j)+A) - slantValue j t A =
      A * (A*denom j t - t) := by
  have h := low_add j A
  rw [low_eq] at h
  have he : low j A (Y j) = -A*excess j - drift j A := by linarith
  unfold slantValue edge denom
  rw [he]
  unfold drift
  ring

lemma balanced (hj : 3 ≤ j) (ht : t ∈ tiltSet) :
    edge j t (drift j (amplitude j t)) (low j (amplitude j t) (Y j)+amplitude j t) =
    slantValue j t (amplitude j t) := by
  apply sub_eq_zero.mp
  rw [balance_identity,amplitude,div_mul_cancel₀ t (denom_pos hj ht).ne',sub_self,mul_zero]

lemma low_range (hj : 3 ≤ j) (ha : 992/100 ≤ A) (hb : A ≤ 994/100) :
    -1002/1000 ≤ low j A (X j) ∧ low j A (X j) ≤ -999/1000 := by
  obtain ⟨h₁,h₂⟩ := excess_bounds hj
  rw [low_eq]
  constructor <;> nlinarith

lemma drift_range (hj : 3 ≤ j) (ha : 992/100 ≤ A) (hb : A ≤ 994/100) :
    -1/1000000 ≤ drift j A ∧ drift j A ≤ 0 := by
  obtain ⟨h₁,h₂⟩ := rate_range hj
  unfold drift
  constructor <;> nlinarith

lemma scaled_drift (hj : 3 ≤ j) (A : ℝ) :
    (P j:ℝ)*drift j A = -4*A := by
  unfold drift
  linarith [congrArg (fun x => A*x) (mul_rate hj)]

lemma slant_bounds (hj : 3 ≤ j) (ht : t ∈ tiltSet) (ha : 992/100 ≤ A)
    (hb : A ≤ 994/100) : 10 < slantValue j t A ∧ slantValue j t A < 11 := by
  let x := drift j A
  let y := low j A (Y j)
  have h₁ : -1002/1000 ≤ x+y ∧ x+y ≤ -999/1000 := by
    dsimp [x,y]; rw [low_add]; exact low_range hj ha hb
  have h₂ : 998/1000 ≤ x-y ∧ x-y ≤ 1002/1000 := by
    have hx : -1/1000000 ≤ x ∧ x ≤ 0 := drift_range hj ha hb
    constructor <;> linarith [h₁.1,h₁.2,hx.1,hx.2]
  have hp : (P j:ℝ)*x = -4*A := scaled_drift hj _
  have hv : 4461/100 ≤ t ∧ t ≤ 4465/100 := ht
  have h₃ := mul_le_mul hv.1 h₂.1 (by norm_num) (by linarith [hv.1])
  have h₄ := mul_le_mul hv.2 h₂.2 (by linarith [h₂.1]) (by norm_num)
  obtain ⟨hl,hu⟩ := tilt_bounds ht
  change 10 < edge j t x y ∧ edge j t x y < 11
  constructor
  · have a : (998/1000:ℝ)^2 ≤ (x+y)^2 := by nlinarith [h₁.2]
    have b := pow_le_pow_left₀ (by norm_num) h₂.1 2
    linarith [edge_floor hj hl hu (sq_nonneg _) a b]
  · have a : (x+y)^2 ≤ (1002/1000:ℝ)^2 := by nlinarith [h₁.1,h₁.2]
    have b := pow_le_pow_left₀ (by linarith [h₂.1]) h₂.2 2
    have hs := (slope_sq_range hj hl hu).2
    have hq := add_le_add a (mul_le_mul hs.le b (sq_nonneg _) (by norm_num))
    have hc := mul_le_mul (C_range hj).2.le hq (by positivity) (by norm_num)
    unfold edge
    linarith

lemma row_left (hj : 3 ≤ j) : 11 < rowValue j (amplitude j (4461/100)) := by
  have ht : 4461/100 ∈ tiltSet := by unfold tiltSet; constructor <;> norm_num
  have ha := (amplitude_bounds hj ht).1
  have hb : amplitude j (4461/100) ≤ 9927/1000 := by
    rw [amplitude, div_le_iff₀ (denom_pos hj ht)]
    linarith [(denom_bounds hj ht).1]
  have he := (excess_bounds hj).2
  have hz : 1/10000 ≤ 2 + 2 * low j (amplitude j (4461/100)) (X j) := by
    rw [low_eq]
    nlinarith [(excess_bounds hj).1]
  have hp := (sizes hj).2.2
  apply lt_of_lt_of_le _ (base_nonneg hj (x := 2*low j (amplitude j (4461/100)) (X j))
    (u := 12) _)
  · norm_num
  · nlinarith

lemma row_right (hj : 3 ≤ j) : rowValue j (amplitude j (4465/100)) < 10 := by
  have ht : 4465/100 ∈ tiltSet := by unfold tiltSet; constructor <;> norm_num
  obtain ⟨ha,hb⟩ := amplitude_bounds hj ht
  have hc : 993/100 ≤ amplitude j (4465/100) := by
    rw [amplitude, le_div_iff₀ (denom_pos hj ht)]
    linarith [(denom_bounds hj ht).2]
  let w := low j (amplitude j (4465/100)) (X j)
  have he : w ≤ -10001/10000 := by
    unfold w
    rw [low_eq]
    nlinarith [(excess_bounds hj).1]
  have hw : -1002/1000 ≤ w := (low_range hj ha hb).1
  have hv : (2*w)^2 ≤ 5 := by nlinarith
  have hq := mul_le_mul (C_range hj).2.le hv (sq_nonneg _) (by norm_num)
  have hp := (sizes hj).2.2
  change 2*(P j:ℝ) + P j*(2*w) + C j*(2*w)^2 < 10
  nlinarith

/-- A finite solution of both edge equations, with numerical ranges
wide enough for strict interiority and stable for the later comparisons. -/
structure Params (j : ℕ) where
  t : ℝ
  A : ℝ
  u : ℝ
  tilt : t ∈ tiltSet
  amp : 992/100 ≤ A ∧ A ≤ 994/100
  level : 10 < u ∧ u < 11
  row : rowValue j A = u
  first : slantValue j t A = u
  second : edge j t (drift j A) (low j A (Y j) + A) = u

private lemma amp_cont (hj : 3 ≤ j) : ContinuousOn (amplitude j) tiltSet := by
  have h : Continuous (denom j) := by
    unfold denom slope
    fun_prop
  exact continuousOn_id.div h.continuousOn (fun _ ht => (denom_pos hj ht).ne')

theorem params_exist (hj : 3 ≤ j) : Nonempty (Params j) := by
  let f (t : ℝ) := slantValue j t (amplitude j t) - rowValue j (amplitude j t)
  have hf : ContinuousOn f tiltSet := by
    have h := amp_cont hj
    dsimp only [f,slantValue,rowValue,edge,base,drift,low,slope]
    fun_prop
  have l : f (4461/100) ≤ 0 := by
    have ht : 4461/100 ∈ tiltSet := by unfold tiltSet; constructor <;> norm_num
    obtain ⟨ha,hb⟩ := amplitude_bounds hj ht
    unfold f
    linarith [(slant_bounds hj ht ha hb).2, row_left hj]
  have r : 0 ≤ f (4465/100) := by
    have ht : 4465/100 ∈ tiltSet := by unfold tiltSet; constructor <;> norm_num
    obtain ⟨ha,hb⟩ := amplitude_bounds hj ht
    unfold f
    linarith [(slant_bounds hj ht ha hb).1,row_right hj]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (f := f)
    (by norm_num : (4461/100:ℝ) ≤ 4465/100) hf (show (0:ℝ) ∈ Icc _ _ from ⟨l,r⟩)
  obtain ⟨ha,hb⟩ := amplitude_bounds hj ht
  exact ⟨t,amplitude j t,slantValue j t (amplitude j t),ht,⟨ha,hb⟩,
    slant_bounds hj ht ha hb, (sub_eq_zero.mp he).symm, rfl, balanced hj ht⟩

def chosen {j : ℕ} (hj : 3 ≤ j) : Params j := Classical.choice (params_exist hj)

end Separation.Square.InfiniteJumps.Grid
