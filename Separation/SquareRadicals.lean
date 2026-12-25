import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Simple zeros of the nine square-root witnesses in the square atlas.
The same half-spacing formula occurs in four rows. -/

noncomputable section
namespace Separation.Square

inductive RootKind
  | three | half | sixIV | sixVI | sixVII | sevenIV | sevenVI | nineII | nineIII
  deriving DecidableEq, Repr

/-- Squared witness in the incoming row. The implicit coordinate `x` occurs
only in row VII of the six-site atlas. -/
def radicand (k : RootKind) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  match k with
  | .three => t^2 - 1
  | .half => t^2 - 1/4
  | .sixIV => t^2 / (1 + (1 - Real.sqrt (2*t - 1))^2) - 1/4
  | .sixVI => t^2 - (1 - Real.sqrt (2*t - 1))^2
  | .sixVII => t^2 - (1 - x t)^2
  | .sevenIV => t^2 - (1 - Real.sqrt (t^2 - (1 - (t + Real.sqrt (2*t - 1)))^2))^2
  | .sevenVI => t^2/2 - ((1 - Real.sqrt (2*t - 1))/2)^2
  | .nineII => t^2 - ((1-t)/2)^2
  | .nineIII => (2*t^2 - (1-t)^2)/4

/-- Input from the algebraic endpoint tables. In six VII we use the positive
derivative of the local inverse, as established in the analytic comparison. -/
def Start (k : RootKind) (x : ℝ → ℝ) (s : ℝ) : Prop :=
  match k with
  | .three => s = 1
  | .half => s = 1/2
  | .sixIV => 1/2 < s ∧ s < 1 ∧ 2 * Real.sqrt (s^2 - 1/4) = 1 - Real.sqrt (2*s - 1)
  | .sixVI => s = 2 - Real.sqrt 2
  | .sixVII => 0.595 < s ∧ s < 0.5951 ∧ 9*s^3 - 3*s^2 + 7*s - 5 = 0 ∧
      0.4049 < x s ∧ x s < 0.406 ∧
      (x s)^2 + (1 - 2*x s + 3/2*(x s)^2)^2 = s^2 ∧
      ∃ c, 0 < c ∧ HasDerivAt x c s
  | .sevenIV => s = 5 - 2 * Real.sqrt 5
  | .sevenVI => s = (1 + Real.sqrt 2 - Real.sqrt (2 * Real.sqrt 2 - 1))/2
  | .nineII => s = 1/3
  | .nineIII => s = Real.sqrt 2 - 1

def Simple (f : ℝ → ℝ) (s : ℝ) : Prop :=
  f s = 0 ∧ ∃ c, 0 < c ∧ HasDerivAt f c s


private theorem idSq (s : ℝ) : HasDerivAt (fun t : ℝ => t^2) (2*s) s := by
  simpa using (hasDerivAt_id' s).fun_pow 2

private theorem downSq {s c : ℝ} {f : ℝ → ℝ} (hf : HasDerivAt f c s) :
    HasDerivAt (fun t => f t ^ 2) (2*f s*c) s := by
  simpa using hf.fun_pow 2

private theorem positiveDiff {s c : ℝ} {f : ℝ → ℝ} (hs : 0 < s) (hc : c < 0)
    (hf : HasDerivAt f c s) (hfs : 0 < f s) :
    ∃ a, 0 < a ∧ HasDerivAt (fun t => t^2 - (f t)^2) a s := by
  refine ⟨_, ?_, (idSq s).fun_sub (downSq hf)⟩
  exact sub_pos.mpr ((mul_neg_of_pos_of_neg (by positivity) hc).trans (by positivity))

private theorem bDeriv {s : ℝ} (hs : 1/2 < s) :
    ∃ d, 0 < d ∧ HasDerivAt (fun t : ℝ => Real.sqrt (2*t-1)) d s := by
  have hb : 0 < 2*s-1 := by linarith
  refine ⟨_, ?_, (((hasDerivAt_id' s).const_mul 2).sub_const 1).sqrt hb.ne'⟩
  exact div_pos (by norm_num) (mul_pos (by norm_num) (Real.sqrt_pos.mpr hb))

private theorem alphaSix {s : ℝ} (hs : 1/2 < s) (ht : s < 1)
    (he : 2 * Real.sqrt (s^2 - 1/4) = 1 - Real.sqrt (2*s - 1)) :
    Simple (fun t => t^2 / (1 + (1 - Real.sqrt (2*t - 1))^2) - 1/4) s := by
  let L := fun t : ℝ => 1 - Real.sqrt (2*t-1)
  have hL : 0 < L s := sub_pos.mpr ((Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)).mpr
    (by linarith))
  have hd : 0 < 1 + (L s)^2 := by positivity
  have hs' : 0 < s := by linarith
  refine ⟨?_, ?_⟩
  · change s^2 / (1 + (L s)^2) - 1/4 = 0
    apply sub_eq_zero.mpr
    rw [div_eq_iff hd.ne', show L s = _ from he.symm]
    have H := Real.sq_sqrt (show 0 ≤ s^2 - 1/4 by nlinarith)
    nlinarith
  · obtain ⟨c, hc, hc'⟩ := bDeriv hs
    have hL' : HasDerivAt L (-c) s := hc'.const_sub 1
    have hD := (downSq hL').const_add 1
    refine ⟨_, ?_, ((idSq s).fun_div hD hd.ne').sub_const (1/4)⟩
    have hneg : s^2 * (2 * L s * -c) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg (by positivity) (by linarith))
    exact div_pos (sub_pos.mpr (hneg.trans (mul_pos (by positivity) hd))) (pow_pos hd 2)

private theorem eSix {s : ℝ} (he : s = 2 - Real.sqrt 2) :
    Simple (fun t => t^2 - (1 - Real.sqrt (2*t - 1))^2) s := by
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hs : 1/2 < s := by nlinarith [Real.sqrt_nonneg 2]
  have ht : s < 1 := by nlinarith [Real.sqrt_nonneg 2]
  have H : Real.sqrt (2*s - 1) = 1 - s := by
    rw [Real.sqrt_eq_iff_eq_sq (by linarith) (by linarith)]
    rw [he]
    nlinarith
  obtain ⟨c, hc, hc'⟩ := bDeriv hs
  exact ⟨by dsimp; rw [H]; ring, positiveDiff (by linarith) (neg_neg_of_pos hc)
    (hc'.const_sub 1) (by linarith)⟩


private def quarticY (a : ℝ) := 1 - 2*a + 3/2*a^2

private theorem yBounds {a : ℝ} (ha : 0.4049 < a) (hb : a < 0.406) :
    0 < quarticY a ∧ quarticY a < 0.44 := by
  unfold quarticY
  constructor
  · nlinarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr hb.le)]

/-- The quartic is strictly increasing in the given isolating interval. -/
private theorem quarticUnique {a b : ℝ} (ha : 0.4049 < a) (hb : a < 0.406)
    (hc : 0.4049 < b) (hd : b < 0.406)
    (he : a^2 + quarticY a ^2 = b^2 + quarticY b ^2) : a = b := by
  obtain ⟨ha₀, ha₁⟩ := yBounds ha hb
  obtain ⟨hb₀, hb₁⟩ := yBounds hc hd
  have hprod : 0 < a+b - (quarticY a + quarticY b) * (2 - 3/2*(a+b)) := by
    have h : (quarticY a + quarticY b) * (2 - 3/2*(a+b)) < 0.88 * 0.8 :=
      mul_lt_mul_of_pos_of_nonneg' (by linarith) (by linarith) (by linarith) (by norm_num)
    linarith
  have h : (a-b) * (a+b - (quarticY a + quarticY b) * (2 - 3/2*(a+b))) = 0 := by
    calc
      _ = (a^2 + quarticY a ^2) - (b^2 + quarticY b ^2) := by unfold quarticY; ring
      _ = 0 := sub_eq_zero.mpr he
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hprod.ne')

theorem six_endpoint {s : ℝ} {x : ℝ → ℝ} (h : Start .sixVII x s) : x s = 1-s := by
  rcases h with ⟨hs, ht, hc, ha, hb, he, _⟩
  refine quarticUnique ha hb (by linarith) (by linarith) ?_
  change (x s)^2 + quarticY (x s)^2 = s^2 at he
  rw [he]
  have hr : 4 * ((1-s)^2 + quarticY (1-s)^2 - s^2) =
      (s-1) * (9*s^3 - 3*s^2 + 7*s - 5) := by unfold quarticY; ring
  rw [hc, mul_zero] at hr
  linarith

private theorem eSeven {s : ℝ} (he : s = 5 - 2 * Real.sqrt 5) :
    Simple (fun t => t^2 - (1 - Real.sqrt (t^2 - (1 - (t + Real.sqrt (2*t - 1)))^2))^2) s := by
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hs : 1/2 < s := by nlinarith [Real.sqrt_nonneg 5]
  have ht : s < 1 := by nlinarith [Real.sqrt_nonneg 5]
  have H : Real.sqrt (2*s-1) = (1-s)/2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by linarith) (by linarith)]
    rw [he]
    nlinarith
  let f := fun t : ℝ => 1 - (t + Real.sqrt (2*t - 1))
  have hf : f s = Real.sqrt (2*s - 1) := by unfold f; linarith
  have ha : s^2 - (f s)^2 = (1-s)^2 := by
    rw [hf, Real.sq_sqrt (by linarith)]
    ring
  have hb : Real.sqrt (s^2 - (f s)^2) = 1-s := by
    rw [ha, Real.sqrt_sq (by linarith)]
  obtain ⟨c, hc, hc'⟩ := bDeriv hs
  have Hf : HasDerivAt f (-(1+c)) s := ((hasDerivAt_id' s).fun_add hc').const_sub 1
  obtain ⟨d, hd, hd'⟩ := positiveDiff (by linarith) (by linarith) Hf (by linarith)
  have Hn : s^2 - (f s)^2 ≠ 0 := by rw [ha]; exact pow_ne_zero _ (by linarith)
  have Hg := hd'.sqrt Hn
  have hdpos : 0 < d / (2 * Real.sqrt (s^2 - (f s)^2)) :=
    div_pos hd (mul_pos (by norm_num) (by linarith))
  refine ⟨?_, positiveDiff (by linarith) (neg_neg_of_pos hdpos)
    (Hg.const_sub 1) (by linarith)⟩
  change s^2 - (1 - Real.sqrt (s^2 - (f s)^2))^2 = 0
  rw [hb]
  ring


private theorem tauSeven {s : ℝ}
    (he : s = (1 + Real.sqrt 2 - Real.sqrt (2 * Real.sqrt 2 - 1))/2) :
    Simple (fun t => t^2/2 - ((1 - Real.sqrt (2*t - 1))/2)^2) s := by
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hl : 1.4 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hu : Real.sqrt 2 < 1.42 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hw : 1.3 < Real.sqrt (2 * Real.sqrt 2 - 1) := Real.lt_sqrt_of_sq_lt (by linarith)
  have hw' : Real.sqrt (2 * Real.sqrt 2 - 1) < 1.38 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  have hs : 1/2 < s := by linarith
  have ht : s < 0.6 := by linarith
  have hi : Real.sqrt 2 * s < 1 := by
    exact (mul_lt_mul_of_pos_right hu (show 0 < s by linarith)).trans (by linarith)
  have ha : s^2 - (1 + Real.sqrt 2)*s + 1 = 0 := by
    rw [he]
    nlinarith only [hr, Real.sq_sqrt (show 0 ≤ 2 * Real.sqrt 2 - 1 by linarith)]
  have hb : Real.sqrt (2*s - 1) = 1 - Real.sqrt 2*s := by
    rw [Real.sqrt_eq_iff_eq_sq (by linarith) (by linarith)]
    nlinarith only [ha, congrArg (fun u => u*s^2) hr]
  obtain ⟨c, hc, hc'⟩ := bDeriv hs
  have hL := (hc'.const_sub 1).div_const 2
  refine ⟨?_, _, ?_, ((idSq s).div_const 2).fun_sub (downSq hL)⟩
  · dsimp
    rw [hb]
    nlinarith only [congrArg (fun u => u*s^2) hr]
  · have hLpos : 0 < (1 - Real.sqrt (2*s - 1))/2 := by
      rw [hb]
      have hs' : 0 < s := by linarith
      linarith [mul_pos (show 0 < Real.sqrt 2 by linarith) hs']
    exact sub_pos.mpr ((mul_neg_of_pos_of_neg
      (mul_pos (by norm_num) hLpos) (by linarith : -c/2 < 0)).trans (by linarith))

/-- Every root row has a simple zero with strictly positive derivative. -/
theorem simple {k : RootKind} {x : ℝ → ℝ} {s : ℝ} (h : Start k x s) :
    Simple (radicand k x) s := by
  cases k with
  | three =>
    change s = 1 at h
    subst s
    exact ⟨by norm_num [radicand], _, by norm_num, (idSq 1).sub_const 1⟩
  | half =>
    change s = 1/2 at h
    subst s
    exact ⟨by norm_num [radicand], _, by norm_num, (idSq (1/2)).sub_const (1/4)⟩
  | sixIV => exact alphaSix h.1 h.2.1 h.2.2
  | sixVI => exact eSix h
  | sixVII =>
    have he := six_endpoint h
    rcases h with ⟨hs, _, _, _, _, _, c, hc, hc'⟩
    exact ⟨by simp only [radicand, he]; ring,
      positiveDiff (by linarith) (neg_neg_of_pos hc) (hc'.const_sub 1) (by linarith)⟩
  | sevenIV => exact eSeven h
  | sevenVI => exact tauSeven h
  | nineII =>
    change s = 1/3 at h
    subst s
    exact ⟨by norm_num [radicand],
      positiveDiff (by norm_num) (by norm_num)
        (((hasDerivAt_id' ((1:ℝ)/3)).const_sub 1).div_const 2) (by norm_num)⟩
  | nineIII =>
    change s = Real.sqrt 2 - 1 at h
    have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have hs : 0 < s := by nlinarith [Real.sqrt_nonneg 2]
    have ht : s < 1 := by nlinarith [Real.sqrt_nonneg 2]
    refine ⟨?_, _, ?_,
      ((((idSq s).const_mul 2).fun_sub (downSq ((hasDerivAt_id' s).const_sub 1))).div_const 4)⟩
    · simp only [radicand, h]
      nlinarith
    · linarith

end Separation.Square
