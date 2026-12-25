import Separation.TwelveTail

/-!
# The implicit slope at the seventh transition

Differentiating the GH/GH scalar equation gives a linear equation for the
root derivative. The isolating interval controls both signs in its quotient.
-/

noncomputable section
namespace Separation.Square.Twelve.Tail
open Real Filter Topology

/-- The implicit root germ, with no assumption on the value of its derivative. -/
def StartVIIIScalar (s : ℝ) (u : ℝ → ℝ) : Prop :=
  0.38206 < s ∧ s < 0.38208 ∧ u s = √(s^2-((1-s)/2)^2) ∧
    (∀ᶠ t in 𝓝 s, (b (u t)-p t (u t))^2 + (1-√3*p t (u t))^2 = t^2) ∧
    DifferentiableAt ℝ u s

def kVIII (s x : ℝ) := (b x-p s x) + √3*(1-√3*p s x)
def denomVIII (s x : ℝ) := 4*y s x*(b x-p s x) + kVIII s x*(y s x-√3*x)
def slopeVIII (s x : ℝ) := -s*(2*y s x + √3*kVIII s x)/denomVIII s x

variable {s : ℝ} {u : ℝ → ℝ}

private theorem bounds (h : StartVIIIScalar s u) :
    0 < s^2-(u s)^2 ∧ 0 < kVIII s (u s) ∧ 0 < denomVIII s (u s) := by
  obtain ⟨hl,hh,hs,_,_⟩ := h
  have hp : 0 < s^2-((1-s)/2)^2 := by nlinarith
  have hu : 0.224 < u s ∧ u s < 0.225 := by
    rw [hs]
    constructor <;> nlinarith [sq_sqrt hp.le, sqrt_nonneg (s^2-((1-s)/2)^2)]
  have hy : s^2-(u s)^2 = ((1-s)/2)^2 := by
    rw [hs, sq_sqrt hp.le]
    ring
  have hy' : y s (u s) = (1-s)/2 := by
    unfold y
    rw [hy, sqrt_sq (by linarith)]
  have h1 : 0.308 < y s (u s) := by linarith
  have h2 : y s (u s) < 0.31 := by linarith
  have hr : (1.73:ℝ) < √3 ∧ √3 < 1.74 := by
    constructor <;> nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3), sqrt_nonneg 3]
  have h3 : 0.375 < p s (u s) ∧ p s (u s) < 0.39 := by
    unfold p
    constructor <;> nlinarith only [h1,h2,hr.1,hr.2,hu.1,hu.2]
  have h4 : 0.15 < b (u s)-p s (u s) ∧ b (u s)-p s (u s) < 0.18 := by
    unfold b
    constructor <;> linarith only [h3.1,h3.2,hu.1,hu.2]
  have h5 : 0 < 1-√3*p s (u s) ∧ 1-√3*p s (u s) < 0.36 := by
    constructor <;> nlinarith only [hr.1,hr.2,h3.1,h3.2]
  have hk : 0 < kVIII s (u s) ∧ kVIII s (u s) < 1 := by
    unfold kVIII
    constructor <;> nlinarith only [hr.1,hr.2,h4.1,h4.2,h5.1,h5.2]
  have h6 : -0.1 < y s (u s)-√3*u s := by nlinarith only [hr.1,hr.2,hu.1,hu.2,h1]
  refine ⟨by rw [hy]; exact sq_pos_of_pos (by linarith), hk.1, ?_⟩
  unfold denomVIII
  nlinarith only [hk.1,hk.2,h1,h4.1,h6]

private theorem sqDeriv {c : ℝ} {f : ℝ → ℝ} (hf : HasDerivAt f c s) :
    HasDerivAt (fun t => f t ^ 2) (2*f s*c) s := by
  simpa using hf.fun_pow 2

theorem StartVIIIScalar.slope (h : StartVIIIScalar s u) :
    deriv u s = slopeVIII s (u s) := by
  obtain ⟨hy,_,hd⟩ := bounds h
  obtain ⟨_,_,_,he,hu⟩ := h
  have hi : HasDerivAt (fun t : ℝ => t^2) (2*s) s := by
    simpa using (hasDerivAt_id' s).fun_pow 2
  have du := hu.hasDerivAt
  have dy := (hi.fun_sub (sqDeriv du)).sqrt hy.ne'
  have dp := (du.fun_add (dy.const_mul (√3))).div_const 2
  have db := (du.const_mul 2).const_sub 1
  have dF := (sqDeriv (db.fun_sub dp)).fun_add (sqDeriv ((dp.const_mul (√3)).const_sub 1))
  have dG : HasDerivAt (fun t => (b (u t)-p t (u t))^2 + (1-√3*p t (u t))^2) (2*s) s :=
    hi.congr_of_eventuallyEq he
  have eq := dF.unique dG
  let a := deriv u s
  let v := (a+√3*((2*s-2*u s*a)/(2*y s (u s))))/2
  change 2*(b (u s)-p s (u s))*(-(2*a)-v) + 2*(1-√3*p s (u s))*(-(√3*v)) = 2*s at eq
  unfold slopeVIII
  rw [eq_div_iff hd.ne']
  unfold denomVIII kVIII
  have hy' : 0 < y s (u s) := sqrt_pos.mpr hy
  unfold v a at eq
  field_simp at eq
  linarith only [eq]

theorem StartVIIIScalar.negative (h : StartVIIIScalar s u) :
    deriv u s < 0 := by
  obtain ⟨hy,hk,hd⟩ := bounds h
  have hs : 0 < s := by linarith [h.1]
  have hy' : 0 < y s (u s) := sqrt_pos.mpr hy
  rw [h.slope]
  unfold slopeVIII
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hs) (by positivity)) hd

theorem StartVIIIScalar.startVIII (h : StartVIIIScalar s u) : StartVIII s u :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,deriv u s,h.negative,h.2.2.2.2.hasDerivAt⟩

end Separation.Square.Twelve.Tail

