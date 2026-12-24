import Separation.SquareCost

/-! # A quantitative exchange bound avoiding any parity assumption -/
noncomputable section
namespace Separation.Square
open Geometry Distance Cube Filter Topology Finset
open scoped RealInnerProductSpace Classical
variable {V : Type*} [Fintype V] {x v : V → Plane} {p q w : Plane}


def gap (p q : Plane) (a : Fin 2) := |p a - q a|
def radius (a b : ℝ) := Real.sqrt (a^2 + b^2)
def flip (p : Plane) (r s : Bool) : Plane :=
  WithLp.toLp 2 ![if r then 1-p 0 else p 0, if s then 1-p 1 else p 1]

lemma flip_corner (h : Corner p) (r s : Bool) : Corner (flip p r s) := by
  have he (a : Fin 2) (t : Bool) :
      (if t then 1-p a else p a) = 0 ∨ (if t then 1-p a else p a) = 1 := by
    cases t <;> rcases h a with he|he <;> simp [he]
  intro i
  fin_cases i
  · exact he 0 r
  exact he 1 s

lemma diameter (hp : Inside p) (hq : Inside q) : ‖p-q‖ ≤ 2 := by
  apply le_trans (mass_ge _)
  simp only [mass,PiLp.sub_apply]
  have h (a) : |p a-q a| ≤ 1 := abs_le.mpr
    ⟨by linarith [(hp a).1,(hq a).2],by linarith [(hp a).2,(hq a).1]⟩
  linarith [h 0,h 1]

lemma radius_eq (p q : Plane) : ‖p-q‖ = radius (gap p q 0) (gap p q 1) := by
  rw [← Real.sqrt_sq (norm_nonneg (p-q)),norm_eq]
  simp only [radius,gap,sq_abs,PiLp.sub_apply]

lemma gap_bit (hp : Corner p) (hq : Corner q) (a) :
    gap p q a = 0 ∨ gap p q a = 1 := by
  rcases hp a with h|h <;> rcases hq a with k|k <;> norm_num [gap,h,k]

lemma flip_dist (hp : Corner p) (hq : Corner q) (r s : Bool) :
    ‖flip p r s-q‖ = radius (if r then 1-gap p q 0 else gap p q 0)
      (if s then 1-gap p q 1 else gap p q 1) := by
  have h (a : Fin 2) (t : Bool) :
      |(if t then 1-p a else p a)-q a| = (if t then 1-gap p q a else gap p q a) := by
    rcases hp a with h|h <;> rcases hq a with k|k <;> cases t <;> norm_num [gap,h,k]
  rw [radius_eq]
  exact congrArg₂ radius (h 0 r) (h 1 s)

def factor (a b : ℝ) :=
  1/50 + 3/4 * (radius a b-radius (1-a) b) + 1/5 * (radius a b-radius (1-a) (1-b))

lemma factor_bound {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    factor a b ≤ a / radius a b - if a = 0 ∧ b = 0 then 1 else 0 := by
  have hlo : 7/5 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  have hhi : Real.sqrt 2 < 3/2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have h : (1:ℝ) / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    rw [div_eq_iff (by positivity)]
    linarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    norm_num [factor,radius,h] <;> linarith

def inward (p w : Plane) := ∀ a, (p a = 0 → 0 ≤ w a) ∧ (p a = 1 → w a ≤ 0)

omit [Fintype V] in
lemma launch_inward (hv : WallDir N B x v) (i) : inward (x i) (v i) := by
  intro a
  constructor
  · intro he
    have h := hv i (.inl a) (by rw [lower];exact he)
    rwa [lower] at h
  intro he
  have h := hv i (.inr a) (by rw [upper,he];rfl)
  rw [upper] at h
  exact neg_nonneg.mp h

lemma penalty_lower (hp : Corner p) (hq : Corner q) (hw : inward p w) :
    mass w / 50 + (3/4*|w 0|) * (‖p-q‖-‖flip p true false-q‖) +
      (3/4*|w 1|) * (‖p-q‖-‖flip p false true-q‖) +
      (1/5*mass w) * (‖p-q‖-‖flip p true true-q‖) ≤ penalty p q w := by
  let a := gap p q 0
  let b := gap p q 1
  have hcoord (i) : w i * (q i-p i) = gap p q i * |w i| := by
    rcases hp i with h|h
    · rw [abs_of_nonneg ((hw i).1 h)]
      rcases hq i with h'|h' <;> norm_num [h,h',gap]
    rw [abs_of_nonpos ((hw i).2 h)]
    rcases hq i with h'|h' <;> norm_num [h,h',gap]
  have he : ⟪q-p,w⟫ = a * |w 0| + b * |w 1| := by
    simp only [PiLp.inner_apply,Fin.sum_univ_two,show ∀ a b : ℝ, ⟪a,b⟫ = b*a from fun _ _ => rfl,
      PiLp.sub_apply,hcoord,a,b]
  have hz : p = q ↔ a = 0 ∧ b = 0 := by
    simp only [a,b,gap,abs_eq_zero,sub_eq_zero]
    exact ⟨fun h => by rw [h];simp,fun h => by ext i;fin_cases i;exact h.1;exact h.2⟩
  have h1 := mul_le_mul_of_nonneg_right (factor_bound (gap_bit hp hq 0) (gap_bit hp hq 1))
    (abs_nonneg (w 0))
  have h2 := mul_le_mul_of_nonneg_right (factor_bound (gap_bit hp hq 1) (gap_bit hp hq 0))
    (abs_nonneg (w 1))
  have sym (a b) : radius a b = radius b a := by rw [radius,radius,add_comm]
  unfold factor at h1 h2
  rw [sym (gap p q 1) (gap p q 0),sym (1-gap p q 1) (gap p q 0),
    sym (1-gap p q 1) (1-gap p q 0)] at h2
  simp only [show (gap p q 1 = 0 ∧ gap p q 0 = 0) ↔ (gap p q 0 = 0 ∧ gap p q 1 = 0) from and_comm] at h2
  rw [penalty,pull,he,norm_sub_rev q,radius_eq,flip_dist hp hq,flip_dist hp hq,flip_dist hp hq]
  simp only [mass,a,b,if_true,Bool.false_eq_true,if_false] at hz ⊢
  simp only [div_eq_mul_inv] at h1 h2 ⊢
  by_cases h : p = q
  · rw [if_pos h]
    simp only [if_pos (hz.mp h)] at h1 h2
    linarith only [h1,h2]
  rw [if_neg h]
  simp only [if_neg (mt hz.mpr h)] at h1 h2
  linarith only [h1,h2]


/-- Summing three legal single-site exchanges absorbs every correction term. -/
lemma penalty_sum (H : ZeroData (allPairs V) N B) (hx : Old (allPairs V) N B 0 x)
    (hv : WallDir N B x v) (i : V) :
    ((Fintype.card V : ℝ)/50-2) * mass (v i) ≤ ∑ j, penalty (x i) (x j) (v i) := by
  have hp := corners H hx i
  have hu (r s) : -(2:ℝ) ≤ ∑ j, (‖x i-x j‖ - ‖flip (x i) r s-x j‖) :=
    (neg_le_neg (diameter (flip_corner hp r s).inside hp.inside)).trans
      (exchange H hx i (flip_corner hp r s).inside)
  have hh := sum_le_sum (s := univ) fun j _ =>
    penalty_lower hp (corners H hx j) (launch_inward hv i)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at hh
  have h1 := mul_le_mul_of_nonneg_left (hu true false) (abs_nonneg (v i 0))
  have h2 := mul_le_mul_of_nonneg_left (hu false true) (abs_nonneg (v i 1))
  have h3 := mul_le_mul_of_nonneg_left (hu true true) (add_nonneg (abs_nonneg (v i 0)) (abs_nonneg (v i 1)))
  unfold mass at *
  linarith only [h1,h2,h3,hh,abs_nonneg (v i 0),abs_nonneg (v i 1)]

theorem cost_lower (H : ZeroData (allPairs V) N B) (hx : Old (allPairs V) N B 0 x)
    (hv : WallDir N B x v) (hn : 200 ≤ Fintype.card V) :
    (Fintype.card V : ℝ)/50 * ∑ i, mass (v i) ≤ zeroCost (allPairs V) x v := by
  have h := sum_le_sum (s := univ) (fun i _ => penalty_sum H hx hv i)
  rw [← mul_sum] at h
  have hn' : (200:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hp : 0 ≤ ∑ i, mass (v i) := sum_nonneg (fun i _ =>
    (norm_nonneg _).trans (mass_ge _))
  linarith [mul_le_mul_of_nonneg_right hn' hp,(cost_bounds x v).1]

end Separation.Square
