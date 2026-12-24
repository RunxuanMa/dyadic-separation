import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Real.Sign
import Mathlib.Tactic.Linarith

/-! # Signed jumps of real polynomials
We count jumps with their full size. At a root of odd order the weight is twice
the sign to its right. Even orders and nonroots contribute zero. -/
noncomputable section
namespace Separation.Signs
open Polynomial Filter Topology Set Real
open scoped Classical

lemma sign_mul (a b : ℝ) : sign (a*b) = sign a * sign b := by
  rcases lt_trichotomy a 0 with h|rfl|h <;> rcases lt_trichotomy b 0 with g|rfl|g <;>
    simp [*, sign_of_pos, sign_of_neg, mul_neg_of_pos_of_neg, mul_neg_of_neg_of_pos,
      mul_pos_of_neg_of_neg]

lemma sign_pow (a : ℝ) (n : ℕ) : sign (a^n) = sign a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,sign_mul,ih,pow_succ]

def plus (p : ℝ[X]) := sign p.leadingCoeff
def minus (p : ℝ[X]) := plus (p.comp (-X))

lemma tail (p : ℝ[X]) : ∀ᶠ t in atTop, sign (p.eval t) = plus p := by
  unfold plus
  by_cases h : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero h]
    simp
  have hd := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h)
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr (ne_zero_of_degree_gt hd)) with hn|hn
  · filter_upwards [(p.tendsto_atBot_of_leadingCoeff_nonpos hd hn.le).eventually
      (eventually_lt_atBot 0)] with t ht
    exact (sign_of_neg ht).trans (sign_of_neg hn).symm
  filter_upwards [(p.tendsto_atTop_of_leadingCoeff_nonneg hd hn.le).eventually
    (eventually_gt_atTop 0)] with t ht
  exact (sign_of_pos ht).trans (sign_of_pos hn).symm

lemma left_tail (p : ℝ[X]) : ∀ᶠ t in atBot, sign (p.eval t) = minus p := by
  filter_upwards [tendsto_neg_atBot_atTop.eventually (tail (p.comp (-X)))] with t ht
  simpa [eval_comp,minus] using ht

def unitPart (p : ℝ[X]) (a : ℝ) := p /ₘ (X-C a) ^ p.rootMultiplicity a
def right (p : ℝ[X]) (a : ℝ) := sign ((unitPart p a).eval a)
def left (p : ℝ[X]) (a : ℝ) := (-1:ℝ)^p.rootMultiplicity a * right p a
def jump (p : ℝ[X]) (a : ℝ) := right p a - left p a

variable {p q : ℝ[X]} {a : ℝ}

lemma at_factor {n : ℕ} (h : p = (X-C a)^n * q) (hq : q.eval a ≠ 0) :
    p ≠ 0 ∧ p.rootMultiplicity a = n ∧ right p a = sign (q.eval a) := by
  have hz : q ≠ 0 := by intro hh; simp [hh] at hq
  have hp := pow_ne_zero n (X_sub_C_ne_zero a)
  have hm : p.rootMultiplicity a = n := by
    rw [h,mul_comm,rootMultiplicity_mul_X_sub_C_pow hz,rootMultiplicity_eq_zero hq,zero_add]
  refine ⟨h.symm ▸ mul_ne_zero hp hz,hm,?_⟩
  have he := pow_mul_divByMonic_rootMultiplicity_eq p a
  rw [hm] at he
  unfold right unitPart
  rw [hm,mul_left_cancel₀ hp (he.trans h)]

lemma nonroot (h : p.eval a ≠ 0) : right p a = sign (p.eval a) ∧ jump p a = 0 := by
  have hr := (at_factor (p := p) (a := a) (q := p) (n := 0) (by simp) h).2
  exact ⟨hr.2,by simp [jump,left,hr.1]⟩

lemma side_sign (hp : p ≠ 0) (a : ℝ) :
    (∀ᶠ t in 𝓝[>] a, sign (p.eval t) = right p a) ∧
    (∀ᶠ t in 𝓝[<] a, sign (p.eval t) = left p a) := by
  let u := unitPart p a
  have hn : u.eval a ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero a hp
  have he : ∀ᶠ t in 𝓝 a, sign (u.eval t) = right p a := by
    have hc := (u.hasDerivAt a).continuousAt
    rcases hn.lt_or_gt with h|h
    · exact (hc.eventually (gt_mem_nhds h)).mono fun _ ht =>
        (sign_of_neg ht).trans (sign_of_neg h).symm
    exact (hc.eventually (lt_mem_nhds h)).mono fun _ ht =>
      (sign_of_pos ht).trans (sign_of_pos h).symm
  have e (t : ℝ) : sign (p.eval t) = sign (t-a)^p.rootMultiplicity a * sign (u.eval t) := by
    conv_lhs => rw [← pow_mul_divByMonic_rootMultiplicity_eq p a]
    simp only [eval_mul,eval_pow,eval_sub,eval_X,eval_C,sign_mul,sign_pow,u,unitPart]
  constructor
  · filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with t ht h
    rw [e,sign_of_pos (sub_pos.mpr ht),one_pow,one_mul,h]
  filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with t ht h
  rw [e,sign_of_neg (sub_neg.mpr ht),h,left]


lemma constant_of_sides {f : ℝ → ℝ} (h : ∀ a, ∀ᶠ t in 𝓝 a, f t = f a)
    (x y : ℝ) : f x = f y := by
  let S : Set ℝ := {z | f z = f y}
  have ho : IsOpen S := isOpen_iff_mem_nhds.mpr fun a ha =>
    (h a).mono fun _ he => he.trans ha
  have hc : IsClosed S := isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun a ha =>
    (h a).mono fun _ he hz => ha (he.symm.trans hz))
  have hu := IsClopen.eq_univ (s := S) ⟨hc,ho⟩ ⟨y,rfl⟩
  exact (show x ∈ S by rw [hu]; trivial)

lemma telescope (hp : p ≠ 0) (S : Finset ℝ) (hc : ∀ x, p.eval x = 0 → x ∈ S) :
    ∑ x ∈ S, jump p x = plus p - minus p := by
  let b := fun (a x : ℝ) => if x ≤ a then jump p x else 0
  let d := fun a => right p a - ∑ x ∈ S, b a x
  have h (a : ℝ) : ∀ᶠ t in 𝓝 a, d t = d a := by
    have hn : ∀ᶠ t in 𝓝 a, ∀ x ∈ S, x ≠ a → (x < a ∧ x < t) ∨ (a < x ∧ t < x) := by
      rw [Finset.eventually_all]
      intro x _
      rcases lt_trichotomy x a with h|he|h
      · exact (lt_mem_nhds h : ∀ᶠ t in 𝓝 a, x < t).mono fun _ ht _ => .inl ⟨h,ht⟩
      · exact Eventually.of_forall fun _ hx => (hx he).elim
      exact (gt_mem_nhds h : ∀ᶠ t in 𝓝 a, t < x).mono fun _ ht _ => .inr ⟨h,ht⟩
    filter_upwards [hn,eventually_nhdsWithin_iff.mp (side_sign hp a).1,
      eventually_nhdsWithin_iff.mp (side_sign hp a).2] with t ht hr hl
    by_cases he : t = a
    · rw [he]
    have hm : p.eval t ≠ 0 := fun h0 => (ht t (hc t h0) he).elim
      (fun h => lt_irrefl _ h.2) (fun h => lt_irrefl _ h.2)
    have hb : ∀ x ∈ S, x ≠ a → b t x = b a x := by
      intro x hx hn
      rcases ht x hx hn with h|h
      · simp [b,h.1.le,h.2.le]
      simp [b,h.1.not_ge,h.2.not_ge]
    dsimp only [d]
    rw [(nonroot hm).1]
    rcases lt_or_gt_of_ne he with hs|hs
    · rw [hl hs]
      have heq : (∑ x ∈ S, b a x) - (∑ x ∈ S, b t x) = jump p a := by
        rw [← Finset.sum_sub_distrib,Finset.sum_eq_single a]
        · simp [b,hs.not_ge]
        · exact fun x hx hne => sub_eq_zero.mpr (hb x hx hne).symm
        intro ha
        simp [b,hs.not_ge,(nonroot (mt (hc a) ha)).2]
      unfold jump at heq
      linarith
    rw [hr hs]
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    by_cases ha : x = a
    · simp [b,ha,hs.le]
    exact hb x hx ha
  have ht : ∀ᶠ t in atTop, ∀ x ∈ S, x < t :=
    (S.eventually_all).mpr fun x _ => eventually_gt_atTop x
  have hb : ∀ᶠ t in atBot, ∀ x ∈ S, t < x :=
    (S.eventually_all).mpr fun x _ => eventually_lt_atBot x
  obtain ⟨t,ht,ht'⟩ := (ht.and (tail p)).exists
  obtain ⟨u,hu,hu'⟩ := (hb.and (left_tail p)).exists
  have mt : p.eval t ≠ 0 := fun he => lt_irrefl t (ht t (hc t he))
  have mu : p.eval u ≠ 0 := fun he => lt_irrefl u (hu u (hc u he))
  have e := constant_of_sides h t u
  have et : ∑ x ∈ S, b t x = ∑ x ∈ S, jump p x :=
    Finset.sum_congr rfl fun x hx => if_pos (ht x hx).le
  have eu : ∑ x ∈ S, b u x = 0 := Finset.sum_eq_zero fun x hx => if_neg (hu x hx).not_ge
  dsimp only [d] at e
  rw [et,eu,(nonroot mt).1,(nonroot mu).1,ht',hu'] at e
  linarith

end Separation.Signs
