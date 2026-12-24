import Separation.SignedJumps
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Ring

/-! # Polynomial Cauchy index and Sturm–Tarski queries over the reals
The index uses twice the customary normalization, so all summands are integral.
The denominator comes first. -/
noncomputable section
namespace Separation.Signs
open Polynomial Real
open scoped Classical
variable {p q r t : ℝ[X]} {a : ℝ}

def pole (p q : ℝ[X]) (a : ℝ) := q ≠ 0 ∧ q.rootMultiplicity a < p.rootMultiplicity a
def weight (p q : ℝ[X]) (a : ℝ) := if pole p q a then jump (p*q) a else 0
def rootsOf (p : ℝ[X]) := p.roots.toFinset
def idx (p q : ℝ[X]) := ∑ a ∈ rootsOf p, weight p q a
def query (p q : ℝ[X]) := ∑ a ∈ rootsOf p, sign (q.eval a)

lemma mem (hp : p ≠ 0) : a ∈ rootsOf p ↔ p.eval a = 0 :=
  Multiset.mem_toFinset.trans (mem_roots hp)

lemma enlarge (p q : ℝ[X]) {S : Finset ℝ} (h : rootsOf p ⊆ S) :
    idx p q = ∑ a ∈ S, weight p q a := by
  refine Finset.sum_subset h fun a _ hn => if_neg fun hh => ?_
  have he := rootMultiplicity_pos'.mp (lt_of_le_of_lt (Nat.zero_le _) hh.2)
  exact hn ((mem he.1).mpr he.2)

lemma reciprocity (hp : p ≠ 0) (hq : q ≠ 0) :
    idx p q + idx q p = plus (p*q) - minus (p*q) := by
  let S := rootsOf p ∪ rootsOf q
  rw [enlarge p q (S := S) Finset.subset_union_left,
      enlarge q p (S := S) Finset.subset_union_right,← Finset.sum_add_distrib,
      ← telescope (mul_ne_zero hp hq) S (by simp [S,mem hp,mem hq])]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [weight,pole,hp,hq,ne_eq,not_false_eq_true,true_and,mul_comm q p]
  rcases lt_trichotomy (p.rootMultiplicity a) (q.rootMultiplicity a) with h|h|h
  · simp [h,h.not_gt]
  · simp [h,jump,left,rootMultiplicity_mul (mul_ne_zero hp hq),pow_add,
      ← mul_pow]
  simp [h,h.not_gt]

lemma factor (p : ℝ[X]) (a : ℝ) :
    p = (X-C a)^p.rootMultiplicity a * unitPart p a :=
  (pow_mul_divByMonic_rootMultiplicity_eq p a).symm

lemma prod_right (hp : p ≠ 0) (hq : q ≠ 0) (a : ℝ) :
    right (p*q) a = right p a * right q a := by
  have h : p*q = (X-C a)^(p.rootMultiplicity a + q.rootMultiplicity a) *
      (unitPart p a * unitPart q a) := by
    rw [pow_add,mul_mul_mul_comm,← factor,← factor]
  have hn : (unitPart p a * unitPart q a).eval a ≠ 0 := by
    rw [eval_mul]
    exact mul_ne_zero (eval_divByMonic_pow_rootMultiplicity_ne_zero a hp)
      (eval_divByMonic_pow_rootMultiplicity_ne_zero a hq)
  rw [(at_factor h hn).2.2,eval_mul,sign_mul]
  rfl

lemma positive_change {c : ℝ} (hc : 0 < c) (h : r = C c * q + p * t)
    (ha : pole p q a) : pole p r a ∧ jump (p*q) a = jump (p*r) a := by
  obtain ⟨hq,hm⟩ := ha
  have hp := (rootMultiplicity_pos'.mp (lt_of_le_of_lt (Nat.zero_le _) hm)).1
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_lt hm
  let u := C c * unitPart q a + (X-C a)^(n+1) * unitPart p a * t
  have hr : r = (X-C a)^q.rootMultiplicity a * u := by
    have he := factor p a
    rw [hn,show q.rootMultiplicity a + n + 1 = q.rootMultiplicity a + (n+1) by omega,
      pow_add] at he
    rw [h]
    conv_lhs => rw [factor q a,he]
    dsimp only [u]
    ring
  have hu : u.eval a = c * (unitPart q a).eval a := by simp [u]
  obtain ⟨hr0,he,hv⟩ := at_factor hr (by rw [hu];exact mul_ne_zero hc.ne' (eval_divByMonic_pow_rootMultiplicity_ne_zero a hq))
  have he' : right r a = right q a := by rw [hv,hu,sign_mul,sign_of_pos hc,one_mul];rfl
  refine ⟨⟨hr0,he.trans_lt hm⟩,?_⟩
  simp only [jump,left,rootMultiplicity_mul (mul_ne_zero hp hq),
    rootMultiplicity_mul (mul_ne_zero hp hr0),he,prod_right hp hq,prod_right hp hr0,he']

lemma adjust {c : ℝ} (hc : 0 < c) (h : r = C c * q + p * t) : idx p r = idx p q := by
  unfold idx
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hq : pole p q a
  · obtain ⟨hr,he⟩ := positive_change hc h hq
    simp [weight,hr,hq,he]
  have hr : ¬ pole p r a := by
    intro ha
    have e : q = C c⁻¹ * r + p * (-(C c⁻¹ * t)) := by
      rw [h,mul_add,← mul_assoc,← map_mul,inv_mul_cancel₀ hc.ne',map_one]
      ring
    exact hq (positive_change (inv_pos.mpr hc) e ha).1
  simp [weight,hq,hr]


lemma derivative_right (hp : p ≠ 0) (ha : p.eval a = 0) :
    derivative p ≠ 0 ∧ right (derivative p) a = right p a := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero ((rootMultiplicity_pos hp).mpr ha).ne'
  let u := C (↑(m+1 : ℕ) : ℝ) * unitPart p a + (X-C a) * derivative (unitPart p a)
  have h : derivative p = (X-C a)^m * u := by
    have he := factor p a
    rw [hm] at he
    conv_lhs => rw [he,derivative_mul,derivative_pow,derivative_sub,derivative_X,derivative_C,
      Nat.succ_sub_one,pow_succ]
    dsimp only [u]
    ring
  have hu : u.eval a = (↑(m+1 : ℕ) : ℝ) * (unitPart p a).eval a := by simp [u]
  have hn : 0 < (↑(m+1 : ℕ) : ℝ) := by positivity
  have hv : u.eval a ≠ 0 := by
    rw [hu]
    exact mul_ne_zero hn.ne' (eval_divByMonic_pow_rootMultiplicity_ne_zero a hp)
  obtain ⟨h0,_,he⟩ := at_factor h hv
  exact ⟨h0,by rw [he,hu,sign_mul,sign_of_pos hn,one_mul];rfl⟩

lemma at_root (hp : p ≠ 0) (ha : p.eval a = 0) (q : ℝ[X]) :
    weight p (derivative p * q) a = 2 * sign (q.eval a) := by
  obtain ⟨hn,hr⟩ := derivative_right hp ha
  have hm := (rootMultiplicity_pos hp).mpr ha
  have hd := derivative_rootMultiplicity_of_root (show p.IsRoot a from ha)
  by_cases hq : q.eval a = 0
  · have h : ¬ pole p (derivative p * q) a := by
      rintro ⟨h0,he⟩
      have hg := (rootMultiplicity_pos (right_ne_zero_of_mul h0)).mpr hq
      rw [rootMultiplicity_mul h0,hd] at he
      omega
    simp [weight,h,hq]
  have hq' : q ≠ 0 := by rintro rfl; simp at hq
  have h0 := mul_ne_zero hn hq'
  have he : (derivative p * q).rootMultiplicity a = p.rootMultiplicity a - 1 := by
    rw [rootMultiplicity_mul h0,hd,rootMultiplicity_eq_zero hq,add_zero]
  have h : pole p (derivative p * q) a := ⟨h0,by omega⟩
  have hs : (-1:ℝ)^((p * (derivative p*q)).rootMultiplicity a) = -1 := by
    rw [rootMultiplicity_mul (mul_ne_zero hp h0),he]
    exact Odd.neg_one_pow ⟨p.rootMultiplicity a - 1,by omega⟩
  rw [weight,if_pos h,jump,left,hs,prod_right hp h0,prod_right hn hq',hr,(nonroot hq).1]
  have hv : (unitPart p a).eval a ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero a hp
  rcases sign_apply_eq_of_ne_zero _ hv with h|h <;> simp [right,h] <;> ring

theorem sturm_tarski (p q : ℝ[X]) : idx p (derivative p * q) = 2 * query p q := by
  by_cases hp : p = 0
  · simp [hp,idx,query,rootsOf]
  rw [idx,query,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a ha => at_root hp ((mem hp).mp ha) q

end Separation.Signs
