import Separation.SignTests

/-! # Simultaneous sign conditions on the distinct roots of a polynomial -/
noncomputable section
namespace Separation.Signs
open Polynomial Real
open scoped Classical

lemma positive_sign {a b : ℝ} (h : sign a = sign b) : (0 < a) = (0 < b) := by
  have he (x : ℝ) : 0 < x ↔ sign x = 1 := by
    rcases lt_trichotomy x 0 with he|rfl|he
    · norm_num [sign_of_neg he,he.not_gt]
    · simp
    simp [sign_of_pos he,he]
  rw [propext (he a),h,propext (he b)]

lemma mask (a b : ℝ) (P D : Prop) [Decidable D] :
    (if (0 < a) = P ∧ D then sign b else 0) =
      if P then ((if D then sign (b*a) else 0) + (if D then sign (b*a*a) else 0)) / 2
      else (if D then sign b else 0) -
        ((if D then sign (b*a) else 0) + (if D then sign (b*a*a) else 0)) / 2 := by
  by_cases hd : D
  · simp only [hd,and_true,if_true,sign_mul]
    rcases lt_trichotomy a 0 with h|rfl|h
    · by_cases hp : P <;> simp [h.not_gt,sign_of_neg h,hp]
    · by_cases hp : P <;> simp [hp]
    by_cases hp : P <;> simp [h,sign_of_pos h,hp]
  simp [hd]

variable {A I : Type} [CommRing A]
    (p : A[X]) (f : I → A[X]) (r : I → Prop)

def count (S : Finset I) (w : A[X]) (x : A →+* ℝ) :=
  ∑ t ∈ rootsOf (p.map x),
    if ∀ i ∈ S, (0 < (f i |>.map x).eval t) = r i then sign ((w.map x).eval t) else 0

lemma countTest (S : Finset I) (w : A[X]) : Tests (count p f r S w) := by
  induction S using Finset.induction_on generalizing w with
  | empty =>
    simpa [count,query] using queryTest p w
  | @insert i S hi ih =>
    have he (x : A →+* ℝ) :
        count p f r (insert i S) w x =
        (if r i then 0 else count p f r S w x) +
        (if r i then 1 else -1) *
          ((count p f r S (w*f i) x + count p f r S (w*f i*f i) x) / 2) := by
      by_cases hp : r i
      · simp only [hp,if_true,zero_add,one_mul,count,← Finset.sum_add_distrib,div_eq_mul_inv,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        simpa only [hp,if_true,Finset.forall_mem_insert,Polynomial.map_mul,eval_mul,div_eq_mul_inv] using
          mask (((f i).map x).eval a) ((w.map x).eval a) (r i)
            (∀ j ∈ S, (0 < ((f j).map x).eval a) = r j)
      simp only [hp,if_false,neg_one_mul,← sub_eq_add_neg,count,← Finset.sum_add_distrib,
        div_eq_mul_inv,Finset.sum_mul,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      simpa only [hp,if_false,Finset.forall_mem_insert,Polynomial.map_mul,eval_mul,div_eq_mul_inv] using
        mask (((f i).map x).eval a) ((w.map x).eval a) (r i)
          (∀ j ∈ S, (0 < ((f j).map x).eval a) = r j)
    apply ((ih w).pair ((ih (w*f i)).pair (ih (w*f i*f i)))).of_eq
    intro x y h
    simp only [Prod.mk.injEq] at h
    rw [he,he,h.1,h.2.1,h.2.2]

def pattern (f : I → A[X]) (x : A →+* ℝ) (t : ℝ) : I → Prop :=
  fun i => 0 < ((f i).map x).eval t

theorem rootTest [Fintype I] :
    Tests (fun x : A →+* ℝ => ∃ t ∈ rootsOf (p.map x), pattern f x t = r) := by
  have he (x : A →+* ℝ) : (∃ t ∈ rootsOf (p.map x), pattern f x t = r) ↔
      count p f r Finset.univ 1 x ≠ 0 := by
    simp only [count,Finset.mem_univ,true_implies,Polynomial.map_one,eval_one,sign_one]
    simp only [← funext_iff]
    unfold pattern
    constructor
    · rintro ⟨t,ht,he⟩
      exact ne_of_gt (Finset.sum_pos' (fun _ _ => by split <;> norm_num)
        ⟨t,ht,by rw [if_pos he];norm_num⟩)
    intro hn
    by_contra! hh
    exact hn (Finset.sum_eq_zero fun t ht => if_neg (hh t ht))
  apply (countTest p f r Finset.univ 1).of_eq
  intro x y h
  rw [propext (he x),propext (he y),h]

end Separation.Signs
