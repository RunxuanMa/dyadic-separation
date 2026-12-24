import Separation.Cube
import Mathlib.Data.Nat.Sqrt

/-! # Ordered-pair identities and corner exchanges in the square -/
noncomputable section
namespace Separation.Square
open Geometry Distance Cube Filter Topology Finset
open scoped RealInnerProductSpace Classical

abbrev Plane := Space (Fin 2)
abbrev N := normal (Fin 2)
abbrev B := offset (Fin 2)
def allPairs (V : Type*) [Fintype V] := (univ : Finset V).offDiag
def Corner (p : Plane) := ∀ a, p a = 0 ∨ p a = 1
def Inside (p : Plane) := ∀ a, 0 ≤ p a ∧ p a ≤ 1
def mass (w : Plane) := |w 0| + |w 1|
variable {V : Type*} [Fintype V] {x v : V → Plane} {p q w : Plane}


lemma norm_eq (p : Plane) : ‖p‖^2 = (p 0)^2 + (p 1)^2 := by
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs]

lemma mass_ge (p : Plane) : ‖p‖ ≤ mass p := by
  unfold mass
  nlinarith [norm_eq p,sq_abs (p 0),sq_abs (p 1),abs_nonneg (p 0),abs_nonneg (p 1),
    mul_nonneg (abs_nonneg (p 0)) (abs_nonneg (p 1))]

lemma inside_iff : Inside p ↔ p ∈ container N B := by
  constructor
  · rintro h (i|i)
    · rw [lower];exact (h i).1
    rw [upper];exact neg_le_neg (h i).2
  intro h a
  have hl := h (.inl a)
  have hr := h (.inr a)
  rw [lower] at hl
  rw [upper] at hr
  exact ⟨hl,neg_le_neg_iff.mp hr⟩

lemma Corner.inside (hp : Corner p) : Inside p := by
  intro a
  rcases hp a with h|h <;> simp [h]

lemma corners (H : ZeroData (allPairs V) N B) (hx : Old (allPairs V) N B 0 x) (i) :
    Corner (x i) := by
  intro a
  by_contra! hn
  have h : EuclideanSpace.single a (1:ℝ) = (0:Plane) := by
    apply zero_fixed H hx i
    rintro (j|j) hj
    · rw [lower] at hj ⊢
      have he : a ≠ j := fun h => hn.1 (h.symm ▸ hj)
      simp [EuclideanSpace.single_apply,he.symm]
    rw [upper] at hj ⊢
    have he : a ≠ j := fun h => hn.2 (h.symm ▸ neg_injective hj)
    simp [EuclideanSpace.single_apply,he.symm]
  have hh := congrArg (fun y : Plane => y a) h
  simp [EuclideanSpace.single_apply] at hh

lemma off_sum (g : V → V → ℝ) (hg : ∀ i, g i i = 0) :
    ∑ e ∈ allPairs V, g e.1 e.2 = ∑ i, ∑ j, g i j := by
  rw [← show ∑ e : V × V, g e.1 e.2 = ∑ i, ∑ j, g i j from Fintype.sum_prod_type _]
  apply sum_subset (subset_univ _)
  intro e _ he
  have h : e.1 = e.2 := by simpa [allPairs,mem_offDiag] using he
  rw [h,hg]

lemma score_all (x : V → Plane) :
    score (allPairs V) x = ∑ i, ∑ j, ‖x i-x j‖ :=
  off_sum (fun i j => ‖x i-x j‖) (by simp)

lemma exchange (H : ZeroData (allPairs V) N B) (hx : Old (allPairs V) N B 0 x)
    (i : V) (hp : Inside p) :
    ∑ j, (‖x i-x j‖ - ‖p-x j‖) ≥ -‖p-x i‖ := by
  let y := Function.update x i p
  have hy : y ∈ levelAt N B 0 := by
    refine ⟨fun j k _ => by simp,fun j => ?_⟩
    by_cases h : j = i
    · subst j
      rw [show y i = p from Function.update_self ..]
      exact inside_iff.mp hp
    rw [show y j = x j from Function.update_of_ne h ..]
    exact hx.1.2 j
  let f j := ‖x i-x j‖ - ‖p-x j‖ + if j = i then ‖p-x i‖ else 0
  have hf : f i = 0 := by simp [f]
  have he (j k) : ‖x j-x k‖ - ‖y j-y k‖ =
      (if j = i then f k else 0) + (if k = i then f j else 0) := by
    by_cases hj : j = i
    · subst j
      by_cases hk : k = i
      · subst k;simp [hf]
      simp [y,f,hk]
    by_cases hk : k = i
    · subst k
      rw [norm_sub_rev,norm_sub_rev (y j)]
      simp [y,f,hj]
    simp [y,hj,hk]
  have hb : 0 ≤ score (allPairs V) x - score (allPairs V) y := sub_nonneg.mpr
    ((ZeroData.max H hy).trans hx.2.ge)
  rw [score_all,score_all,← sum_sub_distrib] at hb
  simp only [← sum_sub_distrib,he,sum_add_distrib] at hb
  have hf' : 0 ≤ ∑ j, f j := by
    have ht : (∑ j, ∑ k, if j = i then f k else 0) = ∑ k, f k := by
      rw [sum_comm]
      simp
    rw [ht] at hb
    simp only [sum_ite_eq',mem_univ,if_true] at hb
    linarith
  simp only [f,sum_add_distrib,sum_ite_eq',mem_univ,if_true] at hf'
  linarith

def pull (p q w : Plane) := ⟪q-p,w⟫ / ‖q-p‖
def penalty (p q w : Plane) := pull p q w - if p = q then mass w else 0
def variation (p q w z : Plane) :=
  pull p q w + pull q p z - if p = q then ‖w-z‖ else 0

lemma cost_all (x v : V → Plane) :
    zeroCost (allPairs V) x v = ∑ i, ∑ j, variation (x i) (x j) (v i) (v j) := by
  rw [← off_sum (fun i j => variation (x i) (x j) (v i) (v j))
    (by simp [variation,pull]),zeroCost,gradient_apply,score,splitPairs,tiedPairs,
    sum_filter,sum_filter,← sum_neg_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  unfold variation pull
  by_cases h : x e.1 = x e.2
  · simp [h]
  simp only [h,ne_eq,not_false_eq_true,if_true,if_false,sub_zero,inner_sub_right]
  rw [← neg_sub (x e.1) (x e.2),inner_neg_left,norm_neg,sub_div,neg_div]
  ring

lemma pull_le (p q w : Plane) : pull p q w ≤ mass w := by
  unfold pull
  apply le_trans _ (mass_ge w)
  by_cases h : q-p = 0
  · simp [h]
  rw [div_le_iff₀ (norm_pos_iff.mpr h),mul_comm]
  exact real_inner_le_norm _ w

lemma cost_bounds (x v : V → Plane) :
    2 * ∑ i, ∑ j, penalty (x i) (x j) (v i) ≤ zeroCost (allPairs V) x v ∧
    zeroCost (allPairs V) x v ≤ 2 * Fintype.card V * ∑ i, mass (v i) := by
  rw [cost_all]
  have h (i j) : penalty (x i) (x j) (v i) + penalty (x j) (x i) (v j) ≤
      variation (x i) (x j) (v i) (v j) := by
    unfold penalty variation
    by_cases he : x i = x j
    · rw [he,if_pos rfl,if_pos rfl,if_pos rfl]
      linarith [norm_sub_le (v i) (v j),mass_ge (v i),mass_ge (v j)]
    simp only [if_neg he,if_neg (Ne.symm he),sub_zero,le_refl]
  constructor
  · have ht := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => h i j
    simp only [sum_add_distrib] at ht
    rw [two_mul]
    conv_lhs => rhs;rw [sum_comm]
    exact ht
  calc
    _ ≤ ∑ i : V, ∑ j : V, (mass (v i)+mass (v j)) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      unfold variation
      apply le_trans (sub_le_self _ (by split <;> positivity))
      exact add_le_add (pull_le ..) (pull_le ..)
    _ = _ := by simp [sum_add_distrib,← mul_sum];ring

end Separation.Square
