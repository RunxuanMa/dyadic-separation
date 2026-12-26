import Separation.JumpSize
import Separation.JumpPotentialBase

/-! # Exchange inequalities for unnormalized distance potentials

For a change of k sites, the first variation in the old potentials differs
from the gain in unordered distance by at most 2k² on the upper side.
This estimate applies even to an intermediate tuple that is not separated.
-/
noncomputable section
namespace Separation.Square.Jump
open Geometry Distance Finset
open scoped Classical
variable {n : ℕ} {t : ℝ} {x y : Fin n → Plane} {P : Finset Plane}


def Matching (t : ℝ) (x : Fin n → Plane) (P : Finset Plane)
    (f : Fin n → Plane) (D : Finset Plane) : Prop :=
  Function.Injective f ∧ (∀ i, f i ∈ P) ∧ (∑ i, ‖x i-f i‖ ≤ 13*t*n) ∧
    D ⊆ P ∧ D.card + n = P.card ∧ (∀ i, f i ∉ D)

theorem unused_sites (ht : 0 < t) (hr : Room n t) (hp : Pack t P)
    (hmax : ∀ Q, Pack t Q → Q.card ≤ P.card) (hx : x ∈ levelAt N B t) :
    ∃ (f : Fin n → Plane) (D : Finset Plane), Matching t x P f D := by
  obtain ⟨y,hy,hd,hdist⟩ := transport ht hx hr
  have hcard := fits ht hmax y hy hd
  obtain ⟨f,hf,hf'⟩ := representatives ht hp hmax hcard ∅ y (fun i _ => hy i)
    (fun i _ j _ => hd i j)
  rw [Fintype.card_fin] at hdist
  have hsub : univ.image f ⊆ P := by
    intro p hp'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp'
    exact (hf' i).1
  refine ⟨f,P \ univ.image f,hf,fun i => (hf' i).1,?_,sdiff_subset,?_,?_⟩
  · calc
      _ ≤ ∑ i, (‖x i-y i‖+t) := sum_le_sum fun i _ =>
        (norm_sub_le_norm_sub_add_norm_sub _ (y i) _).trans
          (add_le_add_left ((hf' i).2 (notMem_empty _)) _)
      _ ≤ _ := by
        rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        linarith only [hdist]
  · simpa only [card_image_of_injective _ hf,card_univ,Fintype.card_fin] using
      card_sdiff_add_card_eq_card hsub
  intro i hi
  exact (mem_sdiff.mp hi).2 (mem_image_of_mem _ (mem_univ i))

lemma U_le (x : Fin n → Plane) (z w : Plane) :
    U x z ≤ U x w + (n:ℝ)*‖z-w‖ := by
  calc
    _ ≤ ∑ i, (‖z-w‖+‖w-x i‖) := sum_le_sum fun i _ =>
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = _ := by rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,add_comm,U]

lemma swap_gain (hx : ∀ i, Inside (x i)) (hy : ∀ i, Inside (y i))
    (A : Finset (Fin n)) (he : ∀ i, i ∉ A → y i = x i) :
    2*(∑ i ∈ A, (U x (y i)-U x (x i))) ≤
      score (allPairs (Fin n)) y - score (allPairs (Fin n)) x + 4*(A.card:ℝ)^2 := by
  let v (i : Fin n) : ℝ := if i ∈ A then 1 else 0
  let g i j := ‖y i-x j‖-‖x i-x j‖
  have hpoint (i j) : g i j+g j i ≤ ‖y i-y j‖ - ‖x i-x j‖+4*v i*v j := by
    by_cases hi : i ∈ A
    · by_cases hj : j ∈ A
      · simp only [g,v,if_pos hi,if_pos hj]
        linarith only [diameter (hy i) (hx j),diameter (hy j) (hx i),
          norm_nonneg (y i-y j),norm_nonneg (x j-x i)]
      simp [v,g,hj,he j hj]
    simp only [v,g,if_neg hi,he i hi,zero_mul,mul_zero,add_zero,sub_self,zero_add]
    rw [norm_sub_rev (y j),norm_sub_rev (x j)]
  have ht := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => hpoint i j
  have hg : ∑ i, ∑ j, g i j = ∑ i ∈ A, (U x (y i)-U x (x i)) := by
    simp only [g,sum_sub_distrib]
    rw [← sum_sub_distrib,← sum_sub_distrib (s := A)]
    apply (sum_subset (subset_univ A) ?_).symm
    intro i _ hi
    simp [he i hi]
  have hv : ∑ i, v i = (A.card:ℝ) := by simp [v]
  have hm : (∑ i, ∑ j, 4*v i*v j) = 4*(A.card:ℝ)^2 := by
    simp only [← mul_sum,← sum_mul,hv]
    ring
  simp only [sum_add_distrib,sum_sub_distrib] at ht
  rw [sum_comm (f := fun i j => g j i),hg,hm] at ht
  rw [two_mul,score_all,score_all]
  exact ht

lemma maximal_score (hx : Old (allPairs (Fin n)) N B t x) (hy : y ∈ levelAt N B t) :
    score (allPairs (Fin n)) y ≤ score (allPairs (Fin n)) x := by
  have hc := (square_compact (Fin n)).of_isClosed_subset (isClosed_level N B (t^2) 0)
    (level_subset_zero t)
  rw [hx.2]
  exact (attained (allPairs (Fin n)) hc ⟨y,hy⟩).2 y hy

theorem unused_bound (ht : 0 < t) (hx : Old (allPairs (Fin n)) N B t x)
    (i : Fin n) {z : Plane} (hz : Inside z) (hd : ∀ j, t ≤ ‖z-x j‖) :
    U x z ≤ U x (x i) + 2 := by
  let y := Function.update x i z
  have hyi : y i = z := Function.update_self ..
  have hef (j) (h : j ≠ i) : y j = x j := Function.update_of_ne h ..
  have hy : y ∈ levelAt N B t := by
    refine ⟨fun j k hjk => ?_,fun j => ?_⟩
    · by_cases hj : j = i
      · subst j
        rw [hyi,hef k hjk.symm,add_zero]
        exact pow_le_pow_left₀ ht.le (hd k) _
      by_cases hk : k = i
      · subst k
        rw [hyi,hef j hjk,add_zero,norm_sub_rev]
        exact pow_le_pow_left₀ ht.le (hd j) _
      rw [hef j hj,hef k hk]
      exact hx.1.1 j k hjk
    by_cases hj : j = i
    · rw [hj,hyi]
      exact inside_iff.mp hz
    rw [hef j hj]
    exact hx.1.2 j
  have hg := swap_gain (fun j => inside_iff.mpr (hx.1.2 j))
    (fun j => inside_iff.mpr (hy.2 j)) {i} (fun j hj => hef j (by simpa using hj))
  rw [sum_singleton,hyi,card_singleton,Nat.cast_one] at hg
  linarith only [hg,maximal_score hx hy]

theorem unused_near (ht : 0 < t) (hx : Old (allPairs (Fin n)) N B t x)
    (i : Fin n) {w z : Plane} (hw : ‖x i-w‖ ≤ t)
    (hz : Inside z) (hd : ∀ j, t ≤ ‖z-x j‖) :
    U x z ≤ U x w + (n:ℝ)*t + 2 := by
  linarith only [unused_bound ht hx i hz hd,U_le x (x i) w,
    mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) n)]

end Separation.Square.Jump
