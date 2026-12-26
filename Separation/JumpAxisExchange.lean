import Separation.JumpAxisPatch

/-! # A corner patch can absorb one extra site -/
noncomputable section
namespace Separation.Square.Jump.AxisPatch
open Geometry Finset
open scoped Classical
variable {n : ℕ} {t : ℝ} {x : Fin n → Plane} {p : Plane}

private theorem replace_sites (ht : 0 < t) (ht' : t ≤ 1/100) (hp : Corner p)
    (hx : x ∈ levelAt N B t) (A : Finset (Fin n)) (hA : A.card ≤ 10405)
    (hsub : ∀ i, Box p (x i) (101*t) → i ∈ A) :
    ∃ y : Fin n → Plane, y ∈ levelAt N B t ∧
      (∀ i, i ∉ A → y i = x i) ∧ ∀ i ∈ A, Box p (y i) (100*t) := by
  obtain ⟨z,hz,hd⟩ := patch hp ht ht'
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := A) (β := Fin 10405)
    (by simpa using hA)
  let y (i : Fin n) := if hi : i ∈ A then z (e ⟨i,hi⟩) else x i
  have keep (i : Fin n) (hi : i ∉ A) : y i = x i := dif_neg hi
  have change' (i : Fin n) (hi : i ∈ A) : y i = z (e ⟨i,hi⟩) := dif_pos hi
  have near (i : Fin n) (hi : i ∈ A) : Box p (y i) (100*t) := by
    rw [change' i hi]
    exact (hz _).2
  have cross (i j) (hi : i ∈ A) (hj : j ∉ A) : t ≤ ‖y i-y j‖ := by
    rw [keep j hj]
    exact (near i hi).dist (fun h => hj (hsub j h))
  refine ⟨y,⟨?_,?_⟩,keep,near⟩
  · intro i j hij
    by_cases hi : i ∈ A
    · rw [add_zero]
      apply pow_le_pow_left₀ ht.le _ 2
      by_cases hj : j ∈ A
      · rw [change' i hi,change' j hj]
        exact hd _ _ (e.injective.ne (fun h => hij (congrArg Subtype.val h)))
      exact cross i j hi hj
    by_cases hj : j ∈ A
    · rw [add_zero,norm_sub_rev]
      exact pow_le_pow_left₀ ht.le (cross j i hj hi) 2
    rw [keep i hi,keep j hj]
    exact hx.1 i j hij
  intro i
  by_cases hi : i ∈ A
  · rw [change' i hi]
    exact inside_iff.mp (hz _).1
  rw [keep i hi]
  exact hx.2 i

/-- A corner outscoring a site by a fixed fraction of n must contain more
points than the corresponding patch of the square grid. -/
theorem corner_count (hn : 10^12 ≤ n) (ht : 0 < t) (ht' : t ≤ 1/10^10)
    (hp : Corner p) (hx : Old (allPairs (Fin n)) N B t x)
    (j : Fin n) (hg : U x (x j) + (n:ℝ)/100 ≤ U x p) :
    10404 < (univ.filter (fun i => Box p (x i) (101*t))).card := by
  let S := univ.filter (fun i => Box p (x i) (101*t))
  let A := insert j S
  by_contra! h
  have hA : A.card ≤ 10405 := (card_insert_le j S).trans (Nat.succ_le_succ h)
  have hc : (A.card:ℝ) ≤ 10405 := by exact_mod_cast hA
  obtain ⟨y,hy,keep,near⟩ := replace_sites ht (by linarith) hp hx.1 A hA
    (fun i hi => mem_insert_of_mem (mem_filter.mpr ⟨mem_univ i,hi⟩))
  have hswap := swap_gain (fun i => inside_iff.mpr (hx.1.2 i))
    (fun i => inside_iff.mpr (hy.2 i)) A keep
  have hi (i : Fin n) (h : i ∈ A) :
      (if i = j then (n:ℝ)/100 else 0) - 402*n*t ≤ U x (y i)-U x (x i) := by
    have hy' := (near i h).close
    rw [norm_sub_rev] at hy'
    have h₁ := mul_le_mul_of_nonneg_left hy' (Nat.cast_nonneg (α := ℝ) n)
    have h₂ := U_le x p (y i)
    by_cases hij : i = j
    · subst i
      rw [if_pos rfl]
      linarith only [h₁,h₂,hg,show 0 ≤ n*t by positivity]
    rw [if_neg hij]
    have hh : Box p (x i) (101*t) :=
      (mem_filter.mp ((mem_insert.mp h).resolve_left hij)).2
    linarith only [h₁,h₂,U_le x (x i) p,
      mul_le_mul_of_nonneg_left hh.close (Nat.cast_nonneg (α := ℝ) n)]
  have hsum := sum_le_sum hi
  have hj : j ∈ A := mem_insert_self _ _
  rw [sum_sub_distrib,sum_ite_eq',if_pos hj,sum_const,nsmul_eq_mul] at hsum
  have hn' : (10:ℝ)^12 ≤ n := by exact_mod_cast hn
  have cost : (A.card:ℝ)*(402*n*t) ≤ (n:ℝ)/1000 := by
    linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ n*t by positivity),
      mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg (α := ℝ) n),hn']
  linarith only [hswap,hsum,cost,maximal_score hx hy,hn',pow_le_pow_left₀ (by positivity) hc 2]

end Separation.Square.Jump.AxisPatch
