import Separation.JumpSwapBase

/-! # Exchanging selected labels for unused high-potential sites

A large potential gap forces one of the two sets to be small. This applies
to every maximum-cardinality strict packing with the stated matching.
-/
noncomputable section
namespace Separation.Square.Jump
open Geometry Distance Finset
open scoped Classical
variable {n : ℕ} {t : ℝ} {x f : Fin n → Plane} {P D : Finset Plane}

/-- Choose k low labels and k high, unused packing sites. The cost for the
remaining labels comes from their simultaneous assignment in the matching. -/
theorem swap_bound (ht : 0 < t) (hp : Pack t P)
    (hx : Old (allPairs (Fin n)) N B t x) (hm : Matching t x P f D)
    {q Δ : ℝ} {k : ℕ}
    (hlo : k ≤ (univ.filter (fun i => U x (x i) ≤ q*n)).card)
    (hhi : k ≤ (D.filter (fun z => (q+Δ)*n ≤ U x z)).card) :
    (k:ℝ)*Δ*n ≤ 26*t*(n:ℝ)^2 + 4*(k:ℝ)^2 := by
  obtain ⟨A,hA,ha⟩ := exists_subset_card_eq hlo
  obtain ⟨C,hC,hc⟩ := exists_subset_card_eq hhi
  let e : A ≃ C := Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe,ha,hc])
  let replace (v : Fin n → Plane) i := if hi : i ∈ A then (e ⟨i,hi⟩).val else v i
  have rin (v : Fin n → Plane) (i) (hi : i ∈ A) :
      replace v i ∈ D ∧ (q+Δ)*n ≤ U x (replace v i) := by
    simp only [replace,dif_pos hi]
    exact mem_filter.mp (hC (e ⟨i,hi⟩).property)
  have rout (v : Fin n → Plane) (i) (hi : i ∉ A) : replace v i = v i :=
    dif_neg hi
  obtain ⟨hinj,hsub,hdist,hDP,_,hdis⟩ := hm
  have hf (i) : replace f i ∈ P := by
    by_cases hi : i ∈ A
    · exact hDP (rin f i hi).1
    rw [rout f i hi]
    exact hsub i
  have hinjf : Function.Injective (replace f) := by
    intro i j h
    by_cases hi : i ∈ A
    · by_cases hj : j ∈ A
      · simp only [replace,dif_pos hi,dif_pos hj] at h
        exact congrArg Subtype.val (e.injective (Subtype.ext h))
      rw [rout f j hj] at h
      exact (hdis j (h ▸ (rin f i hi).1)).elim
    rw [rout f i hi] at h
    by_cases hj : j ∈ A
    · exact (hdis i (h.symm ▸ (rin f j hj).1)).elim
    rw [rout f j hj] at h
    exact hinj h
  have htrace := strict_trace ht (fun i => hp.1 _ (hf i))
    (fun i j hij => hp.2 _ (hf i) _ (hf j) (hinjf.ne hij))
  have hscore := maximal_score hx (trace_subset_level _ _ _ htrace)
  have hxi (i) : Inside (x i) := inside_iff.mpr (hx.1.2 i)
  have hinside (i) : Inside (replace x i) := by
    by_cases hi : i ∈ A
    · exact hp.1 _ (hDP (rin x i hi).1)
    rw [rout x i hi]
    exact hxi i
  have hmove : ∑ i, ‖replace x i-replace f i‖ ≤ 13*t*n := by
    refine le_trans (sum_le_sum fun i _ => ?_) hdist
    by_cases hi : i ∈ A
    · simp only [replace,dif_pos hi,sub_self,norm_zero,norm_nonneg]
    rw [rout x i hi,rout f i hi]
  have hchg := score_change (replace x) (replace f)
  rw [Fintype.card_fin] at hchg
  have hnon : 0 ≤ ∑ i, ‖replace x i-replace f i‖ := sum_nonneg fun _ _ => norm_nonneg _
  have htotal := mul_le_mul_of_nonneg_left hmove (Nat.cast_nonneg (α := ℝ) n)
  have hg := swap_gain hxi hinside A (rout x)
  have hinc : ∑ _i ∈ A, Δ*n ≤ ∑ i ∈ A, (U x (replace x i)-U x (x i)) := by
    refine sum_le_sum fun i hi => ?_
    linarith only [(rin x i hi).2,(mem_filter.mp (hA hi)).2]
  rw [sum_const,nsmul_eq_mul,ha] at hinc
  rw [ha] at hg
  have hcost : 0 ≤ t*(n:ℝ)^2 := by positivity
  linarith only [hg,hinc,hchg,hscore,hnon,htotal,hcost,sq_nonneg (k:ℝ)]

/-- In particular, at most one side can have size at least δn once the
separation is small relative to δ times the potential gap. -/
theorem swap_sparse (ht : 0 < t) (hp : Pack t P)
    (hx : Old (allPairs (Fin n)) N B t x) (hm : Matching t x P f D)
    {q Δ δ : ℝ} (hδ : 0 < δ) (hgap : 8*δ ≤ Δ) (hcnt : 2 ≤ δ*n)
    (hsmall : 104*t < δ*Δ)
    (hhi : δ*n ≤ ((D.filter (fun z => (q+Δ)*n ≤ U x z)).card:ℝ)) :
    ((univ.filter (fun i => U x (x i) ≤ q*n)).card:ℝ) < δ*n := by
  by_contra! hlo
  let k := ⌊δ*n⌋₊
  have hu : (k:ℝ) ≤ δ*n := Nat.floor_le (by positivity)
  have hl : δ*n/2 ≤ (k:ℝ) := by
    have h : δ*n < (k:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have h := swap_bound ht hp hx hm (q := q) (Δ := Δ) (Nat.cast_le.mp (hu.trans hlo))
    (Nat.cast_le.mp (hu.trans hhi))
  have hn : 0 < (n:ℝ) := by
    by_contra! hh
    linarith [mul_nonpos_of_nonneg_of_nonpos hδ.le hh]
  have hk : 8*(k:ℝ) ≤ Δ*n := by
    linarith only [hu,mul_le_mul_of_nonneg_right hgap hn.le]
  have hΔ : 0 < Δ := by linarith
  linarith only [h,mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_right hl (mul_pos hΔ hn).le,
    mul_lt_mul_of_pos_right hsmall (sq_pos_of_pos hn)]

end Separation.Square.Jump
