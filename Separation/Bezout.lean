import Separation.Persistence
import Separation.QuadraticRank

/-! # A real Bézout bound for nonsingular quadratic systems -/
noncomputable section
namespace Separation.Quadratic
open Set Filter Topology
variable {X I J : Type*} {u : I → X → ℝ} {m : ℕ}


variable [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [Fintype I]

def regular (f : X → I → ℝ) : Set X :=
  {x | f x = 0 ∧ ∃ A : X →L[ℝ] (I → ℝ), HasStrictFDerivAt f A x ∧ Function.Surjective A}

def coordinates (b : Module.Basis I ℝ X) (i : I) := (b.coord i).toContinuousLinearMap

abbrev chart (b : Module.Basis I ℝ X) := fun i x => coordinates b i x

lemma separates (b : Module.Basis I ℝ X) (x y : X) (h : x ≠ y) :
    ∃ i, chart b i x ≠ chart b i y := by
  by_contra! hn
  apply h
  apply b.repr.injective
  exact Finsupp.ext hn

/-- The degree condition is membership in the span of coordinate products
of length at most two. Singular zeros need not be isolated or finite. -/
theorem real_bezout (f : X → I → ℝ) (b : Module.Basis I ℝ X)
    (hf : ∀ i, (fun x => f x i) ∈ space (chart b) 2) :
    (regular f).Finite ∧ (regular f).ncard ≤ 2 ^ Fintype.card I := by
  classical
  letI := FiniteDimensional.complete ℝ X
  have hb (S : Finset X) (hs : ↑S ⊆ regular f) : S.card ≤ 2 ^ Fintype.card I := by
    have hp := persists_distinct (f := f) (fun x : S => x.val) Subtype.val_injective
      (fun j => hs j.property) (diagonal_strict (coordinates b))
    obtain ⟨t,⟨z,hz,hz'⟩,hbound⟩ := (hp.and (generic_bound (separates b) hf S)).exists
    simpa using hbound z hz (fun j i => congrFun (hz' j) i)
  have hfin : (regular f).Finite := by
    by_contra hn
    obtain ⟨S,hS,hc⟩ := Set.Infinite.exists_subset_card_eq hn (2^Fintype.card I+1)
    exact Nat.not_succ_le_self _ (hc ▸ hb S hS)
  exact ⟨hfin,by rw [Set.ncard_eq_toFinset_card _ hfin];exact hb hfin.toFinset (by simp)⟩

lemma linear_mem (b : Module.Basis I ℝ X) (L : X →L[ℝ] ℝ) :
    (fun x => L x) ∈ space (chart b) 1 := by
  have he : (fun x => L x) = ∑ i, L (b i) • chart b i := by
    funext x
    have h := congrArg L (b.sum_repr x)
    rw [Finset.sum_apply]
    simp only [map_sum,map_smul,smul_eq_mul] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [he]
  exact (space _ _).sum_mem fun i _ => (space _ _).smul_mem _ (coordinate i)

open scoped RealInnerProductSpace

lemma norm_sq_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : Module.Basis I ℝ X) (L : X →L[ℝ] E) : (fun x => ‖L x‖^2) ∈ space (chart b) 2 := by
  let g (i) : X →L[ℝ] ℝ := (innerSL ℝ (L (b i))).comp L
  have he : (fun x => ‖L x‖^2) = ∑ i, chart b i * (fun x => g i x) := by
    funext x
    rw [Finset.sum_apply,← real_inner_self_eq_norm_sq]
    have h := congrArg (fun y => ⟪L y,L x⟫) (b.sum_repr x)
    simp only [map_sum,map_smul,sum_inner,real_inner_smul_left] at h
    exact h.symm
  rw [he]
  apply Submodule.sum_mem
  intro i _
  exact mul_mem (m := 1) (r := 1) (u := chart b) (coordinate i) (linear_mem b (g i))

end Separation.Quadratic
