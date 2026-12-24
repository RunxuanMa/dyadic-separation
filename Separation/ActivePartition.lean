import Separation.EnvelopePartition

/-! # Refining the common partition by all contact and wall incidences -/
noncomputable section
namespace Separation.Field
open Geometry Distance Filter Topology Set
open scoped RealInnerProductSpace Classical

variable {V F E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E]

theorem Graph.active_partition (n : F → E) (b : F → ℝ) {f : ℝ → V → E}
    (h : Graph f) :
    ∀ᶠ t in cofinite, ∀ᶠ s in 𝓝 t,
      pairs (active (f s) n b (s^2)) = pairs (active (f t) n b (t^2)) ∧
      walls (active (f s) n b (s^2)) = walls (active (f t) n b (t^2)) := by
  let l := fst (X := ℝ) (Y := V → E)
  let r := snd (X := ℝ) (Y := V → E)
  have ep (i : V × V) : Formula (fun t => i ∈ pairs (active (f t) n b (t^2))) := by
    apply h.along (P := fun t x => i ∈ pairs (active x n b (t^2)))
    apply ((Formula.fact (i.1 ≠ i.2)).conj
      (Formula.eq (Term.norm_sq ((D i).comp r)) (Term.sq (.lin l)))).congr
    intro z
    exact (mem_pairs (active z.2 n b (z.1^2)) i).symm
  have ew (w : V × F) : Formula (fun t => w ∈ walls (active (f t) n b (t^2))) := by
    apply h.along (P := fun t x => w ∈ walls (active x n b (t^2)))
    apply (Formula.eq (.lin ((B n w).comp r)) (.const (b w.2))).congr
    intro z
    exact (mem_walls (active z.2 n b (z.1^2)) w).symm
  filter_upwards [eventually_all.mpr (fun i => (ep i).partition),
    eventually_all.mpr (fun w => (ew w).partition)] with t ht hu
  filter_upwards [eventually_all.mpr ht,eventually_all.mpr hu] with s hs hv
  exact ⟨Finset.ext (fun i => iff_of_eq (hs i)),Finset.ext (fun w => iff_of_eq (hv w))⟩

end Separation.Field
