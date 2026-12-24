import Separation.LocalPaths
import Separation.SingularZero
import Separation.EnvelopeFormula

/-! # Cokernel for actual singular zero-chains, in ordinary spacing -/
noncomputable section
namespace Separation.Geometry
open Filter Topology Set Distance Singular Components
open scoped Classical
variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E]
  {T : Finset (V × V)} {n : F → E} {b : F → ℝ} {s : ℝ}

omit [FiniteDimensional ℝ E] in
theorem paths (hc : IsCompact (Level (V := V) n b s 0)) :
    HasPaths (Level (V := V) n b s 0) :=
  fun _ hx _ hy => paths_in_piece hc hx hy

omit [FiniteDimensional ℝ E] in
theorem finite_components (hc : IsCompact (Level (V := V) n b s 0)) :
    Finite (Index (Level (V := V) n b s 0)) := by
  let L := Level (V := V) n b s 0
  letI : CompactSpace L := isCompact_iff_compactSpace.mp hc
  letI : TopologicalSpace (Index L) := ⊥
  letI : DiscreteTopology (Index L) := ⟨rfl⟩
  have ht : Continuous (label (K := L)) := by
    apply continuous_iff_continuousAt.mpr
    intro a
    apply tendsto_const_nhds.congr'
    filter_upwards [(continuous_subtype_val.tendsto a).eventually (local_join hc a.val)] with z hz
    have h : z.val ∈ connectedComponentIn L a.val :=
      (isPathConnected_pathComponentIn a.property).isConnected.isPreconnected.subset_connectedComponentIn
        (mem_pathComponentIn_self a.property) pathComponentIn_subset (hz z.property).symm
    exact Subtype.ext (connectedComponentIn_eq h)
  have hf := (isCompact_range ht).finite_of_discrete
  rw [show Set.range (label (K := L)) = univ from Set.range_eq_univ.mpr
    (fun C => ⟨rep C,label_rep C⟩)] at hf
  exact Set.finite_univ_iff.mp hf

theorem homology_cokernel (H : PairList T) (hs : 0 < s)
    (hc : IsCompact (levelAt (V := V) n b s)) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ i : levelAt (V := V) n b (s+h) ⊆ levelAt n b s,
      Nonempty ((H0 (levelAt (V := V) n b s) ⧸ LinearMap.range (induced i)) ≃ₗ[ℚ]
        (missing V n b (s^2) →₀ ℚ)) := by
  have hp := (squared_increment_tendsto hs).eventually
    (component_cokernel (n := n) (b := b) (s := s^2) H hc)
  filter_upwards [hp] with h he
  have hL : Level (V := V) n b (s^2) (2*s*h+h^2) = levelAt n b (s+h) := by
    ext z
    simp only [levelAt,Level,Set.mem_setOf_eq,RealFeas,add_zero,show s^2+(2*s*h+h^2) = (s+h)^2 by ring]
  rw [hL] at he
  obtain ⟨i,⟨e⟩⟩ := he
  have hk := hc.of_isClosed_subset (isClosed_level n b ((s+h)^2) 0) i
  obtain ⟨f⟩ := Singular.cokernel (paths hk) (paths hc) i
  exact ⟨i,⟨f.trans e⟩⟩

end Separation.Geometry
