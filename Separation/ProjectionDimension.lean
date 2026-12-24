import Separation.LocalDimension

/-! # Dimension of a component by linear projections with interior -/
noncomputable section
namespace Separation.Geometry
open Filter Topology Set
variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E]
  {n : F → E} {b : F → ℝ} {s : ℝ} {x : V → E}

def projectionRanks (A : Set (V → E)) : Set ℕ :=
  {m | ∃ L : (V → E) →ₗ[ℝ] (Fin m → ℝ), (interior (L '' A)).Nonempty}

/-- A linear image with interior forces surjectivity on the span of differences. -/
lemma projection_upper {A : Set (V → E)} {m : ℕ} {ε : ℝ}
    (hm : m ∈ projectionRanks (A ∩ Metric.ball x ε)) :
    m ≤ Module.finrank ℝ (localSpan A x ε) := by
  obtain ⟨L,u,hu⟩ := hm
  obtain ⟨y,⟨hy,hd⟩,rfl⟩ := interior_subset hu
  let R := L.domRestrict (localSpan A x ε)
  have hs : Function.Surjective R := by
    intro v
    have ht : Tendsto (fun t : ℝ => L y + t • v) (𝓝[>] 0) (𝓝 (L y)) := by
      have he : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (he.smul (tendsto_const_nhds (x := v))).const_add (L y)
    have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t,ht0,z,⟨hz,hz'⟩,he⟩ := (hp.and (ht.eventually
      (mem_interior_iff_mem_nhds.mp hu))).exists
    have hw : z-y ∈ localSpan A x ε := Submodule.subset_span ⟨y,hy,hd,z,hz,hz',rfl⟩
    refine ⟨⟨t⁻¹ • (z-y), (localSpan A x ε).smul_mem _ hw⟩,?_⟩
    change L (t⁻¹ • (z-y)) = v
    rw [map_smul,map_sub,he,add_sub_cancel_left,inv_smul_smul₀ ht0.ne']
  have hb := R.finrank_range_le
  rwa [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_pi,Fintype.card_fin] at hb

/-- At every radius, the largest dimension of a linear projection with interior
is exactly the number of free scalar coordinates. This includes dimension zero. -/
theorem projection_dimension (hi : StrictRoom n b) (hx : x ∈ Level n b s 0)
    {ε : ℝ} (hε : 0 < ε) :
    IsGreatest (projectionRanks (piece n b s x ∩ Metric.ball x ε))
      (Module.finrank ℝ E * (Nat.card V - Nat.card (fixedSet n b s x))) := by
  let U := freeSpace (E := E) (fixedSet n b s x)
  rw [← free_dim (E := E)]
  refine ⟨?_,fun m hm => (projection_upper hm).trans_eq (by rw [local_span hi hx hε])⟩
  let e := (Module.finBasis ℝ U).equivFun
  obtain ⟨L,hL⟩ := e.toLinearMap.exists_extend
  obtain ⟨y,_,hd,δ,hδ,hf⟩ := relative_ball hi hx hε
  refine ⟨L,L y,mem_interior_iff_mem_nhds.mpr ?_⟩
  let v := fun z => e.symm (z - L y)
  have hv : Tendsto (fun z => (v z).val) (𝓝 (L y)) (𝓝 0) := by
    have h : Continuous (fun z => (v z).val) :=
      continuous_subtype_val.comp (e.symm.toLinearMap.continuous_of_finiteDimensional.comp
        (continuous_id.sub continuous_const))
    simpa [v] using h.tendsto (L y)
  have hy : Tendsto (fun z => y + (v z).val) (𝓝 (L y)) (𝓝 y) := by simpa using hv.const_add y
  filter_upwards [hv.norm.eventually_lt_const (by simpa using hδ : ‖(0 : V → E)‖ < δ),
    (hy.dist (tendsto_const_nhds (x := x))).eventually_lt_const hd] with z h₁ h₂
  refine ⟨y + (v z).val,⟨hf _ h₁ (v z).property,h₂⟩,?_⟩
  have h : L (v z).val = e (v z) := LinearMap.congr_fun hL (v z)
  rw [map_add,h]
  rw [show v z = e.symm (z - L y) from rfl,e.apply_symm_apply,add_comm,sub_add_cancel]

end Separation.Geometry

namespace Separation.Geometry
open Set
variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E] [Nontrivial E]
  {n : F → E} {b : F → ℝ} {s : ℝ} {x : V → E}

/-- A tuple survives exactly when its component has full dimension,
tested inside any prescribed ball at that tuple. -/
theorem trace_full_dimension (hi : StrictRoom n b) (hx : x ∈ Level n b s 0)
    {ε : ℝ} (hε : 0 < ε) :
    x ∈ Trace n b s ↔ Module.finrank ℝ (V → E) ∈
      projectionRanks (piece n b s x ∩ Metric.ball x ε) := by
  classical
  have h := projection_dimension hi hx hε
  rw [mem_trace_iff, and_iff_right (show RealFeas n b s x 0 from hx)]
  have eq : Module.finrank ℝ (V → E) = Module.finrank ℝ E * Nat.card V := by
    rw [Module.finrank_pi_fintype]
    simp [Nat.card_eq_fintype_card,mul_comm]
  rw [eq]
  change fixedSet n b s x = ∅ ↔ _
  constructor
  · intro he
    have hb := h.1
    rw [he] at hb
    simpa using hb
  intro hm
  have hh := (Nat.le_of_mul_le_mul_left (h.2 hm) (Module.finrank_pos (R := ℝ) (M := E)))
  by_contra hn
  obtain ⟨i,hi⟩ := Set.nonempty_iff_ne_empty.mpr hn
  have h₁ : 0 < Nat.card V := @Nat.card_pos V ⟨i⟩ _
  have h₂ : 0 < Nat.card (fixedSet n b s x) := @Nat.card_pos _ ⟨⟨i,hi⟩⟩ _
  omega

end Separation.Geometry
