import Separation.Interior

/-! # Local dimension via relative balls and the span of local differences -/
noncomputable section
namespace Separation.Geometry
open scoped RealInnerProductSpace
open Deletion Filter Topology Set Distance Contact
variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E]
  {T : Finset (V × V)} {n : F → E} {b : F → ℝ} {s : ℝ} {x : V → E}
  {K : Set (V → E)} {d : ℝ → ℝ} {k : ℕ}


def freeSpace (I : Set V) : Submodule ℝ (V → E) where
  carrier := {v | ∀ i ∈ I, v i = 0}
  add_mem' := by
    intro a b ha hb i hi
    simp [ha i hi,hb i hi]
  smul_mem' := by
    intro r a ha i hi
    simp [ha i hi]
  zero_mem' := fun _ _ => rfl

open scoped Classical in
noncomputable def freeEquiv (I : Set V) :
    freeSpace (E := E) I ≃ₗ[ℝ] ({i // i ∉ I} → E) where
  toFun v i := v.val i.val
  invFun w := ⟨fun i => if hi : i ∈ I then 0 else w ⟨i,hi⟩,fun _ hi => dif_pos hi⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ I
    · exact (dif_pos hi).trans (v.property i hi).symm
    exact dif_neg hi
  right_inv w := by
    funext i
    exact dif_neg i.property
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype V] in
lemma free_dim [Finite V] (I : Set V) :
    Module.finrank ℝ (freeSpace (E := E) I) = Module.finrank ℝ E * (Nat.card V - Nat.card I) := by
  classical
  letI := Fintype.ofFinite V
  rw [(freeEquiv I).finrank_eq,Module.finrank_pi_fintype]
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype_compl,mul_comm]

def localSpan (U : Set (V → E)) (x : V → E) (ε : ℝ) : Submodule ℝ (V → E) :=
  Submodule.span ℝ {v | ∃ y ∈ U, dist y x < ε ∧ ∃ z ∈ U, dist z x < ε ∧ v = z - y}

theorem local_span (hi : StrictRoom n b) (hx : x ∈ Level n b s 0) {ε : ℝ} (hε : 0 < ε) :
    localSpan (piece n b s x) x ε = freeSpace (fixedSet n b s x) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,_,z,hz,_,rfl⟩ i hi
    exact sub_eq_zero.mpr (((same_core hx hz).2 i hi).trans ((same_core hx hy).2 i hi).symm)
  intro v hv
  obtain ⟨y,hy,hd,δ,hδ,hf⟩ := relative_ball hi hx hε
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
    have ht' : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ht'.smul (tendsto_const_nhds (x := v))
  have ht' : Tendsto (fun t : ℝ => y + t • v) (𝓝[>] 0) (𝓝 y) := by simpa using ht.const_add y
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,⟨ht0,ht1⟩,ht2⟩ := ((hp.and (ht.norm.eventually_lt_const
    (by simpa using hδ : ‖(0:V → E)‖ < δ))).and
    ((ht'.dist (tendsto_const_nhds (x := x))).eventually_lt_const hd)).exists
  have hz := hf _ ht1 (fun i h => by rw [Pi.smul_apply,hv i h,smul_zero])
  have hm : t • v ∈ localSpan (piece n b s x) x ε :=
    Submodule.subset_span ⟨y,hy,hd,y+t • v,hz,ht2,(add_sub_cancel_left _ _).symm⟩
  simpa only [inv_smul_smul₀ ht0.ne'] using (localSpan (piece n b s x) x ε).smul_mem t⁻¹ hm

/-- The local dimension is witnessed at every radius by a relatively open ball
and the matching upper bound for the linear span. The threshold here is squared. -/
theorem component_dimension (hi : StrictRoom n b) (hx : x ∈ Level n b s 0)
    {ε : ℝ} (hε : 0 < ε) :
    Module.finrank ℝ (localSpan (piece n b s x) x ε) =
      Module.finrank ℝ E * (Nat.card V - Nat.card (fixedSet n b s x)) := by
  rw [local_span hi hx hε,free_dim]

theorem closure_of_relative_interior (hi : StrictRoom n b) (hx : x ∈ Level n b s 0) :
    closure {y ∈ piece n b s x | ∃ δ : ℝ, 0 < δ ∧ ∀ v : V → E, ‖v‖ < δ →
      v ∈ freeSpace (fixedSet n b s x) → y+v ∈ piece n b s x} = piece n b s x := by
  refine Set.Subset.antisymm ?_ ?_
  · have hc : closure (piece n b s x) ⊆ piece n b s x :=
      isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hx))
        (closure_minimal (connectedComponentIn_subset _ _) (isClosed_level n b s 0))
    exact (closure_mono (fun _ h => h.1)).trans hc
  intro y hy
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨z,hz,hd,hb⟩ := relative_ball hi (connectedComponentIn_subset _ _ hy) hε
  refine ⟨z,?_,(dist_comm y z).trans_lt hd⟩
  rw [piece,connectedComponentIn_eq hy,← (same_core hx hy).1]
  exact ⟨hz,hb⟩

end Separation.Geometry
