import Separation.Components

/-! # Rational singular homology in degree zero, directly from endpoint boundaries

A 0-chain is a finitely supported vector on points. A singular 1-simplex is
a path and its boundary is the difference of its endpoints. We only need
the image of the boundary, hence we take the span of weighted differences.
-/
noncomputable section
namespace Separation.Singular
open Components Set Filter Topology
open scoped Classical
variable {X : Type*} [TopologicalSpace X] {K L : Set X}

def boundaries (K : Set X) : Submodule ℚ (K →₀ ℚ) :=
  Submodule.span ℚ {p | ∃ a b : K, JoinedIn K a.val b.val ∧
    ∃ q : ℚ, p = Finsupp.single b q - Finsupp.single a q}

abbrev H0 (K : Set X) := (K →₀ ℚ) ⧸ boundaries K

def incl (i : K ⊆ L) : K → L := fun a => ⟨a.val,i a.property⟩

lemma respects (i : K ⊆ L) :
    boundaries K ≤ (boundaries L).comap (Finsupp.lmapDomain ℚ ℚ (incl i)) := by
  apply Submodule.span_le.mpr
  rintro p ⟨a,b,h,q,rfl⟩
  rw [SetLike.mem_coe,Submodule.mem_comap,map_sub]
  simp only [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
  exact Submodule.subset_span ⟨incl i a,incl i b,h.mono i,q,rfl⟩

def induced (i : K ⊆ L) : H0 K →ₗ[ℚ] H0 L :=
  (boundaries K).mapQ (boundaries L) (Finsupp.lmapDomain ℚ ℚ (incl i)) (respects i)

def label (x : K) : Index K := ⟨connectedComponentIn K x.val,_,x.property,rfl⟩

def rep (C : Index K) : K := ⟨point C,(point_spec C).1⟩

lemma label_rep (C : Index K) : label (rep C) = C :=
  Subtype.ext (point_spec C).2

lemma push_label (i : K ⊆ L) (a : K) : label (incl i a) = push i (label a) := by
  have h : point (label a) ∈ connectedComponentIn K a.val := by
    change point (label a) ∈ (label a).val
    rw [← (point_spec _).2]
    exact mem_connectedComponentIn (point_spec _).1
  exact Subtype.ext (connectedComponentIn_eq (connectedComponentIn_mono _ i h))

abbrev project (K : Set X) := Finsupp.lmapDomain ℚ ℚ (label (K := K))

lemma section_id (v : Index K →₀ ℚ) : project K (Finsupp.lmapDomain ℚ ℚ rep v) = v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => rw [map_add,map_add,ha,hb]
  | single a b => simp only [project,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,label_rep]

lemma surjective (K : Set X) : Function.Surjective (project K) :=
  fun v => ⟨_,section_id v⟩

def HasPaths (K : Set X) := ∀ x ∈ K, ∀ y ∈ connectedComponentIn K x, JoinedIn K x y

lemma boundary_kernel (hk : HasPaths K) : boundaries K = LinearMap.ker (project K) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro p ⟨a,b,h,q,rfl⟩
    have hc : b.val ∈ connectedComponentIn K a.val :=
      (isPathConnected_pathComponentIn a.property).isConnected.isPreconnected.subset_connectedComponentIn
        (mem_pathComponentIn_self a.property) pathComponentIn_subset h
    have he : label a = label b := Subtype.ext (connectedComponentIn_eq hc)
    rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub]
    simp only [project,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,he,sub_self]
  intro v hv
  have h (w : K →₀ ℚ) : w - Finsupp.lmapDomain ℚ ℚ rep (project K w) ∈ boundaries K := by
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [map_add,map_add,add_sub_add_comm]
      exact (boundaries K).add_mem ha hb
    | single a q =>
      simp only [project,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
      have hm : (rep (label a)).val ∈ connectedComponentIn K a.val := by
        change point (label a) ∈ (label a).val
        rw [← (point_spec _).2]
        exact mem_connectedComponentIn (point_spec _).1
      exact Submodule.subset_span ⟨rep (label a),a,(hk _ a.property _ hm).symm,q,rfl⟩
  simpa only [LinearMap.mem_ker.mp hv,map_zero,sub_zero] using h v

def identify (hk : HasPaths K) : H0 K ≃ₗ[ℚ] (Index K →₀ ℚ) :=
  (Submodule.quotEquivOfEq _ _ (boundary_kernel hk)).trans
    (LinearMap.quotKerEquivOfSurjective (project K) (surjective K))

lemma identify_mk (hk : HasPaths K) (v : K →₀ ℚ) :
    identify hk (Submodule.Quotient.mk v) = project K v := by
  simp only [identify,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

lemma natural (hk : HasPaths K) (hl : HasPaths L) (i : K ⊆ L) (w : H0 K) :
    identify hl (induced i w) = Finsupp.lmapDomain ℚ ℚ (push i) (identify hk w) := by
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ w
  rw [induced,Submodule.mapQ_apply,identify_mk,identify_mk]
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | single a q => simp only [project,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,push_label]

theorem cokernel (hk : HasPaths K) (hl : HasPaths L) (i : K ⊆ L) :
    Nonempty ((H0 L ⧸ LinearMap.range (induced i)) ≃ₗ[ℚ]
      ((Index L →₀ ℚ) ⧸ LinearMap.range (Finsupp.lmapDomain ℚ ℚ (push i)))) := by
  refine ⟨Submodule.Quotient.equiv _ _ (identify hl) ?_⟩
  ext w
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨_,⟨v,rfl⟩,rfl⟩
    exact ⟨_,(natural hk hl i v).symm⟩
  rintro ⟨v,rfl⟩
  obtain ⟨x,rfl⟩ := (identify hk).surjective v
  exact ⟨_,⟨x,rfl⟩,natural hk hl i x⟩

end Separation.Singular
