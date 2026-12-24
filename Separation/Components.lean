import Separation.Margin
import Mathlib.LinearAlgebra.Finsupp.Supported

/-! # The rational component map

Work in the free-vector-space presentation on connected components.
The path construction and passage to endpoint boundaries follow in Homology.
-/
noncomputable section
namespace Separation
open Set Filter Topology


theorem missing_basis {U W : Type*} (f : U → W) (D : Set W) (hd : ∀ w, w ∉ Set.range f ↔ w ∈ D) :
    Nonempty (((W →₀ ℚ) ⧸ LinearMap.range (Finsupp.lmapDomain ℚ ℚ f)) ≃ₗ[ℚ] (D →₀ ℚ)) := by
  classical
  let m := Finsupp.restrictDom ℚ ℚ D
  have hr := Finsupp.lmapDomain_supported ℚ ℚ f univ
  rw [Finsupp.supported_univ,Submodule.map_top,Set.image_univ] at hr
  have hk : LinearMap.range (Finsupp.lmapDomain ℚ ℚ f) = LinearMap.ker m := by
    rw [hr]
    ext p
    rw [Finsupp.mem_supported',LinearMap.mem_ker]
    constructor
    · intro h
      apply Subtype.ext
      ext w
      by_cases hw : w ∈ D
      · simp [m,Finsupp.restrictDom_apply,hw,h w ((hd w).mpr hw)]
      simp [m,Finsupp.restrictDom_apply,hw]
    intro h w hw
    have he := congrArg (fun a : Finsupp.supported ℚ ℚ D => a.val w) h
    simpa [m,Finsupp.restrictDom_apply,(hd w).mp hw] using he
  have hu : Function.Surjective m :=
    LinearMap.range_eq_top.mp (Finsupp.range_restrictDom D)
  exact ⟨(Submodule.quotEquivOfEq _ _ hk).trans
    ((LinearMap.quotKerEquivOfSurjective m hu).trans (Finsupp.supportedEquivFinsupp D))⟩

namespace Components
variable {X : Type*} [TopologicalSpace X] {L K : Set X}

def Index (L : Set X) := {C : Set X // ∃ x ∈ L, connectedComponentIn L x = C}
def point (C : Index L) : X := Classical.choose C.property
lemma point_spec (C : Index L) :
    point C ∈ L ∧ connectedComponentIn L (point C) = C.val :=
  Classical.choose_spec C.property

def push (h : K ⊆ L) (C : Index K) : Index L :=
  ⟨connectedComponentIn L (point C),point C,h (point_spec C).1,rfl⟩

theorem image_iff (h : K ⊆ L) (C : Index L) :
    C ∈ Set.range (push h) ↔ (C.val ∩ K).Nonempty := by
  constructor
  · rintro ⟨D,rfl⟩
    exact ⟨point D,mem_connectedComponentIn (h (point_spec D).1),(point_spec D).1⟩
  rintro ⟨x,hx,hk⟩
  let D : Index K := ⟨connectedComponentIn K x,x,hk,rfl⟩
  have hp : point D ∈ connectedComponentIn K x := by
    change point D ∈ D.val
    rw [← (point_spec D).2]
    exact mem_connectedComponentIn (point_spec D).1
  rw [← (point_spec C).2] at hx
  refine ⟨D,Subtype.ext ?_⟩
  exact (connectedComponentIn_eq (connectedComponentIn_mono _ h hp)).symm.trans
    ((connectedComponentIn_eq hx).symm.trans (point_spec C).2)

end Components

namespace Geometry
open Components
variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E]
  {T : Finset (V × V)} {n : F → E} {b : F → ℝ} {s : ℝ}

def missing (V : Type*) [Fintype V] (n : F → E) (b : F → ℝ) (s : ℝ) :=
  {C : Index (Level (V := V) n b s 0) | fixedSet n b s (point C) ≠ ∅}

theorem component_cokernel (H : PairList T) (hc : IsCompact (Level (V := V) n b s 0)) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ i : Level (V := V) n b s h ⊆ Level n b s 0,
      Nonempty (((Index (Level (V := V) n b s 0) →₀ ℚ) ⧸
        LinearMap.range (Finsupp.lmapDomain ℚ ℚ (push i))) ≃ₗ[ℚ] (missing V n b s →₀ ℚ)) := by
  filter_upwards [self_mem_nhdsWithin,uniform_survival H hc] with h hh he
  have hp : 0 < h := hh
  have i : Level (V := V) n b s h ⊆ Level n b s 0 :=
    fun _ hy => ⟨fun a b hab => by linarith [hy.1 a b hab],hy.2⟩
  refine ⟨i,missing_basis _ _ (fun C => ?_)⟩
  rw [image_iff,← (point_spec C).2]
  exact not_congr (he _ (point_spec C).1)

end Geometry
end Separation
