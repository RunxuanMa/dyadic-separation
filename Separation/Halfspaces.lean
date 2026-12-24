import Separation.Branch

/-! # Obtaining a finite wall description directly from vertices

Eliminate one nonnegative coefficient at a time in the homogenized cone.
The proof only compares finitely many scalar lower and upper bounds.
-/
noncomputable section
namespace Separation.Path
open Finset
open scoped Classical RealInnerProductSpace
variable {X I : Type*} [AddCommGroup X] [Module ℝ X]

def finitelyCut (K : X → Prop) :=
  ∃ S : Finset (X →ₗ[ℝ] ℝ), ∀ x, K x ↔ ∀ a ∈ S, 0 ≤ a x

lemma cut_zero [FiniteDimensional ℝ X] : finitelyCut (fun x : X => x = 0) := by
  let b := Module.finBasis ℝ X
  refine ⟨(univ.image b.coord) ∪ (univ.image fun i => -b.coord i),fun x => ?_⟩
  constructor
  · rintro rfl f _
    rw [map_zero]
  intro h
  apply b.ext_elem_iff.mpr
  intro i
  rw [map_zero,Finsupp.zero_apply]
  have ha : 0 ≤ b.coord i x := h _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
  have hb : 0 ≤ (-b.coord i) x := h _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
  rw [LinearMap.neg_apply] at hb
  exact le_antisymm (neg_nonneg.mp hb) ha

lemma cut_ray {K : X → Prop} (h : finitelyCut K) (v : X) :
    finitelyCut (fun x => ∃ t : ℝ, 0 ≤ t ∧ K (x - t • v)) := by
  obtain ⟨S,hS⟩ := h
  let P := S.filter (fun a => 0 < a v)
  let N := S.filter (fun a => a v < 0)
  let f (e : (X →ₗ[ℝ] ℝ) × (X →ₗ[ℝ] ℝ)) :=
    (e.1 v)⁻¹ • e.1 - (e.2 v)⁻¹ • e.2
  have ev (a b : X →ₗ[ℝ] ℝ) (x : X) :
      f (a,b) x = a x/a v - b x/b v := by
    simp only [f,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,div_eq_mul_inv]
    ring
  refine ⟨(S.filter fun a => 0 ≤ a v) ∪ (P ×ˢ N).image f,fun x => ?_⟩
  constructor
  · rintro ⟨t,ht,hx⟩
    have he (a) (ha : a ∈ S) : t * a v ≤ a x := by
      have h1 := (hS _).mp hx a ha
      rwa [map_sub,map_smul,smul_eq_mul,sub_nonneg] at h1
    intro a ha
    rcases mem_union.mp ha with h|h
    · obtain ⟨h₀,h₁⟩ := mem_filter.mp h
      exact (mul_nonneg ht h₁).trans (he _ h₀)
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    obtain ⟨ha,hu⟩ := mem_filter.mp ha
    obtain ⟨hb,hl⟩ := mem_filter.mp hb
    rw [ev,sub_nonneg]
    exact ((div_le_iff_of_neg hl).mpr (he _ hb)).trans ((le_div_iff₀ hu).mpr (he _ ha))
  intro h
  let L := insert (0:ℝ) (N.image fun a => a x/a v)
  obtain ⟨t,ht,hm⟩ := L.exists_max_image id (insert_nonempty ..)
  have h0 : 0 ≤ t := hm 0 (mem_insert_self ..)
  refine ⟨t,h0,(hS _).mpr ?_⟩
  intro a ha
  rw [map_sub,map_smul,smul_eq_mul,sub_nonneg]
  rcases lt_trichotomy (a v) 0 with hl|he|hu
  · apply (div_le_iff_of_neg hl).mp
    exact hm _ (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨ha,hl⟩)))
  · rw [he,mul_zero]
    exact h _ (mem_union_left _ (mem_filter.mpr ⟨ha,he.ge⟩))
  apply (le_div_iff₀ hu).mp
  rcases mem_insert.mp ht with ht|ht
  · rw [ht]
    exact div_nonneg (h _ (mem_union_left _ (mem_filter.mpr ⟨ha,hu.le⟩))) hu.le
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
  have hg : (a,b) ∈ P ×ˢ N := mem_product.mpr ⟨mem_filter.mpr ⟨ha,hu⟩,hb⟩
  exact sub_nonneg.mp ((ev a b x) ▸ h _ (mem_union_right _ (mem_image_of_mem f hg)))

lemma cut_span [FiniteDimensional ℝ X] (p : I → X) (S : Finset I) :
    finitelyCut (fun x => ∃ w : I → ℝ, (∀ i ∈ S, 0 ≤ w i) ∧ ∑ i ∈ S, w i • p i = x) := by
  induction S using Finset.induction_on with
  | empty =>
    convert cut_zero (X := X) using 1
    funext x
    simp [eq_comm]
  | @insert i S hi ih =>
    convert cut_ray ih (p i) using 1
    funext x
    apply propext
    constructor
    · rintro ⟨w,hw,he⟩
      rw [sum_insert hi] at he
      exact ⟨w i,hw _ (mem_insert_self ..),w,fun j hj => hw _ (mem_insert_of_mem hj),
        by rw [← he,add_sub_cancel_left]⟩
    rintro ⟨t,ht,w,hw,he⟩
    let u := Function.update w i t
    have hu : u i = t := Function.update_self ..
    have h₁ (j) (hj : j ∈ S) : u j = w j :=
      Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) _ _
    refine ⟨u,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|h
      · rwa [hu]
      rw [h₁ _ h]
      exact hw _ h
    rw [sum_insert hi,hu,sum_congr rfl (g := fun j => w j • p j) (fun j hj => by rw [h₁ _ hj]),he,
      add_sub_cancel]

end Separation.Path
