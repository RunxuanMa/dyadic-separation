import Jammed.LayersWords

/-! # A cover with logarithmically many horizontal axes

Split 18k axes into 3k blocks of six. A mask selects the one axis in
each block given by a word. Pairs of different words select different
axes in at least k blocks, and odd collections toggle at least one axis
in each block.
-/

noncomputable section
namespace Jammed.Layers
open Finset

variable {k s : ℕ}

private def blockIndex (k : ℕ) : Fin (3*k) × Fin 6 ≃ Fin (18*k) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_prod]; simp; omega)

private def mask (x : Word k) : Finset (Fin (18*k)) :=
  univ.image fun i => blockIndex k (i,x i)

private lemma mem_mask (x : Word k) (i : Fin (3*k)) (b : Fin 6) :
    blockIndex k (i,b) ∈ mask x ↔ x i = b := by
  simp [mask]

private lemma graph_injective (x : Word k) :
    Function.Injective fun i => blockIndex k (i,x i) :=
  fun _ _ h => congrArg Prod.fst ((blockIndex k).injective h)

private lemma mask_card (x : Word k) : (mask x).card = 3*k := by
  rw [mask, card_image_of_injective _ (graph_injective x), card_univ, Fintype.card_fin]

private lemma mask_inter (x y : Word k) : (mask x ∩ mask y).card = hits x y := by
  have he : mask x ∩ mask y =
      (univ.filter fun i => x i = y i).image (fun i => blockIndex k (i,x i)) := by
    ext z
    obtain ⟨⟨i,b⟩,rfl⟩ := (blockIndex k).surjective z
    simp only [mem_inter, mem_mask, mem_image, mem_filter, mem_univ, true_and,
      EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨hx,hy⟩
      exact ⟨i,hx.trans hy.symm,rfl,hx⟩
    rintro ⟨i,hxy,rfl,hx⟩
    exact ⟨hx,hxy.symm.trans hx⟩
  rw [he, card_image_of_injective _ (graph_injective x)]
  rfl

private lemma pair_swing (W : Fin s → Word k) {i j : Fin s} (hij : i ≠ j)
    (hh : hits (W i) (W j) ≤ 2*k) :
    2*k ≤ (swing (mask ∘ W) {i,j}).card := by
  have he : swing (mask ∘ W) {i,j} =
      (mask (W i) \ mask (W j)) ∪ (mask (W j) \ mask (W i)) := by
    ext a
    simp only [swing, mem_filter, incidences, sum_insert (notMem_singleton.mpr hij),
      sum_singleton, mem_univ, true_and, mem_union, mem_sdiff, Function.comp_apply]
    by_cases h : a ∈ mask (W i) <;> by_cases h' : a ∈ mask (W j) <;> simp [h,h']
  rw [he, card_union_of_disjoint (by
    exact disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1)]
  have h₁ := card_sdiff_add_card_inter (mask (W i)) (mask (W j))
  have h₂ := card_sdiff_add_card_inter (mask (W j)) (mask (W i))
  rw [inter_comm] at h₂
  rw [mask_inter, mask_card] at h₁ h₂
  omega

private lemma odd_swing (W : Fin s → Word k) (S : Finset (Fin s)) (hS : S.card % 2 ≠ 0) :
    3*k ≤ (swing (mask ∘ W) S).card := by
  let f (a : Fin (18*k)) := ((blockIndex k).symm a).1
  have h : (univ : Finset (Fin (3*k))) ⊆ (swing (mask ∘ W) S).image f := by
    intro i _
    by_contra hn
    have he (b : Fin 6) : incidences (mask ∘ W) S (blockIndex k (i,b)) % 2 = 0 := by
      by_contra h'
      exact hn (mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,h'⟩, by simp [f]⟩)
    have total : ∑ b, incidences (mask ∘ W) S (blockIndex k (i,b)) = S.card := by
      unfold incidences
      rw [sum_comm]
      simp [mem_mask]
    apply hS
    rw [← total, sum_nat_mod]
    simp [he]
  simpa using (card_le_card h).trans card_image_le

/-- Logarithmically many horizontal axes suffice for pitch tending to 1/2. -/
theorem word_cover (hk : 0 < k) (hlo : 6 ≤ s) (hhi : s ≤ 6^k) :
    ∃ E : Fin s → Finset (Fin (18*k)), Cover E (3*k) := by
  obtain ⟨W,hc,hh⟩ := words hk hlo hhi
  refine ⟨mask ∘ W, by omega, by omega, fun i => mask_card (W i), ?_, ?_⟩
  · intro z
    obtain ⟨⟨i,b⟩,rfl⟩ := (blockIndex k).surjective z
    obtain ⟨j,hj⟩ := hc b
    exact ⟨j,(mem_mask _ _ _).mpr (congrFun hj i)⟩
  intro S hS
  left
  have hp := card_pos.mpr hS
  by_cases h₄ : 4 ≤ S.card
  · exact (Nat.mul_le_mul_right (3*k) h₄).trans (Nat.le_add_right _ _)
  by_cases h₂ : S.card = 2
  · have ht : 2*k ≤ (swing (mask ∘ W) S).card := by
      obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp h₂
      exact pair_swing W hij (hh i j hij)
    rw [h₂]
    omega
  have ht := odd_swing W S (by omega)
  have h := Nat.mul_le_mul_right (3*k) hp
  omega

end Jammed.Layers
