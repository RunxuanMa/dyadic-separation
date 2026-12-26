import Jammed.AlphabetSites

/-! # Independent fillings preserve separation, box constraints and rigidity

The decoder recovers both the original scaffold and each translated
filling from the resulting unlabelled point set. It needs no choice of
labels for the original scaffold.
-/

noncomputable section
namespace Jammed.Plane.Alphabet
open Finset Jammed.Population

variable {ι : Type*} [Fintype ι] {K L : Finset Pt} {c : ι → Pt}
  {f g : ι → Gaps.Filling} {p : Pt}

def graft (K : Finset Pt) (c : ι → Pt) (f : ι → Gaps.Filling) : Finset Pt :=
  K ∪ univ.biUnion (blockAt c f)

theorem mem_graft : p ∈ graft K c f ↔ p ∈ K ∨ ∃ i, p ∈ blockAt c f i := by
  simp [graft]

theorem Sites.graft_card (h : Sites K c) (f : ι → Gaps.Filling) :
    (graft K c f).card = K.card + ∑ i, Gaps.weight (f i) := by
  have hd : Disjoint K (univ.biUnion (blockAt c f)) := by
    rw [disjoint_left]
    intro p hp hmem
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hmem
    exact not_lt_of_ge (block_near hi) (h.outside i hp)
  have hpair : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint (blockAt c f) := by
    intro i _ j _ hn
    rw [Function.onFun,disjoint_left]
    intro p hp hq
    exact hn (h.unique_site (block_near hp) (block_near hq))
  rw [graft,card_union_of_disjoint hd,card_biUnion hpair]
  apply congrArg (K.card + ·)
  apply sum_congr rfl
  intro i _
  rw [blockAt,card_image_of_injective _ (fun _ _ h => add_left_cancel h),realize_card]

theorem Sites.graft_sep (h : Sites K c) (f : ι → Gaps.Filling) :
    Separated (graft K c f) := by
  intro p hp q hq hn
  rcases mem_graft.mp hp with hp | ⟨i,hi⟩ <;> rcases mem_graft.mp hq with hq | ⟨j,hj⟩
  · exact h.sep _ hp _ hq hn
  · rw [dist_comm]
    exact h.block_sep hj hp
  · exact h.block_sep hi hq
  · by_cases he : i = j
    · subst j
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
      rw [dist_translate]
      exact (sound (f i)).1.sep _ hx _ hy (fun hxy => hn (congrArg (c i + ·) hxy))
    · exact (h.block_far he hi hj).le

theorem Sites.graft_box (h : Sites K c) {w : ℝ} (hb : Boxed w K) (f : ι → Gaps.Filling) :
    Boxed w (graft K c f) := by
  intro p hp
  rcases mem_graft.mp hp with hp | ⟨_,hp⟩
  · exact hb _ hp
  · exact h.block_box hb hp

theorem Sites.graft_pin (h : Sites K c) {m : ℕ} (hp : Pinned m K) (f : ι → Gaps.Filling) :
    Pinned m (graft K c f) := by
  intro v hv
  have hs : K ⊆ graft K c f := subset_union_left
  have hb : Play m K v := ⟨fun p h₁ q h₂ => hv.strut p (hs h₁) q (hs h₂),
    fun _ h₁ => hv.loX _ (hs h₁),fun _ h₁ => hv.hiX _ (hs h₁),
    fun _ h₁ => hv.loY _ (hs h₁),fun _ h₁ => hv.hiY _ (hs h₁)⟩
  have hzero := hp v hb
  intro p hmem
  rcases mem_graft.mp hmem with hmem | ⟨i,hi⟩
  · exact hzero _ hmem
  · have hr : Cage (graft K c f) v (c i) :=
      fun j hj => ⟨hs (h.rim i ⟨j,hj⟩),hzero _ (h.rim i ⟨j,hj⟩)⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact lock_letter (f i) hv.strut hr
      (fun y hy => mem_graft.mpr (.inr ⟨i,mem_image_of_mem _ hy⟩)) x hx

theorem Sites.read_frame (h : Sites K c) (f : ι → Gaps.Filling) :
    (graft K c f).filter (fun p => ∀ i, 8 < dist2 (c i) p) = K := by
  ext p
  rw [mem_filter,mem_graft]
  constructor
  · rintro ⟨hp | ⟨i,hi⟩,hout⟩
    · exact hp
    · exact (not_lt_of_ge (block_near hi) (hout i)).elim
  · exact fun hp => ⟨.inl hp, fun i => h.outside i hp⟩

theorem Sites.read_block (h : Sites K c) (f : ι → Gaps.Filling) (i : ι) :
    (graft K c f).filter (fun p => dist2 (c i) p ≤ 8) = blockAt c f i := by
  ext p
  rw [mem_filter,mem_graft]
  constructor
  · rintro ⟨hp | ⟨j,hj⟩,hin⟩
    · exact (not_lt_of_ge hin (h.outside i hp)).elim
    · rwa [h.unique_site hin (block_near hj)]
  · exact fun hp => ⟨.inr ⟨i,hp⟩,block_near hp⟩

/-- When the site locations are common, the point set determines both the
scaffold and the assignment. -/
theorem graft_unique (h : Sites K c) (h' : Sites L c) (he : graft K c f = graft L c g) :
    K = L ∧ f = g := by
  constructor
  · rw [← h.read_frame f,he,h'.read_frame]
  · funext i
    apply realize_injective
    have hb : blockAt c f i = blockAt c g i := by
      rw [← h.read_block f i,he,h'.read_block]
    have he' := congrArg (fun D : Finset Pt => D.image (fun x => x - c i)) hb
    simpa only [blockAt,image_image,Function.comp_def,add_sub_cancel_left,image_id'] using he'

end Jammed.Plane.Alphabet
