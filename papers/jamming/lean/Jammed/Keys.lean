import Jammed.Frame
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Label-free counting of fillings -/

namespace Jammed.Plane
open Finset

abbrev Policy := Socket → Fill

def keys (m : ℕ) (T : Finset Socket) (f : Policy) :=
  frame m ∪ T.biUnion (fun s => block s (f s))

noncomputable def packing (m : ℕ) (T : Finset Socket) (f : Policy) : Finset Pt :=
  (keys m T f).image loc

variable {m : ℕ} {T : Finset Socket} {f g : Policy} {k l : Key} {s : Socket}

theorem mem_keys : k ∈ keys m T f ↔ k ∈ frame m ∨ ∃ a ∈ T, k ∈ block a (f a) := by
  simp only [keys,mem_union,mem_biUnion]

theorem valid_tag (h : k ∈ keys m T f) : k.2 ∈ anchors := by
  rcases mem_keys.mp h with h | ⟨s,_,hs⟩
  · exact (frame_spec h).1
  · exact (letter_spec (mem_block.mp hs).2).1

theorem frame_excludes (h : k ∈ frame m) {w : Fill} (hs : k ∈ block s w) : False := by
  have he := (frame_spec h).2.1
  rw [(letter_spec (mem_block.mp hs).2).2.1] at he
  contradiction

theorem choice_at (hs : s ∈ T) {a : ℕ} (h : a ∈ letters s.1 (f s)) :
    (s.2,a) ∈ keys m T f := mem_keys.mpr (.inr ⟨s,hs,mem_block.mpr ⟨rfl,h⟩⟩)

theorem tagged (h : k ∈ keys m T f) {w : Bool} (e : slot k.2 = some w) :
    k.2 ∈ letters w (f (w,k.1)) := by
  rcases mem_keys.mp h with h | ⟨⟨u,p⟩,_,hb⟩
  · rw [(frame_spec h).2.1] at e
    contradiction
  · obtain ⟨he,hs⟩ := mem_block.mp hb
    have hu : u = w := Option.some.inj ((letter_spec hs).2.1.symm.trans e)
    change k.1 = p at he
    subst p w
    exact hs

theorem keys_safe (hk : k ∈ keys m T f) (hl : l ∈ keys m T f)
    (e : k.1 = l.1) : compatible k.2 l.2 := by
  intro w a b h₁ h₂
  have hu := tagged hk (ring_slot h₁)
  rw [e] at hu
  exact letter_compatible hu (tagged hl (ring_slot h₂)) w a b h₁ h₂

theorem at_key (h : k ∈ keys m T f) : loc k ∈ packing m T f :=
  mem_image_of_mem _ h

theorem from_frame (T : Finset Socket) (f : Policy) (h : k ∈ frame m) :
    loc k ∈ packing m T f := at_key (mem_keys.mpr (.inl h))

theorem from_block (m : ℕ) (f : Policy) (hs : s ∈ T) (h : k ∈ block s (f s)) :
    loc k ∈ packing m T f := at_key (mem_keys.mpr (.inr ⟨s,hs,h⟩))

theorem packing_sep {p q : Pt} (hp : p ∈ packing m T f) (hq : q ∈ packing m T f)
    (hne : p ≠ q) : 8 ≤ dist2 p q := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hq
  exact loc_min (valid_tag ha) (valid_tag hb) (fun e => hne (congrArg loc e)) (keys_safe ha hb)

theorem packing_card (m : ℕ) (T : Finset Socket) (f : Policy) :
    (packing m T f).card = 16*m^2 + 4*m + ∑ s ∈ T, if f s = none then 4 else 7 := by
  have hd : Disjoint (frame m) (T.biUnion (fun s => block s (f s))) := by
    apply disjoint_left.mpr
    intro k hk he
    obtain ⟨s,_,hb⟩ := mem_biUnion.mp he
    exact frame_excludes hk hb
  have he : (T : Set Socket).PairwiseDisjoint (fun s => block s (f s)) :=
    fun _ _ _ _ h => disjoint_left.mpr (fun _ a b => h (block_unique a b))
  unfold packing
  rw [card_image_of_injOn (fun _ hu _ hv e => loc_inj (valid_tag hu) (valid_tag hv) e)]
  rw [keys,card_union_of_disjoint hd,frame_card,card_biUnion he]
  simp only [block_card]

theorem recover_letters (he : packing m T f = packing m T g) (hs : s ∈ T) :
    letters s.1 (f s) ⊆ letters s.1 (g s) := by
  intro a ha
  have hk := choice_at (m := m) (f := f) hs ha
  have h := at_key hk
  rw [he] at h
  obtain ⟨l,hl,e⟩ := mem_image.mp h
  have heq := loc_inj (valid_tag hl) (valid_tag hk) e
  subst l
  exact tagged hl (letter_spec ha).2.1

/-- Point sets determine the choices, without using any disk labels. -/
theorem recover (he : packing m T f = packing m T g) (hs : s ∈ T) : f s = g s :=
  letter_inj s.1 (Subset.antisymm (recover_letters he hs) (recover_letters he.symm hs))

end Jammed.Plane
