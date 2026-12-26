import Jammed.ExpandedSockets

/-! # The finite frame with all its prescribed wheels

Every point is represented by its actual real coordinates. The separate
input word for the compulsory wheels is recoverable from the point set.
-/

noncomputable section
namespace Jammed.Plane.Expanded.Sheet
open Angular Finset Jammed.Population Refinement

structure Window (d : Sheet) (m p : ℕ) (K : Finset Pt) : Prop extends d.Valid m p where
  mem : ∀ x, x ∈ K ↔ d.Frame x ∧ Box (d.c m) x
  card : K.card = 16*m^2 + 16*m*p + 2*p^2 + 4*m + 2*p

def wheel (d : Sheet) (w : Socket → Bool) (s : Socket) : Finset Pt :=
  (tags (w s)).image (d.place s)

def pack (d : Sheet) (m : ℕ) (K : Finset Pt) (w : Socket → Bool) : Finset Pt :=
  K ∪ (forced m).biUnion (d.wheel w)

variable {d : Sheet} {m p : ℕ} {K : Finset Pt} {s t : Socket} {w z : Socket → Bool}
  {x y : Pt}

theorem mem_pack : x ∈ d.pack m K w ↔ x ∈ K ∨
    ∃ s ∈ forced m, ∃ k ∈ tags (w s), d.place s k = x := by
  simp only [pack,wheel,mem_union,mem_biUnion,mem_image]

theorem Window.pack_card (h : d.Window m p K) (w : Socket → Bool) :
    (d.pack m K w).card = Board.base m + E m p := by
  have hd : Disjoint K ((forced m).biUnion (d.wheel w)) := by
    refine disjoint_left.mpr ?_
    intro x hx hg
    obtain ⟨s,_,hslot⟩ := mem_biUnion.mp hg
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hslot
    exact h.frame_excludes _ (tag_bound hk) ((h.mem _).mp hx).1
  have hp : (forced m : Set Socket).PairwiseDisjoint (d.wheel w) := by
    intro s _ t _ hn
    exact disjoint_left.mpr (fun _ a b => by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp a
      obtain ⟨j,hj,he⟩ := mem_image.mp b
      exact hn (h.place_inj (tag_bound hi) (tag_bound hj) he.symm).1)
  have hs (s : Socket) : (d.wheel w s).card = 7 := by
    rw [wheel,card_image_of_injOn (fun _ hi _ hj he =>
      (h.place_inj (tag_bound hi) (tag_bound hj) he).2),tag_size]
  rw [pack,card_union_of_disjoint hd,card_biUnion hp,h.card]
  simp only [hs,sum_const,smul_eq_mul,forced_count]
  unfold Board.base E
  ring

theorem Window.recover (h : d.Window m p K) (he : d.pack m K w = d.pack m K z)
    (hs : s ∈ forced m) : w s = z s := by
  have ht : (w s).toNat ∈ tags (w s) := by cases w s <;> decide
  have hx : d.place s (w s).toNat ∈ d.pack m K w :=
    mem_pack.mpr (.inr ⟨s,hs,_,ht,rfl⟩)
  rw [he] at hx
  rcases mem_pack.mp hx with ht'|⟨t,_,i,hi,hx⟩
  · exact False.elim (h.frame_excludes _ (tag_bound ht) ((h.mem _).mp ht').1)
  obtain ⟨rfl,rfl⟩ := h.place_inj (tag_bound hi) (tag_bound ht) hx
  have aux : ∀ a b : Bool, a.toNat ∈ tags b → a = b := by decide
  exact aux _ _ hi

theorem Window.pack_box (h : d.Window m p K) (hx : x ∈ d.pack m K w) :
    Box (d.c m) x := by
  rcases mem_pack.mp hx with hx|⟨s,hs,k,hk,rfl⟩
  · exact ((h.mem _).mp hx).2
  · exact inner_box (h.place_inner hs (tag_bound hk))

theorem Window.pack_sep (h : d.Window m p K) (hx : x ∈ d.pack m K w)
    (hy : y ∈ d.pack m K w) (hne : x ≠ y) : 1 ≤ dist2 x y := by
  rcases mem_pack.mp hx with hx|⟨s,_,k,hk,rfl⟩ <;>
    rcases mem_pack.mp hy with hy|⟨t,_,l,hl,rfl⟩
  · exact h.separated ((h.mem _).mp hx).1 ((h.mem _).mp hy).1 hne
  · exact h.tip_frame ((h.mem _).mp hx).1 _ _ (tag_bound hl)
  · rw [dist_comm]
    exact h.tip_frame ((h.mem _).mp hy).1 _ _ (tag_bound hk)
  · by_cases hs : s = t
    · subst t
      rw [place,place,dist_translate]
      exact tip_sep hk hl (fun he => hne (by rw [he]))
    · exact h.tip_other (distinct hs) (tag_bound hk) (tag_bound hl)

theorem Window.pack_clear (h : d.Window m p K) (ht : t ∈ vacant m) (hx : x ∈ d.pack m K w) :
    Jammed.Plane.H ≤ dist2 (d.hub t) x := by
  rcases mem_pack.mp hx with hx|⟨s,hs,k,hk,rfl⟩
  · rw [dist_comm]
    exact h.far ((h.mem _).mp hx).1 _ _
  · exact h.hub_blank hs ht (tag_bound hk)

end Jammed.Plane.Expanded.Sheet
