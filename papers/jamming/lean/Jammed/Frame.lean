import Jammed.Sockets

/-! # The frame with all shared points identified -/

namespace Jammed.Plane
open Finset

def rect (a b : ℕ) : Finset Node := range a ×ˢ range b
def core : Finset ℕ := {1,2,4,6,7,9,11,12,14,16,17,19}
def west : Finset ℕ := {0,18}
def south : Finset ℕ := {3,5}

def frame (m : ℕ) : Finset Key :=
  (rect m m ×ˢ core) ∪ ((rect (m+1) m ×ˢ west) ∪ (rect m (m+1) ×ˢ south))

theorem mem_frame {m : ℕ} {k : Key} :
    k ∈ frame m ↔
      ((k.1.1 < m ∧ k.1.2 < m) ∧ k.2 ∈ core) ∨
      ((k.1.1 ≤ m ∧ k.1.2 < m) ∧ k.2 ∈ west) ∨
      ((k.1.1 < m ∧ k.1.2 ≤ m) ∧ k.2 ∈ south) := by
  simp only [frame,rect,mem_union,mem_product,mem_range,Nat.lt_succ_iff]

theorem frame_card (m : ℕ) : (frame m).card = 16*m^2 + 4*m := by
  have hw : Disjoint core west := by decide +kernel
  have hs : Disjoint core south := by decide +kernel
  have he : Disjoint west south := by decide +kernel
  have pd {a b : Finset Node} {S T : Finset ℕ} (h : Disjoint S T) :
      Disjoint (a ×ˢ S) (b ×ˢ T) := by
    exact disjoint_left.mpr fun _ hk hl =>
      disjoint_left.mp h (mem_product.mp hk).2 (mem_product.mp hl).2
  unfold frame
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨pd hw,pd hs⟩),
    card_union_of_disjoint (pd he)]
  simp only [rect,card_product,card_range,show core.card = 12 by decide +kernel,
    show west.card = 2 by decide, show south.card = 2 by decide]
  ring

theorem frame_spec {m : ℕ} {k : Key} (h : k ∈ frame m) :
    k.2 ∈ anchors ∧ slot k.2 = none ∧ k.2 < 20 := by
  have ht : ∀ i ∈ core ∪ (west ∪ south), i ∈ anchors ∧ slot i = none ∧ i < 20 := by
    decide +kernel
  apply ht
  simp only [mem_union]
  rcases mem_frame.mp h with h | h | h
  · exact Or.inl h.2
  · exact Or.inr (Or.inl h.2)
  · exact Or.inr (Or.inr h.2)

theorem pairX (i j : ℕ) : atTile i j 8 = atTile (i+1) j 0 ∧
    atTile i j 10 = atTile (i+1) j 18 := by
  have h1 : xy 8 = add east (xy 0) := by decide +kernel
  have h2 : xy 10 = add east (xy 18) := by decide +kernel
  simp only [atTile,shift_e,P,h1,h2,point_add,add_assoc,and_self]

theorem pairY (i j : ℕ) : atTile i j 15 = atTile i (j+1) 3 ∧
    atTile i j 13 = atTile i (j+1) 5 := by
  have h1 : xy 15 = add north (xy 3) := by decide +kernel
  have h2 : xy 13 = add north (xy 5) := by decide +kernel
  simp only [atTile,shift_n,P,h1,h2,point_add,add_assoc,and_self]

theorem is_frame_point {m i j k : ℕ} (hi : i < m) (hj : j < m) (hk : k < 20) :
    ∃ q ∈ frame m, loc q = atTile i j k := by
  have hc : (List.range 20).all (fun t => decide
      (t ∈ core ∨ t ∈ west ∨ t ∈ south ∨ t = 8 ∨ t = 10 ∨ t = 15 ∨ t = 13)) = true := by
    decide +kernel
  rcases of_decide_eq_true (List.all_eq_true.mp hc k (List.mem_range.mpr hk)) with
    e | e | e | rfl | rfl | rfl | rfl
  · exact ⟨((i,j),k), mem_frame.mpr (.inl ⟨⟨hi,hj⟩,e⟩),rfl⟩
  · exact ⟨((i,j),k), mem_frame.mpr (.inr (.inl ⟨⟨hi.le,hj⟩,e⟩)),rfl⟩
  · exact ⟨((i,j),k), mem_frame.mpr (.inr (.inr ⟨⟨hi,hj.le⟩,e⟩)),rfl⟩
  · exact ⟨((i+1,j),0),mem_frame.mpr (.inr (.inl ⟨⟨hi,hj⟩,by simp [west]⟩)),(pairX i j).1.symm⟩
  · exact ⟨((i+1,j),18),mem_frame.mpr (.inr (.inl ⟨⟨hi,hj⟩,by simp [west]⟩)),(pairX i j).2.symm⟩
  · exact ⟨((i,j+1),3),mem_frame.mpr (.inr (.inr ⟨⟨hi,hj⟩,by simp [south]⟩)),(pairY i j).1.symm⟩
  · exact ⟨((i,j+1),5),mem_frame.mpr (.inr (.inr ⟨⟨hi,hj⟩,by simp [south]⟩)),(pairY i j).2.symm⟩

theorem frame_to_tile {m : ℕ} {q : Key} (h : q ∈ frame m) :
    ∃ i < m, ∃ j < m, ∃ k < 20, loc q = atTile i j k := by
  rcases q with ⟨⟨i,j⟩,k⟩
  have hk : k < 20 := (frame_spec h).2.2
  rw [mem_frame] at h
  dsimp only at h
  rcases h with ⟨⟨hi,hj⟩,_⟩ | ⟨⟨hi,hj⟩,hw⟩ | ⟨⟨hi,hj⟩,hs⟩
  · exact ⟨i,hi,j,hj,k,hk,rfl⟩
  · rcases hi.eq_or_lt with rfl | hi
    · obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      simp [west] at hw
      rcases hw with rfl | rfl
      · exact ⟨u,by omega,j,hj,8,by decide,(pairX u j).1.symm⟩
      · exact ⟨u,by omega,j,hj,10,by decide,(pairX u j).2.symm⟩
    · exact ⟨i,hi,j,hj,k,hk,rfl⟩
  · rcases hj.eq_or_lt with rfl | hj
    · obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      simp [south] at hs
      rcases hs with rfl | rfl
      · exact ⟨i,hi,u,by omega,15,by decide,(pairY i u).1.symm⟩
      · exact ⟨i,hi,u,by omega,13,by decide,(pairY i u).2.symm⟩
    · exact ⟨i,hi,j,hj,k,hk,rfl⟩

end Jammed.Plane
