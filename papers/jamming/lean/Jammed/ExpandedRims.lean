import Jammed.ExpandedIndex

/-! # The twelve attachments of each internal cavity to the frame -/

noncomputable section
namespace Jammed.Plane.Expanded.Sheet
open Angular

variable {d : Sheet} {m p : ℕ} {i j : ℤ}

theorem Valid.rim_frame (h : d.Valid m p) (i j : ℤ) {k : ℕ} (hk : k < 12) :
    d.Frame (d.C i j + rimPoint k) := by
  have bp (l : ℤ) : d.B (d.c l + halfSide) :=
    ⟨l,0,Nat.zero_le _,by simp⟩
  have bn (l : ℤ) : d.B (d.c l + -halfSide) := by
    refine ⟨l-1,d.s (l-1),le_rfl,?_⟩
    have he := h.edge (l-1)
    rw [sub_add_cancel] at he
    unfold halfSide
    linarith only [he]
  have dp (l : ℤ) : d.D (d.c l + 1/2) :=
    ⟨l,1,le_rfl,by push_cast; ring⟩
  have dn (l : ℤ) : d.D (d.c l + -(1/2)) :=
    ⟨l,0,by decide,by push_cast; ring⟩
  have pp (l : ℤ) : d.P (d.c l + corner) :=
    ⟨l,0,Nat.zero_le _,by simp⟩
  have pn (l : ℤ) : d.P (d.c l + -corner) := by
    refine ⟨l-1,d.s (l-1)+1,le_rfl,?_⟩
    have he := h.edge (l-1)
    rw [sub_add_cancel] at he
    push_cast
    unfold corner
    unfold H at he
    linarith only [he]
  interval_cases k <;>
    simp only [Frame,C,rimPoint,Prod.fst_add,Prod.snd_add,neg_div, bp,bn,dp,dn,pp,pn] <;>
    tauto

private theorem rim_offset {k : ℕ} (hk : k < 12) :
    |(rimPoint k).1| ≤ halfSide ∧ |(rimPoint k).2| ≤ halfSide := by
  interval_cases k <;> norm_num [rimPoint,halfSide,corner,H,abs_le] <;>
    constructor <;> linarith only [r_pos]

theorem Valid.rim_box (h : d.Valid m p) (hi : Cell m i j) {k : ℕ} (hk : k < 12) :
    Box (d.c m) (d.C i j + rimPoint k) := by
  obtain ⟨a,b,c,e⟩ := h.margin hi
  obtain ⟨f,g⟩ := rim_offset hk
  simp only [abs_le,halfSide] at f g
  simp only [Box,C,Prod.fst_add,Prod.snd_add]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [a,b,c,e,f,g]

theorem frame_site (f : Mask) (b : ℤ → ℤ → ℕ) {x : Pt} (hx : d.Frame x) :
    (d.net f b).Site x := by
  obtain ⟨u,v⟩ := x
  rcases hx with ⟨⟨i,a,ha,rfl⟩,⟨j,l,hl,rfl⟩⟩ | ⟨⟨i,a,ha,rfl⟩,⟨j,l,hl,rfl⟩⟩ |
    ⟨⟨i,a,ha,rfl⟩,⟨j,l,hl,rfl⟩⟩
  · exact .bandX i j ha hl
  · exact .bandY i j ha hl
  · exact .patch i j ha hl

end Jammed.Plane.Expanded.Sheet
