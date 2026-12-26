import Jammed.ExpandedClear
import Jammed.ExpandedMask

/-! # Prescribed and optional sites in a stretched diamond

Address a site by its old square label. This is a parametrization by
integer indices and imposes no condition on distances in the new square.
-/

noncomputable section
namespace Jammed.Plane.Expanded
open Angular Finset Jammed.Population

def forced (m : ℕ) := required m (opened m)
def vacant (m : ℕ) := free m (opened m)

def ix (s : Socket) : ℤ := (s.2.1:ℤ)+s.2.2+(if s.1 then 0 else 1)
def iy (s : Socket) : ℤ := (s.2.1:ℤ)-s.2.2

variable {m p : ℕ} {s t : Socket}

theorem forced_count (m : ℕ) : (forced m).card = Board.F m := by
  have h : opened m ⊆ rect m m := filter_subset _ _
  unfold forced
  rw [required_card h, (show (opened m).card = Board.Q m from Board.card_open_range m)]
  rfl

theorem vacant_count (m : ℕ) : (vacant m).card = Board.H m := by
  unfold vacant
  rw [free_card,(show (opened m).card = Board.Q m from Board.card_open_range m)]
  rfl

theorem disjoint_sites (hs : s ∈ forced m) (ht : t ∈ vacant m) : s ≠ t := by
  rintro rfl
  exact disjoint_left.mp (no_overlap _ _) hs ht

theorem distinct {s t : Socket} (hn : s ≠ t) : ix s ≠ ix t ∨ iy s ≠ iy t := by
  obtain ⟨s,a,b⟩ := s
  obtain ⟨t,c,e⟩ := t
  cases s <;> cases t <;> simp [ix,iy] at hn ⊢ <;> omega

theorem cell_valid (hs : s ∈ forced m ∪ vacant m) : Cell m (ix s) (iy s) := by
  have ho : opened m ⊆ rect m m := filter_subset _ _
  have h := all_legal ho s hs
  obtain ⟨v,a,b⟩ := s
  cases v <;> simp [Cell,ix,iy,Legal] at h ⊢ <;> omega

theorem forced_cell (hs : s ∈ forced m) : Cell m (ix s) (iy s) :=
  cell_valid (mem_union_left _ hs)

theorem vacant_cell (hs : s ∈ vacant m) : Cell m (ix s) (iy s) :=
  cell_valid (mem_union_right _ hs)

theorem stamp_cell (hm : 3 ≤ m) (w : Socket → Bool) {i j : ℤ} (hc : Cell m i j)
    (b : Bool) : stamp m w i j = some b ↔ ∃ s ∈ forced m, i = ix s ∧ j = iy s ∧ b = w s := by
  rw [stamp_inside hm w i j b hc.1 hc.2.1 hc.2.2.1 hc.2.2.2]
  apply exists_congr
  intro s
  apply and_congr_right
  intro hs
  have g := (mem_required.mp hs).1
  simp [ix,iy,g]

namespace Sheet
variable {d : Sheet}

def hub (d : Sheet) (s : Socket) := d.C (ix s) (iy s)

def place (d : Sheet) (s : Socket) (k : ℕ) := d.hub s + tipPoint k

theorem Valid.frame_excludes (h : d.Valid m p) (s : Socket) {k : ℕ} (hk : k ≤ 12) :
    ¬d.Frame (d.place s k) := by
  intro hf
  have e : 1 ≤ dist2 (d.place s k) (d.place s k) :=
    h.tip_frame hf (ix s) (iy s) hk
  norm_num [dist2] at e

theorem Valid.place_inj (h : d.Valid m p) {k l : ℕ} (hk : k ≤ 12) (hl : l ≤ 12)
    (he : d.place s k = d.place t l) : s = t ∧ k = l := by
  have hs : s = t := by
    by_contra hn
    have e : 1 ≤ dist2 (d.place s k) (d.place t l) :=
      h.tip_other (distinct hn) hk hl
    rw [he] at e
    norm_num [dist2] at e
  subst t
  exact ⟨rfl,tip_inj hk hl (add_left_cancel he)⟩

theorem Valid.place_inner (h : d.Valid m p) (hs : s ∈ forced m) {k : ℕ} (hk : k ≤ 12) :
    Inner (d.c m) (d.place s k) :=
  h.near_inner (forced_cell hs) (offsets hk).1 (offsets hk).2.1

theorem Valid.hub_blank (h : d.Valid m p) (hs : s ∈ forced m) (ht : t ∈ vacant m)
    {k : ℕ} (hk : k ≤ 12) : H ≤ dist2 (d.hub t) (d.place s k) :=
  h.tip_far (distinct (disjoint_sites hs ht).symm) hk

end Sheet
end Jammed.Plane.Expanded
