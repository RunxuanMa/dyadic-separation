import Jammed.TileBox

/-! # A finite point set with trivial velocity cone -/

namespace Jammed.Plane

def Sound (m : ℕ) (S : Finset Pt) : Prop :=
  (∀ p ∈ S, InBox m p) ∧
  (∀ p ∈ S, ∀ q ∈ S, p ≠ q → 8 ≤ dist2 p q) ∧
  (∀ v, Play m S v → ∀ p ∈ S, v p = 0)

def Equipped (m : ℕ) (cut : ℕ → ℕ → Prop) (T : Finset Socket) (f : Policy) : Prop :=
  ∀ i < m, ∀ j < m, ¬cut i j →
    (false,i,j) ∈ T ∧ ∃ b, f (false,i,j) = some b

variable {S : Finset Pt} {v : Velocity} {m i j : ℕ} {T : Finset Socket}
  {f : Policy} {cut : ℕ → ℕ → Prop}

theorem Contact.cell (h : Contact S v) {k l : ℕ} (hk : atTile i j k ∈ S)
    (hl : atTile i j l ∈ S) (hd : dist2 (P k) (P l) = 8) :
    0 ≤ rate (readField v i j) k l := by
  have ht := h _ hk _ hl ((dist_translate _ _ _).trans hd)
  unfold atTile at ht
  rw [add_sub_add_left_eq_sub] at ht
  exact ht

theorem frame_member (T : Finset Socket) (f : Policy)
    (hi : i < m) (hj : j < m) {k : ℕ} (hk : k < 20) : atTile i j k ∈ packing m T f := by
  obtain ⟨q,hq,he⟩ := is_frame_point hi hj hk
  exact he ▸ from_frame T f hq

theorem frame_strut (h : Contact (packing m T f) v)
    (hi : i < m) (hj : j < m) : Strut 20 (readField v i j) :=
  fun _ hk _ hl => h.cell (frame_member T f hi hj hk) (frame_member T f hi hj hl)

theorem equipped_strut (h : Contact (packing m T f) v) (hf : Equipped m cut T f)
    (hi : i < m) (hj : j < m) (hn : ¬cut i j) :
    ∃ b, Strut 27 (orient b (readField v i j)) := by
  obtain ⟨hs,b,e⟩ := hf i hi j hj hn
  have hm (k : ℕ) (hk : k < 27) : atTile i j (idx b k) ∈ packing m T f := by
    rcases full_letter b hk with ht | ht
    · exact frame_member T f hi hj ht
    · apply from_block m f hs (k := ((i,j),idx b k))
      exact mem_block.mpr ⟨rfl,by rw [e]; exact ht⟩
  refine ⟨b,fun k hk l hl hd => ?_⟩
  cases b
  · exact h.cell (hm _ hk) (hm _ hl) hd
  · rw [mirrored_rate _ hk hl]
    exact h.cell (hm _ hk) (hm _ hl) ((mirrored_dist hk hl).trans hd)

/-- Any independent set of open interior cells, with arbitrary additional
fillings from the three-letter alphabet at any subset of available sites. -/
theorem sound (hm : 0 < m) (hf : Layout m cut) (hT : AllLegal m T)
    (he : Equipped m cut T f) : Sound m (packing m T f) := by
  refine ⟨fun _ h => packing_box hT h,fun _ hp _ hq => packing_sep hp hq,?_⟩
  intro v hv p hp
  have hfz := freeze hm hf (read_seams v) (read_walls hv)
    (fun _ hi _ hj => frame_strut hv.strut hi hj)
    (fun _ hi _ hj => equipped_strut hv.strut he hi hj)
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hp
  rcases mem_keys.mp hk with hk | ⟨s,hs,hk⟩
  · obtain ⟨i,hi,j,hj,l,hl,heq⟩ := frame_to_tile hk
    rw [heq]
    exact hfz i hi j hj _ hl
  · have hc := legal_cage (hT _ hs) (v := v) (fun _ h => from_frame T f h) hfz
    have hi := block_inside (fun _ h => from_block m f hs h)
    exact block_lock hv.strut hc hi hk

end Jammed.Plane
