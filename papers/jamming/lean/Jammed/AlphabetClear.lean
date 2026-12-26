import Jammed.AlphabetProduct
import Jammed.Construction

/-! # Clearance around unused sites of the square array

A separated point outside the ring of twelve fixed disks lies beyond
squared radius 2T unless it can lie inside the cavity. At an unused site
the scaffold excludes both the hub and all tips, and insertion of a hub
is legal. These facts already rule out every point inside the cavity.
-/

noncomputable section
namespace Jammed.Plane.Alphabet
open Finset

variable {m : ℕ} {U : Finset Socket} {f : Policy} {s : Socket} {k : Key} {p : Pt}

/-- A key belonging to an unfilled block cannot already be occupied. -/
theorem vacant_key (hs : s ∉ U) (hk : k ∈ keys m U f) {g : Fill} {l : Key}
    (hl : l ∈ block s g) : l ≠ k := by
  rintro rfl
  rcases mem_keys.mp hk with h | ⟨t,ht,he⟩
  · exact frame_excludes h hl
  · exact hs (block_unique hl he ▸ ht)

theorem avoids_center (hs : s ∉ U) (hp : p ∈ packing m U f) :
    8 ≤ dist2 (origin s) p := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hp
  have hs' : (s.2,hub s.1) ∈ block s none := mem_block.mpr ⟨rfl,hub_mem _ _⟩
  refine loc_min (letter_spec (hub_mem _ none)).1 (valid_tag hk) (vacant_key hs hk hs') ?_
  intro _ w a b he
  have h : ringType (hub s.1) = none := by cases s.1 <;> decide
  change ringType (hub s.1) = some (w,a) at he
  rw [h] at he
  contradiction

theorem avoids_tips (hs : s ∉ U) (hp : p ∈ packing m U f) (i : Index) :
    origin s + tipAt i ≠ p := by
  have hex : ∀ j : Index, ∃ b : Bool, j.val ∈ tips (some b) := by decide +kernel
  obtain ⟨b,hb⟩ := hex i
  obtain ⟨l,hl,he⟩ := letter_tip (w := s.1) hb
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hp
  have hv : (s.2,l) ∈ block s (some b) := mem_block.mpr ⟨rfl,hl⟩
  rw [tipAt,← centre_shift s.2 he]
  exact fun h => vacant_key hs hk hv (loc_inj (letter_spec hl).1 (valid_tag hk) h)

theorem outer_gap (hp : 8 ≤ dot p p) (ht : ∀ i, tipAt i ≠ p)
    (hr : ∀ i, 8 ≤ dist2 p (rimAt i)) : 2*T ≤ dot p p := by
  have hlt : 8 < dot p p := by
    apply lt_of_le_of_ne hp
    intro he
    obtain ⟨i,h⟩ := (free_disk (p := p)
      (by rw [← he]; unfold T; linarith only [r_pos]) hr).2 he.symm
    exact ht i h
  obtain ⟨i,hd,hs⟩ := support p
  have h := hr i
  rw [dist_comm,dist_expand,rim_norm] at h
  have ha : 2*dot (rimAt i) p ≤ dot p p + T-8 := by linarith only [h]
  have hsq := pow_le_pow_left₀ (show 0 ≤ 2*dot (rimAt i) p by positivity) ha 2
  have hh : (dot p p-8)*(2*T-dot p p) ≤ 0 := by
    linear_combination 4*hs + hsq + T_sq
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hh (sub_pos.mpr hlt))

theorem rim_in_packing (hs : Legal m s) (U : Finset Socket) (f : Policy) (j : Index) :
    origin s + rimAt j ∈ packing m U f := by
  obtain ⟨a,ha,b,hb,k,hk,he⟩ := rim_hit hs j.isLt
  rw [rimAt,← he]
  exact frame_member U f ha hb hk

theorem vacant_clear (hs : s ∉ U) (hl : Legal m s) (hp : p ∈ packing m U f) :
    (∃ j, origin s + rimAt j = p) ∨ 32 < dist2 (origin s) p := by
  by_cases h : ∃ j, origin s + rimAt j = p
  · exact .inl h
  right
  let x := p - origin s
  have he : origin s + x = p := add_sub_cancel _ _
  have hd : dist2 (origin s) p = dot x x := by
    conv => lhs; rhs; rw [← he]
    rw [dist_comm,← dist_zero]
    simpa only [add_zero] using dist_translate (origin s) x 0
  have hgap : 2*T ≤ dot x x := by
    apply outer_gap (by rw [← hd]; exact avoids_center hs hp)
    · exact fun i hi => avoids_tips hs hp i ((congrArg (origin s + ·) hi).trans he)
    · intro i
      rw [← dist_translate (origin s),he]
      exact packing_sep hp (rim_in_packing hl U f i) (fun e => h ⟨i,e.symm⟩)
  rw [hd]
  unfold T at hgap
  linarith only [hgap,r_pos]

end Jammed.Plane.Alphabet
