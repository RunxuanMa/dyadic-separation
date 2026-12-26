import Jammed.ExpandedInfinite
import Jammed.ExpandedCut
import Jammed.ExpandedLine
import Jammed.Reflect
import Jammed.ExpandedGraft

/-! # A realizable extended array for every admissible pair of integers

Reflection handles the finite boundary, and the angular argument eliminates
all periodic motions. We index the compulsory and optional sites only after
proving the geometric assertions, keeping their coordinates intrinsic.
-/

noncomputable section
namespace Jammed.Plane.Expanded
open Finset Jammed.Population Refinement

namespace Sheet
variable {d : Sheet} {m p : ℕ} {K : Finset Pt}

theorem Window.soundUV (h : d.Window m p K) (w : Socket → Bool) :
    SoundUV (d.c m) (d.pack m K w) := by
  refine ⟨fun _ hx => box_iff.mp (h.pack_box hx), fun _ hx _ hy => h.pack_sep hx hy,?_⟩
  intro V hv
  obtain ⟨W,he⟩ := Reflect.lift h.tpos (h.symmetric w) (h.cut w) (h.boundary w) hv
  exact h.periodic_zero he

private theorem Window.indexed (h : d.Window m p K) :
    ∃ G : (Fin (forced m).card → Bool) → Finset Pt, ∃ c : Fin (vacant m).card → Pt,
      Function.Injective G ∧ ∀ t, (G t).card = Board.base m + E m p ∧
        SoundUV (d.c m) (G t) ∧ SitesUV (G t) c := by
  let w (q : Fin (forced m).card → Bool) (s : Socket) :=
    if hs : s ∈ forced m then q ((forced m).equivFin ⟨s,hs⟩) else false
  let v (i : Fin (vacant m).card) := (vacant m).equivFin.symm i
  refine ⟨fun q => d.pack m K (w q),fun i => d.hub (v i).val,?_,?_⟩
  · intro q r he
    funext i
    obtain ⟨s,hs⟩ := (forced m).equivFin.surjective i
    have e := h.recover he s.property
    simpa [w,s.property,hs] using e
  · intro t
    refine ⟨h.pack_card (w t),h.soundUV (w t),?_,?_,?_⟩
    · intro i k hk
      exact mem_pack.mpr (.inl ((h.mem _).mpr ⟨h.rim_frame _ _ hk,
        h.rim_box (vacant_cell (v i).property) hk⟩))
    · intro i x hx
      exact h.pack_clear (v i).property hx
    · intro i j hij
      have hne : (v i).val ≠ (v j).val := fun he =>
        hij ((vacant m).equivFin.symm.injective (Subtype.ext he))
      exact h.hub_gap (distinct hne)

theorem Window.required (h : d.Window m p K) : Required m p := by
  have hi := h.indexed
  rw [forced_count,vacant_count,h.top] at hi
  exact hi

end Sheet

theorem realized (m p : ℕ) (hm : 3 ≤ m) (hp : p ≤ m) : Required m p := by
  obtain ⟨d,h⟩ := Sheet.exists_sheet m p hm hp
  obtain ⟨K,hk,hn⟩ := h.window
  exact Sheet.Window.required (show d.Window m p K from ⟨h,hk,hn⟩)

theorem realized_geometry : Geometry := geometry realized

end Jammed.Plane.Expanded
