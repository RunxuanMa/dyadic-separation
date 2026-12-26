import Jammed.ExpandedSymmetry
import Jammed.AngularStress

/-! # From the periodic extension to zero velocity everywhere -/

noncomputable section
namespace Jammed.Plane.Expanded.Sheet
open Angular

def infiniteNet (d : Sheet) (m : ℕ) (w : Socket → Bool) : Net :=
  d.net (fun i j => stamp m w i j ≠ none) (fun i j => ((stamp m w i j).getD false).toNat)

variable {d : Sheet} {m p : ℕ} {w : Socket → Bool} {x : Pt}

private theorem phase_bound (d : Sheet) (m : ℕ) (w : Socket → Bool) :
    (d.infiniteNet m w).Phases := by
  intro i j _
  change ((stamp m w i j).getD false).toNat < 2
  cases (stamp m w i j).getD false <;> decide

theorem Valid.field_net (h : d.Valid m p) :
    d.Field m w x ↔ (d.infiniteNet m w).Site x := by
  constructor
  · rintro (hf|⟨i,j,b,hb,k,hk,rfl⟩)
    · exact frame_site _ _ hf
    have hi : (d.infiniteNet m w).full i j :=
      (show stamp m w i j ≠ none by rw [hb]; simp)
    rcases mem_tags.mp hk with rfl | ⟨hl,he⟩
    · change (d.infiniteNet m w).Site (d.C i j + 0)
      rw [add_zero]
      exact .centre i j hi
    · refine .tip i j hi hl ?_
      change k%2 = ((stamp m w i j).getD false).toNat
      rw [hb]
      exact he
  · intro g
    cases g with
    | rim i j hk => exact .inl (h.rim_frame i j hk)
    | patch i j a b =>
      exact .inl (.inr (.inr ⟨⟨i,_,a,rfl⟩,⟨j,_,b,rfl⟩⟩))
    | bandX i j a b => exact .inl (.inl ⟨⟨i,_,a,rfl⟩,⟨j,_,b,rfl⟩⟩)
    | bandY i j a b => exact .inl (.inr (.inl ⟨⟨i,_,a,rfl⟩,⟨j,_,b,rfl⟩⟩))
    | centre i j g =>
      change stamp m w i j ≠ none at g
      obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp g
      exact .inr ⟨i,j,b,hb,12,mem_tags.mpr (.inl rfl),by
        change d.C i j = d.C i j + 0
        rw [add_zero]⟩
    | @tip i j k g hk he =>
      change stamp m w i j ≠ none at g
      obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp g
      change k%2 = ((stamp m w i j).getD false).toNat at he
      rw [hb] at he
      exact .inr ⟨i,j,b,hb,k,mem_tags.mpr (.inr ⟨hk,he⟩),rfl⟩

theorem Valid.four (h : d.Valid m p) (i : ℤ) :
    d.c (i+↑(4*m)) = d.c i + 4*d.c m := by
  rw [show i+↑(4*m) = (i+2*m)+2*m by omega, h.shift,h.shift]
  ring

theorem Valid.recur (h : d.Valid m p) (i : ℤ) :
    d.s (i+↑(4*m)) = d.s i := by
  have e := h.edge (i+↑(4*m))
  rw [show i+↑(4*m)+1 = i+1+↑(4*m) by omega,h.four,h.four,h.edge] at e
  exact_mod_cast show (d.s (i+↑(4*m)):ℝ) = d.s i by linarith only [e]

theorem Valid.periodic_zero (h : d.Valid m p) {K : Finset Pt} {V W : Pt → Pt}
    (he : Reflect.Extension (d.c m) (d.Field m w) K V W) : ∀ x ∈ K, V x = 0 := by
  let a := d.infiniteNet m w
  have hs : a.UnitStruts W := by
    intro x y hx hy hg
    exact he.strut (h.field_net.mpr hx) (h.field_net.mpr hy) hg
  have hn : a.Normals W := by
    constructor
    · apply he.positive
      rfl
    · apply he.negative
      change d.c 0 + corner = -(d.c 0 + -corner)
      rw [h.orig]
      ring
  have ht : a.Periodic (4*m) W :=
    ⟨h.recur,4*d.c m,h.four,he.periodX,he.periodY⟩
  have hz := hs.zero (show a.Pitch from h.edge) (phase_bound d m w)
    (stamp_cover h.size w) (show 0 < 4*m by have := h.size; omega) ht hn
  exact he.fixed (fun _ hx => hz (h.field_net.mp hx))

end Jammed.Plane.Expanded.Sheet
