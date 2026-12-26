import Jammed.ExpandedLineSquare
import Jammed.ExpandedLineMirror

/-! # Counting the triangle with a closed diagonal
-/

noncomputable section
namespace Jammed.Plane.Expanded.Sheet
open Angular

namespace Line

variable {d : Sheet} {m p : ℕ} {x : Pt} {S : Finset Pt} {f : Pt → Pt}

theorem image_iff (hf : Function.Involutive f) :
    x ∈ S.image f ↔ f x ∈ S := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [hf y]
  · exact fun h => ⟨f x,h,hf x⟩

def Triangle (t : ℝ) (x : Pt) : Prop :=
  0 ≤ x.2 ∧ x.2 ≤ x.1 ∧ x.1 ≤ t

/-- Counting both closed halves of the square counts a diagonal site twice. -/
theorem triangle (h : d.Valid m p) :
    ∃ T : Finset Pt,
      (∀ x, x ∈ T ↔ d.Frame x ∧ Triangle (d.c m) x) ∧
      2*T.card = 2*(m+p)*(2*m)+(2*m+p)^2+(2*m+p) := by
  obtain ⟨S,F,ms,mf,cs,cf⟩ := square h
  let T := S.filter fun x => x.2 ≤ x.1
  have mt : ∀ x, x ∈ T ↔ x ∈ S ∧ x.2 ≤ x.1 := fun _ => Finset.mem_filter
  have msw (x : Pt) : x.swap ∈ S ↔ x ∈ S := by
    rw [ms,ms]
    constructor
    · rintro ⟨hx,a,b,c,e⟩
      exact ⟨exchange hx,c,e,a,b⟩
    · rintro ⟨hx,a,b,c,e⟩
      exact ⟨exchange hx,c,e,a,b⟩
  have inv : Function.Involutive (Prod.swap : Pt → Pt) := fun _ => rfl
  have mr (x : Pt) : x ∈ T.image Prod.swap ↔ x ∈ S ∧ x.1 ≤ x.2 := by
    simp only [image_iff inv, mt, msw, Prod.fst_swap, Prod.snd_swap]
  have un : T ∪ T.image Prod.swap = S := by
    apply Finset.ext
    intro x
    rw [Finset.mem_union,mt,mr]
    constructor
    · rintro (hx|hx) <;> exact hx.1
    · intro hx
      rcases le_total x.2 x.1 with hx'|hx'
      · exact .inl ⟨hx,hx'⟩
      · exact .inr ⟨hx,hx'⟩
  let diag : ℝ → Pt := fun u => (u,u)
  have idg : Function.Injective diag := fun _ _ he => congrArg Prod.fst he
  have inter : T ∩ T.image Prod.swap = F.image diag := by
    apply Finset.ext
    rintro ⟨u,v⟩
    rw [Finset.mem_inter, mt, mr, Finset.mem_image]
    constructor
    · rintro ⟨⟨hx,hv⟩,_,hu⟩
      have huv : u = v := le_antisymm hu hv
      subst v
      exact ⟨u,(mf u).mpr hx,rfl⟩
    · rintro ⟨w,hw,he⟩
      have hu : w = u := congrArg Prod.fst he
      have hv : w = v := congrArg Prod.snd he
      subst u
      subst v
      exact ⟨⟨(mf w).mp hw, le_rfl⟩, (mf w).mp hw, le_rfl⟩
  refine ⟨T,?_,?_⟩
  · intro x
    rw [mt, ms]
    constructor
    · rintro ⟨⟨hx,_,b,c,_⟩,ha⟩
      exact ⟨hx,c,ha,b⟩
    · rintro ⟨hx,c,ha,b⟩
      exact ⟨⟨hx,c.trans ha,b,c,ha.trans b⟩,ha⟩
  · have q := Finset.card_union_add_card_inter T (T.image Prod.swap)
    rw [un, inter, Finset.card_image_of_injective F idg,
      Finset.card_image_of_injective T inv.injective, cs, cf] at q
    rw [two_mul]
    exact q.symm

end Line

end Jammed.Plane.Expanded.Sheet
