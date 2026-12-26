import Jammed.ExpandedSockets
import Jammed.ExpandedWall
import Jammed.ReflectBase

/-! # Reflection of the chosen wheels, including their phases -/

noncomputable section
namespace Jammed.Plane.Expanded.Sheet
open Angular

def Occupied (d : Sheet) (m : ℕ) (w : Socket → Bool) (x : Pt) : Prop :=
  ∃ i j b, stamp m w i j = some b ∧ ∃ k ∈ tags b, x = d.C i j + tipPoint k

def Field (d : Sheet) (m : ℕ) (w : Socket → Bool) (x : Pt) : Prop :=
  d.Frame x ∨ d.Occupied m w x

variable {d : Sheet} {m p : ℕ} {w : Socket → Bool} {x : Pt}

theorem Valid.swap (h : d.Valid m p) (hx : d.Occupied m w x) :
    d.Occupied m w x.swap := by
  obtain ⟨i,j,b,he,k,hk,rfl⟩ := hx
  obtain ⟨l,hl,el⟩ := swapped hk
  exact ⟨j,i,!b,by rw [stamp_swap h.size,he]; rfl,l,hl,by rw [← el]; rfl⟩

theorem Valid.negate (h : d.Valid m p) (hx : d.Occupied m w x) :
    d.Occupied m w (-x) := by
  obtain ⟨i,j,b,he,k,hk,rfl⟩ := hx
  obtain ⟨l,hl,el⟩ := opposed hk
  refine ⟨-i,-j,b,by rw [stamp_neg h.size,he],l,hl,?_⟩
  rw [← el,neg_add]
  simp [C,h.odd]

private theorem pp (h : d.Valid m p) (x : Pt) :
    d.Occupied m w (x + (2*d.c m,2*d.c m)) ↔ d.Occupied m w x := by
  constructor
  · rintro ⟨i,j,b,he,k,hk,ex⟩
    refine ⟨i-2*m,j-2*m,b,?_,k,hk,?_⟩
    · rw [← stamp_pp h.size,sub_add_cancel,sub_add_cancel,he]
    · have a := congrArg Prod.fst ex
      have e := congrArg Prod.snd ex
      apply Prod.ext <;> simp only [C,Prod.fst_add,Prod.snd_add,h.back] at a e ⊢ <;>
        linarith only [a,e]
  · rintro ⟨i,j,b,he,k,hk,rfl⟩
    refine ⟨i+2*m,j+2*m,b,by rw [stamp_pp h.size,he],k,hk,?_⟩
    apply Prod.ext <;> simp only [C,Prod.fst_add,Prod.snd_add,h.shift] <;> ring

private theorem pm (h : d.Valid m p) (x : Pt) :
    d.Occupied m w (x + (2*d.c m,-(2*d.c m))) ↔ d.Occupied m w x := by
  constructor
  · rintro ⟨i,j,b,he,k,hk,ex⟩
    refine ⟨i-2*m,j+2*m,b,?_,k,hk,?_⟩
    · rw [← stamp_pm h.size,sub_add_cancel,add_sub_cancel_right,he]
    · have a := congrArg Prod.fst ex
      have e := congrArg Prod.snd ex
      apply Prod.ext <;> simp only [C,Prod.fst_add,Prod.snd_add,h.back,h.shift] at a e ⊢ <;>
        linarith only [a,e]
  · rintro ⟨i,j,b,he,k,hk,rfl⟩
    refine ⟨i+2*m,j-2*m,b,by rw [stamp_pm h.size,he],k,hk,?_⟩
    apply Prod.ext <;> simp only [C,Prod.fst_add,Prod.snd_add,h.shift,h.back] <;> ring

theorem Valid.symmetric (h : d.Valid m p) (w : Socket → Bool) :
    Reflect.Symmetric (d.c m) (d.Field m w) := by
  constructor
  · intro x
    exact or_congr (Line.swap_iff x) ⟨fun g => h.swap g, h.swap⟩
  · intro x
    refine or_congr (h.neg_iff x) ⟨fun g => ?_, h.negate⟩
    simpa only [neg_neg] using h.negate (x := -x) g
  · intro x
    exact or_congr (h.pp_iff x) (pp h x)
  · intro x
    rw [sub_eq_add_neg]
    exact or_congr (h.pm_iff x) (pm h x)

end Jammed.Plane.Expanded.Sheet
