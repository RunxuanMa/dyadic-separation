import Jammed.ExpandedLineExist
import Jammed.ExpandedLineGeometry
import Jammed.ExpandedLineTriangle

/-! # The stretched frame in the physical square

Start with a closed triangle in the positive quadrant. Reflect across
v = 0 and then u = c m. Neither cut carries any frame site, so each
reflection doubles the count.
-/

noncomputable section
namespace Jammed.Plane.Expanded.Sheet
open Angular

namespace Line

variable {d : Sheet} {m p : ℕ} {x : Pt}

theorem double_count {S : Finset Pt} {f : Pt → Pt} (hf : Function.Involutive f)
    (dis : ∀ x ∈ S, f x ∉ S) : (S ∪ S.image f).card = 2*S.card := by
  have hdis : Disjoint S (S.image f) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact dis x hx ((image_iff hf).mp hx')
  rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injective S hf.injective,
    two_mul]

def Half (t : ℝ) (x : Pt) : Prop :=
  0 ≤ x.1+x.2 ∧ 0 ≤ x.1-x.2 ∧ x.1 ≤ t

theorem half_count (h : d.Valid m p) :
    ∃ S : Finset Pt, (∀ x, x ∈ S ↔ d.Frame x ∧ Half (d.c m) x) ∧
      S.card = 2*(m+p)*(2*m)+(2*m+p)^2+(2*m+p) := by
  obtain ⟨T,mt,ct⟩ := triangle h
  have hv (x : Pt) : d.Frame (flipV x) ↔ d.Frame x := by
    constructor
    · intro hx
      simpa only [flipV_inv x] using reflectV h hx
    · exact reflectV h
  refine ⟨T ∪ T.image flipV,?_,?_⟩
  · intro x
    rw [Finset.mem_union, image_iff flipV_inv, mt, mt, hv]
    simp only [Triangle, Half, flipV]
    constructor
    · rintro (⟨hx,a,b,c⟩|⟨hx,a,b,c⟩) <;> exact ⟨hx, by linarith, by linarith, c⟩
    · rintro ⟨hx,a,b,c⟩
      rcases le_total 0 x.2 with h0|h0
      · exact .inl ⟨hx,h0,by linarith,c⟩
      · exact .inr ⟨hx,by linarith,by linarith,c⟩
  · refine (double_count flipV_inv ?_).trans ct
    intro x hx hx'
    obtain ⟨hf,h0,_⟩ := (mt _).mp hx
    have hn : 0 ≤ -x.2 := ((mt _).mp hx').2.1
    apply outside_axis h (exchange hf) 0
    change x.2 = d.c 0
    linarith [h.orig]

end Line

open Line

/-- Exact frame size in the diamond defined by the four physical walls. -/
theorem Valid.window {d : Sheet} {m p : ℕ} (h : d.Valid m p) :
    ∃ S : Finset Pt, (∀ x, x ∈ S ↔ d.Frame x ∧ Box (d.c m) x) ∧
      S.card = 16*m^2 + 16*m*p + 2*p^2 + 4*m + 2*p := by
  obtain ⟨S,ms,cs⟩ := half_count h
  have hu (x : Pt) : d.Frame (flipU (d.c m) x) ↔ d.Frame x := by
    constructor
    · intro hx
      simpa only [flipU_inv (d.c m) x] using reflectU h hx
    · exact reflectU h
  refine ⟨S ∪ S.image (flipU (d.c m)),?_,?_⟩
  · intro x
    rw [Finset.mem_union, image_iff (flipU_inv _), ms, ms, hu]
    simp only [Half, Box, flipU]
    constructor
    · rintro (⟨hx,a,b,c⟩|⟨hx,a,b,c⟩) <;>
        exact ⟨hx,by linarith,by linarith,by linarith,by linarith⟩
    · rintro ⟨hx,a,b,c,e⟩
      rcases le_total x.1 (d.c m) with h0|h0
      · exact .inl ⟨hx,a,c,h0⟩
      · exact .inr ⟨hx,by linarith,by linarith,by linarith⟩
  · have dis : ∀ x ∈ S, flipU (d.c m) x ∉ S := by
      intro x hx hx'
      obtain ⟨hf,_,_,hu'⟩ := (ms _).mp hx
      have hv' : 2*d.c m-x.1 ≤ d.c m := ((ms _).mp hx').2.2.2
      exact outside_axis h hf m (by linarith)
    rw [double_count (flipU_inv _) dis, cs]
    ring

end Jammed.Plane.Expanded.Sheet
