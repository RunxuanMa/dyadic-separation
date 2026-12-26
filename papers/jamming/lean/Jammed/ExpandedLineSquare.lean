import Jammed.ExpandedLineCount

/-! # Enumerating one square of coordinate products
-/

noncomputable section
namespace Jammed.Plane.Expanded.Sheet
open Angular

namespace Line

variable {d : Sheet} {m p : ℕ} {u : ℝ}

theorem exclude_bd (h : d.Valid m p) (hb : d.B u) (hd : d.D u) : False := by
  have hg := bd h hb hd
  norm_num at hg

theorem exclude_bp (h : d.Valid m p) (hb : d.B u) (hp : d.P u) : False := by
  have hg := bp h hb hp
  norm_num at hg

theorem exclude_dp (h : d.Valid m p) (hd : d.D u) (hp : d.P u) : False := by
  have hg := pd h hp hd
  rw [sub_self, abs_zero] at hg
  linarith [r_lo]

def InSquare (t : ℝ) (x : Pt) : Prop :=
  0 ≤ x.1 ∧ x.1 ≤ t ∧ 0 ≤ x.2 ∧ x.2 ≤ t

/-- The Cartesian products are disjoint. Exactly the grid patch
coordinates contribute diagonal sites. -/
theorem square (h : d.Valid m p) :
    ∃ S : Finset Pt, ∃ F : Finset ℝ,
      (∀ x, x ∈ S ↔ d.Frame x ∧ InSquare (d.c m) x) ∧
      (∀ u, u ∈ F ↔ (u,u) ∈ S) ∧
      S.card = 2*(m+p)*(2*m)+(2*m+p)^2 ∧ F.card = 2*m+p := by
  obtain ⟨b,hb,cb⟩ := track_segment h middle
  obtain ⟨a,ha,ca⟩ := end_segment h
  obtain ⟨f,hf,cf⟩ := track_segment h corners
  have xb : ∀ u, u ∈ b ↔ d.B u ∧ 0 ≤ u ∧ u ≤ d.c m := hb
  have xf : ∀ u, u ∈ f ↔ d.P u ∧ 0 ≤ u ∧ u ≤ d.c m := hf
  let S : Finset Pt := ((b ×ˢ a) ∪ (a ×ˢ b)) ∪ (f ×ˢ f)
  have ms : ∀ x, x ∈ S ↔ d.Frame x ∧ InSquare (d.c m) x := by
    intro x
    simp only [S, Finset.mem_union, Finset.mem_product, xb, ha, xf]
    constructor
    · rintro ((⟨⟨hl,u,v⟩,⟨hr,w,z⟩⟩|⟨⟨hl,u,v⟩,⟨hr,w,z⟩⟩)|⟨⟨hl,u,v⟩,⟨hr,w,z⟩⟩)
      · exact ⟨.inl ⟨hl,hr⟩,u,v,w,z⟩
      · exact ⟨.inr (.inl ⟨hl,hr⟩),u,v,w,z⟩
      · exact ⟨.inr (.inr ⟨hl,hr⟩),u,v,w,z⟩
    · rintro ⟨hx,u,v,w,z⟩
      rcases hx with h'|h'|h'
      · exact .inl (.inl ⟨⟨h'.1,u,v⟩,h'.2,w,z⟩)
      · exact .inl (.inr ⟨⟨h'.1,u,v⟩,h'.2,w,z⟩)
      · exact .inr ⟨⟨h'.1,u,v⟩,h'.2,w,z⟩
  refine ⟨S,f,ms,?_,?_,?_⟩
  · intro u
    rw [xf, ms]
    constructor
    · rintro ⟨hx,l,w⟩
      exact ⟨.inr (.inr ⟨hx,hx⟩),l,w,l,w⟩
    · rintro ⟨hx,l,w,_⟩
      rcases hx with h'|h'|h'
      · exact (exclude_bd h h'.1 h'.2).elim
      · exact (exclude_bd h h'.2 h'.1).elim
      · exact ⟨h'.1,l,w⟩
  · have hl : Disjoint (b ×ˢ a) (a ×ˢ b) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact exclude_bd h ((xb _).mp (Finset.mem_product.mp hx).1).1
        ((ha _).mp (Finset.mem_product.mp hy).1).1
    have hr : Disjoint ((b ×ˢ a) ∪ (a ×ˢ b)) (f ×ˢ f) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      have hfx := ((xf _).mp (Finset.mem_product.mp hy).1).1
      rcases Finset.mem_union.mp hx with hx|hx
      · exact exclude_bp h ((xb _).mp (Finset.mem_product.mp hx).1).1 hfx
      · exact exclude_dp h ((ha _).mp (Finset.mem_product.mp hx).1).1 hfx
    unfold S
    rw [ Finset.card_union_of_disjoint hr,
      Finset.card_union_of_disjoint hl, Finset.card_product, Finset.card_product,
      Finset.card_product, ca, cb, cf]
    ring
  · rw [cf]
    ring

end Line

end Jammed.Plane.Expanded.Sheet
