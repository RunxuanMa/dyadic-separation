import Jammed.ExpandedLineBase

/-! # Symmetries and empty cuts of the coordinate rectangle
-/

noncomputable section
namespace Jammed.Plane.Expanded.Sheet
open Angular

namespace Line

variable {d : Sheet} {m p : ℕ} {a u t : ℝ} {z : ℤ} {e : ℕ} {x : Pt}

theorem track_mirror (h : d.Valid m p) (hs : Strip a e)
    (hf : ∀ i, d.c (z-i) = t - d.c i) (hx : Track d a e u) : Track d a e (t-u) := by
  obtain ⟨i,k,hk,rfl⟩ := hx
  have he := h.edge (z-(i+1))
  rw [show z-(i+1)+1 = z-i by omega, hf, hf] at he
  have hs' : d.s (z-(i+1)) = d.s i := by
    have hr : (d.s (z-(i+1)) : ℝ) = d.s i := by linarith [h.edge i]
    exact_mod_cast hr
  refine ⟨z-(i+1), d.s i + e - k, by omega, ?_⟩
  rw [hf, Nat.cast_sub hk, Nat.cast_add]
  linarith [hs.width, h.edge i]

theorem end_mirror (hf : ∀ i, d.c (z-i) = t - d.c i)
    (hx : d.D u) : d.D (t-u) := by
  obtain ⟨i,b,hb,rfl⟩ := hx
  refine ⟨z-i, 1-b, by omega, ?_⟩
  rw [hf, Nat.cast_sub hb, Nat.cast_one]
  ring

def flipU (t : ℝ) (x : Pt) : Pt := (2*t-x.1,x.2)
def flipV (x : Pt) : Pt := (x.1,-x.2)

theorem flipU_inv (t : ℝ) : Function.Involutive (flipU t) := by
  intro x
  simp [flipU]

theorem flipV_inv : Function.Involutive flipV := by
  intro x
  simp [flipV]

theorem exchange (hx : d.Frame x) : d.Frame x.swap := by
  rcases hx with h'|h'|h'
  · exact .inr (.inl h'.symm)
  · exact .inl h'.symm
  · exact .inr (.inr h'.symm)

theorem reflectU (h : d.Valid m p) (hx : d.Frame x) :
    d.Frame (flipU (d.c m) x) := by
  have hf : ∀ i, d.c (2*m-i) = 2*d.c m - d.c i := by
    intro i
    rw [show (2:ℤ)*m-i = -i+2*m by omega, h.shift, h.odd]
    ring
  rcases hx with h'|h'|h'
  · exact .inl ⟨track_mirror h middle hf h'.1,h'.2⟩
  · exact .inr (.inl ⟨end_mirror hf h'.1,h'.2⟩)
  · exact .inr (.inr ⟨track_mirror h corners hf h'.1,h'.2⟩)

theorem reflectV (h : d.Valid m p) (hx : d.Frame x) :
    d.Frame (flipV x) := by
  have hf : ∀ i, d.c (0-i) = 0 - d.c i := by
    intro i
    simp [h.odd]
  change d.Frame (x.1,-x.2)
  rw [← zero_sub x.2]
  rcases hx with h'|h'|h'
  · exact .inl ⟨h'.1,end_mirror hf h'.2⟩
  · exact .inr (.inl ⟨h'.1,track_mirror h middle hf h'.2⟩)
  · exact .inr (.inr ⟨h'.1,track_mirror h corners hf h'.2⟩)

theorem outside_axis (h : d.Valid m p) (hx : d.Frame x) (j : ℤ) : x.1 ≠ d.c j := by
  have hgap : 1/2 ≤ |x.1-d.c j| := by
    rcases hx with h'|h'|h'
    · obtain ⟨i,hi⟩ := (show Track d halfSide 0 x.1 from h'.1)
      exact centre_gap h (row_half h middle hi) j
    · obtain ⟨i,hi⟩ := ends_iff.mp h'.1
      exact centre_gap h (ends_half h hi) j
    · obtain ⟨i,hi⟩ := (show Track d corner 1 x.1 from h'.1)
      exact centre_gap h (row_half h corners hi) j
  intro he
  rw [he] at hgap
  norm_num at hgap

end Line

end Jammed.Plane.Expanded.Sheet
