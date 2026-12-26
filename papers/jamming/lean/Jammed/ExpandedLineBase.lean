import Jammed.ExpandedSheet

/-! # Separation on individual coordinate lines
-/

noncomputable section
namespace Jammed.Plane.Expanded.Sheet
open Angular

namespace Line

variable {d : Sheet} {m p : ℕ} {i j : ℤ} {a x y : ℝ} {e : ℕ}

theorem rise (h : d.Valid m p) (i : ℤ) : d.c i + 3 ≤ d.c (i+1) := by
  rw [h.edge i]
  unfold H
  linarith [r_lo, Nat.cast_nonneg (α := ℝ) (d.s i)]

theorem ordered (h : d.Valid m p) : StrictMono d.c := by
  apply strictMono_int_of_lt_succ
  intro i
  linarith [rise h i]

/-- A chain of equally spaced interior points, with the same clearance
from each of the two bounding centre coordinates. -/
structure Strip (a : ℝ) (e : ℕ) : Prop where
  margin : 1 ≤ a
  width : 2*a+e = H

theorem middle : Strip halfSide 0 := by
  constructor <;> norm_num [halfSide, H] <;> linarith [r_lo]

theorem corners : Strip corner 1 := by
  constructor <;> norm_num [corner, H] <;> linarith [r_lo]

def Row (d : Sheet) (a : ℝ) (e : ℕ) (i : ℤ) (x : ℝ) : Prop :=
  ∃ k : ℕ, k ≤ d.s i + e ∧ x = d.c i + a + k

def Track (d : Sheet) (a : ℝ) (e : ℕ) (x : ℝ) : Prop := ∃ i : ℤ, Row d a e i x

def Ends (d : Sheet) (i : ℤ) (x : ℝ) : Prop :=
  x = d.c i + 1/2 ∨ x = d.c (i+1) - 1/2

theorem ends_iff : d.D x ↔ ∃ i, Ends d i x := by
  constructor
  · rintro ⟨i,b,hb,rfl⟩
    rcases show b = 0 ∨ b = 1 by omega with rfl | rfl
    · exact ⟨i-1, .inr (by simp)⟩
    · exact ⟨i, .inl (by push_cast; ring)⟩
  · rintro ⟨i,hx⟩
    rcases hx with rfl | rfl
    · exact ⟨i,1,le_rfl,by push_cast; ring⟩
    · exact ⟨i+1,0,Nat.zero_le _,by simp⟩

def Inside (d : Sheet) (a : ℝ) (i : ℤ) (x : ℝ) : Prop :=
  d.c i + a ≤ x ∧ x + a ≤ d.c (i+1)

theorem row_inside (h : d.Valid m p) (hs : Strip a e) (hx : Row d a e i x) :
    Inside d a i x := by
  obtain ⟨k,hk,rfl⟩ := hx
  have hk' : (k : ℝ) ≤ d.s i + (e : ℝ) := by exact_mod_cast hk
  constructor
  · exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  · linarith [hs.width, h.edge i]

theorem row_half (h : d.Valid m p) (hs : Strip a e) (hx : Row d a e i x) :
    Inside d (1/2) i x := by
  obtain ⟨l,u⟩ := row_inside h hs hx
  constructor <;> linarith [hs.margin]

theorem ends_half (h : d.Valid m p) (hx : Ends d i x) :
    Inside d (1/2) i x := by
  rcases hx with rfl | rfl <;> constructor <;> linarith [rise h i]

theorem centre_gap (h : d.Valid m p) (hx : Inside d a i x) (j : ℤ) :
    a ≤ |x-d.c j| := by
  apply le_abs.mpr
  rcases le_or_gt j i with hji|hij
  · exact .inl (by linarith [hx.1, (ordered h).monotone hji])
  · exact .inr (by linarith [hx.2, (ordered h).monotone (show i+1 ≤ j by omega)])

theorem indices (h : d.Valid m p) (hx : Inside d (1/2) i x) (hy : Inside d (1/2) j y) :
    i = j ∨ 1 ≤ |x-y| := by
  rcases lt_trichotomy i j with hij|hij|hji
  · have h' := (ordered h).monotone (show i+1 ≤ j by omega)
    exact .inr (le_abs.mpr (.inr (by linarith [hx.2, hy.1])))
  · exact .inl hij
  · have h' := (ordered h).monotone (show j+1 ≤ i by omega)
    exact .inr (le_abs.mpr (.inl (by linarith [hy.2, hx.1])))

theorem tracks (h : d.Valid m p) (hs : Strip a e) (hx : Track d a e x)
    (hy : Track d a e y) (hne : x ≠ y) : 1 ≤ |x-y| := by
  obtain ⟨i,hx⟩ := hx
  obtain ⟨j,hy⟩ := hy
  rcases indices h (row_half h hs hx) (row_half h hs hy) with rfl|hg
  · obtain ⟨k,_,rfl⟩ := hx
    obtain ⟨l,_,rfl⟩ := hy
    rcases lt_trichotomy k l with hkl|hkl|hlk
    · have hl' : (k:ℝ) + 1 ≤ l := by exact_mod_cast Nat.succ_le_of_lt hkl
      exact le_abs.mpr (.inr (by linarith))
    · exact (hne (by rw [hkl])).elim
    · have hk' : (l:ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hlk
      exact le_abs.mpr (.inl (by linarith))
  · exact hg

theorem end_sep (h : d.Valid m p) (hx : d.D x) (hy : d.D y) (hne : x ≠ y) :
    1 ≤ |x-y| := by
  obtain ⟨i,hx⟩ := ends_iff.mp hx
  obtain ⟨j,hy⟩ := ends_iff.mp hy
  rcases indices h (ends_half h hx) (ends_half h hy) with rfl|hg
  · rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact (hne rfl).elim
    · exact le_abs.mpr (.inr (by linarith [rise h i]))
    · exact le_abs.mpr (.inl (by linarith [rise h i]))
    · exact (hne rfl).elim
  · exact hg

theorem track_end (h : d.Valid m p) (hs : Strip a e) (hx : Track d a e x) (hy : d.D y) :
    a - 1/2 ≤ |x-y| := by
  obtain ⟨i,hx⟩ := hx
  obtain ⟨j,b,hb,rfl⟩ := hy
  have hb' : (b:ℝ) ≤ 1 := by exact_mod_cast hb
  have h0 := Nat.cast_nonneg (α := ℝ) b
  rcases le_abs.mp (centre_gap h (row_inside h hs hx) j) with h'|h'
  · exact le_abs.mpr (.inl (by linarith))
  · exact le_abs.mpr (.inr (by linarith))

theorem bd (h : d.Valid m p) (hx : d.B x) (hy : d.D y) : 1 ≤ |x-y| := by
  have he := track_end h middle hx hy
  unfold halfSide H at he
  linarith [r_lo]

theorem pd (h : d.Valid m p) (hx : d.P x) (hy : d.D y) : r/2 ≤ |x-y| := by
  have he := track_end h corners hx hy
  unfold corner at he
  linarith

theorem bp (h : d.Valid m p) (hx : d.B x) (hy : d.P y) : 1/2 ≤ |x-y| := by
  obtain ⟨i,hx⟩ := (show Track d halfSide 0 x from hx)
  obtain ⟨j,hy⟩ := (show Track d corner 1 y from hy)
  rcases indices h (row_half h middle hx) (row_half h corners hy) with rfl|hg
  · obtain ⟨k,_,rfl⟩ := hx
    obtain ⟨l,_,rfl⟩ := hy
    unfold halfSide corner H
    rcases lt_or_ge k l with hkl|hlk
    · have hl' : (k:ℝ) + 1 ≤ l := by exact_mod_cast Nat.succ_le_of_lt hkl
      exact le_abs.mpr (.inr (by linarith))
    · have hk' : (l:ℝ) ≤ k := by exact_mod_cast hlk
      exact le_abs.mpr (.inl (by linarith))
  · linarith

end Line

end Jammed.Plane.Expanded.Sheet
