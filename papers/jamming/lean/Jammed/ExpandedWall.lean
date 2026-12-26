import Jammed.ExpandedLine

/-! # Four wall gaps and inward unit contacts
-/

noncomputable section
namespace Jammed.Plane.Expanded.Sheet
open Angular

variable {d : Sheet} {m p : ℕ} {x : Pt}

theorem Line.swap_iff (x : Pt) : d.Frame x.swap ↔ d.Frame x :=
  ⟨Line.exchange, Line.exchange⟩

open Line

private theorem right_flip (h : d.Valid m p) (x : Pt) :
    d.Frame (flipU (d.c m) x) ↔ d.Frame x := by
  constructor
  · intro hx
    simpa only [flipU_inv (d.c m) x] using reflectU h hx
  · exact reflectU h

private theorem bottom_flip (h : d.Valid m p) (x : Pt) :
    d.Frame (flipV x) ↔ d.Frame x := by
  constructor
  · intro hx
    simpa only [flipV_inv x] using reflectV h hx
  · exact reflectV h

theorem Valid.neg_iff (h : d.Valid m p) (x : Pt) : d.Frame (-x) ↔ d.Frame x := by
  calc
    _ ↔ d.Frame (-x.1,x.2) := bottom_flip h (-x.1,x.2)
    _ ↔ d.Frame (x.2,-x.1) := (Line.swap_iff _).symm
    _ ↔ d.Frame x.swap := bottom_flip h x.swap
    _ ↔ d.Frame x := Line.swap_iff _

private theorem through_middle (h : d.Valid m p) (x : Pt) :
    d.Frame (2*d.c m-x.1,2*d.c m-x.2) ↔ d.Frame x := by
  calc
    _ ↔ d.Frame (x.1,2*d.c m-x.2) := right_flip h (x.1,2*d.c m-x.2)
    _ ↔ d.Frame (2*d.c m-x.2,x.1) := (Line.swap_iff _).symm
    _ ↔ d.Frame x.swap := right_flip h x.swap
    _ ↔ d.Frame x := Line.swap_iff _

theorem Valid.pp_iff (h : d.Valid m p) (x : Pt) :
    d.Frame (x + (2*d.c m,2*d.c m)) ↔ d.Frame x := by
  have he : x + (2*d.c m,2*d.c m) = (2*d.c m-(-x).1,2*d.c m-(-x).2) := by
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] <;> ring
  rw [he, through_middle h, h.neg_iff]

theorem Valid.pm_iff (h : d.Valid m p) (x : Pt) :
    d.Frame (x + (2*d.c m,-(2*d.c m))) ↔ d.Frame x := by
  have he : x + (2*d.c m,-(2*d.c m)) = flipV (flipV x + (2*d.c m,2*d.c m)) := by
    apply Prod.ext <;> simp [flipV]
    ring
  rw [he, bottom_flip h, h.pp_iff, bottom_flip h]

/-- Each unnormalized wall clearance (in the coordinates u+v, u−v) is
at least one or zero. At zero there is an inward unit contact. -/
def GoodWall (d : Sheet) (m : ℕ) (x : Pt) (w : Pt → ℝ) : Prop :=
  1 ≤ w x ∨ (w x = 0 ∧ ∃ y : Pt, d.Frame y ∧ Box (d.c m) y ∧ dist2 x y = 1 ∧ 0 < w y)

private theorem patch_step {u : ℝ} (hx : d.P u) : d.P (u+1) ∨ d.P (u-1) := by
  obtain ⟨i,k,hk,rfl⟩ := hx
  by_cases he : k = d.s i + 1
  · exact .inr ⟨i,d.s i,by omega,by rw [he]; push_cast; ring⟩
  · exact .inl ⟨i,k+1,by omega,by push_cast; ring⟩

private theorem diagonal_wall (h : d.Valid m p) (hx : d.Frame x) (hb : Box (d.c m) x) :
    GoodWall d m x (fun z => z.1-z.2) := by
  rcases h.offWall hx with he|hg
  · obtain ⟨u,v⟩ := x
    change u = v at he
    subst v
    have hp : d.P u := by
      rcases hx with h'|h'|h'
      · exact (exclude_bd h h'.1 h'.2).elim
      · exact (exclude_bd h h'.2 h'.1).elim
      · exact h'.1
    obtain ⟨a,b,_,_⟩ := hb
    change 0 ≤ u+u at a
    change u+u ≤ 2*d.c m at b
    have hdist : ∀ i, corner ≤ |u-d.c i| := by
      obtain ⟨i,hi⟩ := (show Track d corner 1 u from hp)
      exact centre_gap h (row_inside h corners hi)
    have hl := hdist 0
    have hu := hdist m
    rw [h.orig, sub_zero, abs_of_nonneg (by linarith : 0 ≤ u)] at hl
    rw [abs_of_nonpos (by linarith : u-d.c m ≤ 0)] at hu
    have hc := corners.margin
    refine .inr ⟨sub_self _,?_⟩
    rcases patch_step hp with hu'|hu'
    · refine ⟨(u+1,u),.inr (.inr ⟨hu',hp⟩),?_,?_,?_⟩
      · simp only [Box]
        exact ⟨by linarith,by linarith,by linarith,by linarith⟩
      · simp only [dist2]
        ring
      · change 0 < u+1-u
        linarith
    · refine ⟨(u,u-1),.inr (.inr ⟨hp,hu'⟩),?_,?_,?_⟩
      · simp only [Box]
        exact ⟨by linarith,by linarith,by linarith,by linarith⟩
      · simp only [dist2]
        ring
      · change 0 < u-(u-1)
        linarith
  · exact .inl (by rwa [abs_of_nonneg hb.2.2.1] at hg)

private structure Mirror (d : Sheet) (m : ℕ) (f : Pt → Pt) : Prop where
  inv : Function.Involutive f
  frame : ∀ x, d.Frame (f x) ↔ d.Frame x
  box : ∀ x, Box (d.c m) x → Box (d.c m) (f x)
  unit : ∀ x y, dist2 (f x) (f y) = dist2 x y

private theorem Mirror.wall {f : Pt → Pt} {w v : Pt → ℝ}
    (hf : Mirror d m f) (hv : ∀ z, v z = w (f z))
    (hg : GoodWall d m (f x) w) : GoodWall d m x v := by
  rcases hg with ha|⟨ha,y,hy,hb,hu,hp⟩
  · exact .inl (by rw [hv]; exact ha)
  · refine .inr ⟨by rw [hv]; exact ha, f y, (hf.frame y).mpr hy, hf.box y hb, ?_, ?_⟩
    · rw [← hf.unit x (f y), hf.inv y, hu]
    · rwa [hv, hf.inv y]

private theorem vertical_mirror (h : d.Valid m p) : Mirror d m flipV := by
  refine ⟨flipV_inv, bottom_flip h, ?_, ?_⟩
  · intro x hx
    obtain ⟨a,b,c,e⟩ := hx
    simp only [Box, flipV]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro x y
    simp only [dist2,flipV]
    ring

private theorem horizontal_mirror (h : d.Valid m p) : Mirror d m (flipU (d.c m)) := by
  refine ⟨flipU_inv _, right_flip h, ?_, ?_⟩
  · intro x hx
    obtain ⟨a,b,c,e⟩ := hx
    simp only [Box, flipU]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro x y
    simp only [dist2,flipU]
    ring

private theorem other_diagonal (h : d.Valid m p) (hx : d.Frame x) (hb : Box (d.c m) x) :
    GoodWall d m x (fun z => z.1+z.2) := by
  have hf := vertical_mirror h
  exact hf.wall (fun z => by simp [flipV])
    (diagonal_wall h ((hf.frame x).mpr hx) (hf.box x hb))

theorem Valid.fourWalls (h : d.Valid m p) {x : Pt} (hx : d.Frame x) (hb : Box (d.c m) x) :
    GoodWall d m x (fun z => z.1+z.2) ∧
    GoodWall d m x (fun z => 2*d.c m-(z.1+z.2)) ∧
    GoodWall d m x (fun z => z.1-z.2) ∧
    GoodWall d m x (fun z => 2*d.c m-(z.1-z.2)) := by
  have hf := horizontal_mirror h
  have hx' := (hf.frame x).mpr hx
  have hb' := hf.box x hb
  refine ⟨other_diagonal h hx hb, ?_, diagonal_wall h hx hb, ?_⟩
  · exact hf.wall (fun z => by simp only [flipU]; ring) (diagonal_wall h hx' hb')
  · exact hf.wall (fun z => by simp only [flipU]; ring) (other_diagonal h hx' hb')

end Jammed.Plane.Expanded.Sheet
