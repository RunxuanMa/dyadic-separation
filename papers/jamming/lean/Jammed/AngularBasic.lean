import Jammed.Tile

/-! # Angular rates of plane bars

Here the coordinate axes are u and v, lengths are in disk diameters,
and p, q, x, y below are endpoint velocities. A directed bar vector d
has rate a when the velocity difference is a times the left normal to d.
-/

noncomputable section
namespace Jammed.Plane.Angular

def ex : Pt := (1,0)
def ey : Pt := (0,1)

def Bar (p q d : Pt) : Prop := dot d (q-p) = 0

structure Edge (p q d : Pt) (a : ℝ) : Prop where
  fst : q.1 - p.1 = -a*d.2
  snd : q.2 - p.2 = a*d.1

variable {p q x y d f : Pt} {a b : ℝ}

theorem Bar.reverse (h : Bar p q d) : Bar q p (-d) := by
  simp only [Bar, dot, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg] at h ⊢
  linear_combination h

theorem Edge.reverse (h : Edge p q d a) : Edge q p (-d) a := by
  constructor
  · simp only [Prod.snd_neg]
    linear_combination -h.fst
  · simp only [Prod.fst_neg]
    linear_combination -h.snd

theorem Edge.bar (h : Edge p q d a) : Bar p q d := by
  simp only [Bar, dot, Prod.fst_sub, Prod.snd_sub, h.fst, h.snd]
  ring

theorem Bar.rate (h : Bar p q d) (hu : dot d d = 1) :
    Edge p q d (cross d (q-p)) := by
  simp only [Bar, dot, Prod.fst_sub, Prod.snd_sub] at h hu
  constructor
  · simp only [cross, Prod.fst_sub, Prod.snd_sub]
    linear_combination d.1 * h - (q.1-p.1) * hu
  · simp only [cross, Prod.fst_sub, Prod.snd_sub]
    linear_combination d.2 * h - (q.2-p.2) * hu

theorem Edge.unique (h : Edge p q d a) (g : Edge p q d b) (hu : dot d d = 1) : a = b := by
  unfold dot at hu
  linear_combination d.2 * h.fst - d.2 * g.fst - d.1 * h.snd + d.1 * g.snd - (a-b) * hu

theorem Edge.zero (h : Edge p q d 0) : q = p :=
  Prod.ext (sub_eq_zero.mp (by simpa using h.fst)) (sub_eq_zero.mp (by simpa using h.snd))

theorem cross_flip (h : cross d f ≠ 0) : cross f d ≠ 0 := by
  intro he
  apply h
  unfold cross at he ⊢
  linear_combination -he

/-- One known rate fixes the two other sides of a nondegenerate triangle. -/
theorem Edge.triangle (h : Edge p q d a) (hp : Bar p x f) (hq : Bar q x (f-d))
    (hne : cross d f ≠ 0) : Edge p x f a ∧ Edge q x (f-d) a := by
  let u : Pt := (x.1 - p.1 + a * f.2, x.2 - p.2 - a * f.1)
  simp only [Bar, dot, Prod.fst_sub, Prod.snd_sub] at hp hq
  have hu : u = 0 := by
    apply pin hne
    · dsimp only [u, dot]
      linear_combination hp - hq - (f.1-d.1)*h.fst - (f.2-d.2)*h.snd
    · dsimp only [u, dot]
      linear_combination hp
  have h₁ := congrArg Prod.fst hu
  have h₂ := congrArg Prod.snd hu
  simp only [u, Prod.fst_zero, Prod.snd_zero] at h₁ h₂
  constructor
  · constructor
    · linear_combination h₁
    · linear_combination h₂
  · constructor
    · simp only [Prod.snd_sub]
      linear_combination h₁ - h.fst
    · simp only [Prod.fst_sub]
      linear_combination h₂ - h.snd

/-- Opposite sides of a nondegenerate parallelogram have equal rates. -/
theorem Edge.opposite (h : Edge p q d a) (hp : Bar p x f) (hq : Bar q y f)
    (hx : Bar x y d) (hne : cross d f ≠ 0) : Edge x y d a := by
  let u := (y-x)-(q-p)
  have hd := h.bar
  simp only [Bar, dot, Prod.fst_sub, Prod.snd_sub] at hd hp hq hx
  have hu : u = 0 := by
    apply pin hne
    · simp only [u, dot, Prod.fst_sub, Prod.snd_sub]
      linear_combination hx - hd
    · simp only [u, dot, Prod.fst_sub, Prod.snd_sub]
      linear_combination hq - hp
  have he := sub_eq_zero.mp hu
  exact ⟨(congrArg Prod.fst he).trans h.fst, (congrArg Prod.snd he).trans h.snd⟩

end Jammed.Plane.Angular
