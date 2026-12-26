import Jammed.ReflectAxes
import Jammed.ReflectScalar

/-! # Tangential projection on the four walls

Projection adds a nonnegative amount at each end of an active pair
in each coordinate. A single neighbour leaving the wall suffices to
recover any discarded normal component if the projection vanishes.
-/

noncomputable section
namespace Jammed.Plane.Reflect
open Refinement Scalar

def clip (t : ℝ) (V : Pt → Pt) (x : Pt) :=
  UV (project t (X x) (X (V x))) (project t (Y x) (Y (V x)))

theorem X_clip (t : ℝ) (V : Pt → Pt) (x : Pt) :
    X (clip t V x) = project t (X x) (X (V x)) := X_UV _ _

theorem Y_clip (t : ℝ) (V : Pt → Pt) (x : Pt) :
    Y (clip t V x) = project t (Y x) (Y (V x)) := Y_UV _ _

variable {t : ℝ} {K : Finset Pt} {V : Pt → Pt} {x y : Pt}

private theorem project_gain {a b v : ℝ} (hb : 0 ≤ b ∧ b ≤ 2*t)
    (hl : a = 0 → 0 ≤ v) (hu : a = 2*t → v ≤ 0) :
    0 ≤ (b-a)*(v-project t a v) := by
  by_cases he : BoundaryPoint t a
  · rw [project_end he, sub_zero]
    rcases he with h | h
    · exact mul_nonneg (by rw [h, sub_zero]; exact hb.1) (hl h)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (h.symm ▸ hb.2)) (hu h)
  · rw [project_other he, sub_self, mul_zero]

private theorem gains (hK : ∀ z ∈ K, BoxUV t z) (hv : PlayUV t K V)
    (hx : x ∈ K) (hy : y ∈ K) :
    0 ≤ (X y-X x)*(X (V x)-X (clip t V x)) ∧
    0 ≤ (Y y-Y x)*(Y (V x)-Y (clip t V x)) := by
  rw [X_clip, Y_clip]
  exact ⟨project_gain (hK y hy).1 (hv.loX x hx) (hv.hiX x hx),
    project_gain (hK y hy).2 (hv.loY x hx) (hv.hiY x hx)⟩

theorem clip_strut (hK : ∀ z ∈ K, BoxUV t z) (hv : PlayUV t K V)
    (hx : x ∈ K) (hy : y ∈ K) (hd : dist2 x y = 1) :
    0 ≤ dot (y-x) (clip t V y-clip t V x) ∧
    (dot (y-x) (clip t V y-clip t V x) = 0 →
      (X y-X x)*(X (V x)-X (clip t V x)) = 0 ∧
      (Y y-Y x)*(Y (V x)-Y (clip t V x)) = 0) := by
  have h₀ := hv.strut x hx y hy hd
  obtain ⟨h₁,h₂⟩ := gains hK hv hx hy
  obtain ⟨h₃,h₄⟩ := gains hK hv hy hx
  have he : 2 * dot (y-x) (clip t V y-clip t V x) =
      2 * dot (y-x) (V y-V x) +
      (X y-X x)*(X (V x)-X (clip t V x)) + (Y y-Y x)*(Y (V x)-Y (clip t V x)) +
      (X x-X y)*(X (V y)-X (clip t V y)) + (Y x-Y y)*(Y (V y)-Y (clip t V y)) := by
    rw [← axes_dot, ← axes_dot]
    ring
  constructor
  · linarith only [he,h₀,h₁,h₂,h₃,h₄]
  · intro hz
    constructor <;> linarith only [he,hz,h₀,h₁,h₂,h₃,h₄]

theorem clip_fixed (hK : ∀ z ∈ K, BoxUV t z) (hb : Boundary t K)
    (hv : PlayUV t K V) (hz : ∀ z ∈ K, clip t V z = 0) : ∀ z ∈ K, V z = 0 := by
  intro z h
  have contact (u : Pt) (hu : u ∈ K) (hd : dist2 z u = 1) :=
    (clip_strut hK hv h hu hd).2 (by rw [hz _ hu, hz _ h]; simp [dot])
  apply axes_zero
  · have ex : X (clip t V z) = 0 := by rw [hz _ h, X_zero]
    by_cases ha : BoundaryPoint t (X z)
    · obtain ⟨u, hu, hd, hn⟩ := hb.edgeX z h ha
      exact (sub_eq_zero.mp ((mul_eq_zero.mp (contact u hu hd).1).resolve_left
        (sub_ne_zero.mpr hn))).trans ex
    · rwa [X_clip, project_other ha] at ex
  · have ey : Y (clip t V z) = 0 := by rw [hz _ h, Y_zero]
    by_cases ha : BoundaryPoint t (Y z)
    · obtain ⟨u, hu, hd, hn⟩ := hb.edgeY z h ha
      exact (sub_eq_zero.mp ((mul_eq_zero.mp (contact u hu hd).2).resolve_left
        (sub_ne_zero.mpr hn))).trans ey
    · rwa [Y_clip, project_other ha] at ey

end Jammed.Plane.Reflect
