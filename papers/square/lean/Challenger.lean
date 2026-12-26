import Physical
import Segments

/-! Exact centered edge equations for the discrete challenger problem. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter

variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {B : ℝ}

/-- Necessary, finite constraints on a strict challenger in the ordered chart. -/
structure Challenger (p : Params j) (B : ℝ) (f : ℤ → ℝ) : Prop where
  size : 3 ≤ j
  large : 100 ≤ B
  bound : ∀ m, |f m| ≤ B
  per : Cyclic (P j) f
  odd : ∀ m, f (-m) = -f m
  slant : ∀ m, p.u < edge j p.t (inc f m 1) (inc f (Y j*m) (Y j))
  row : ∀ m, CleanRow j m → p.u < rowEdge j p.t (inc f m (X j)) (inc f (Y j*m) (X j))

lemma Reads.challenger {y : Config (population j)} (h : Reads p y f) (hj : 3 ≤ j)
    (hy : Above (spacing j p.u) y) (ho : Ordered j y) (hb : 100 ≤ B) (hc : Close j B y) :
    Challenger p B f :=
  ⟨hj,hb,h.bounded hj (by linarith) hc,h.periodic hj,h.odd hj,h.slant hj hy ho,
    h.row_edge hj hy ho⟩

def theta (p : Params j) := C j*(1+slope j p.t^2)
def eta (p : Params j) := C j*(1-slope j p.t^2)
def win (p : Params j) (f : ℤ → ℝ) (m : ℤ) := inc f m (Y j) - low j p.A (Y j)
def longWin (p : Params j) (f : ℤ → ℝ) (m : ℤ) := inc f m (X j) - low j p.A (X j)
def penalty (p : Params j) (v : ℝ) := theta p * v * (p.A-v)
def losses (p : Params j) (f : ℤ → ℝ) (m : ℤ) := penalty p (win p f m)
def slantCoeff (p : Params j) (x v : ℝ) :=
  p.t + theta p*(2*drift j p.A + x) + 2*eta p*(low j p.A (Y j)+v)

lemma theta_range (hj : 3 ≤ j) (p : Params j) : 5 ≤ theta p ∧ theta p ≤ 564/100 := by
  obtain ⟨ht,hu⟩ := tilt_bounds p.tilt
  obtain ⟨h₁,h₂⟩ := slope_sq_range hj ht hu
  obtain ⟨h₃,h₄⟩ := C_range hj
  unfold theta; constructor <;> nlinarith

lemma eta_range (hj : 3 ≤ j) (p : Params j) : |eta p| ≤ 5 := by
  obtain ⟨ht,hu⟩ := tilt_bounds p.tilt
  obtain ⟨h₁,h₂⟩ := slope_sq_range hj ht hu
  obtain ⟨h₃,h₄⟩ := C_range hj
  unfold eta; rw [abs_le]; constructor <;> nlinarith

lemma slant_exact (p : Params j) (x v : ℝ) :
    edge j p.t (drift j p.A+x) (low j p.A (Y j)+v) - p.u =
      ((P j:ℝ)+slantCoeff p x v)*x - penalty p v := by
  let d := drift j p.A
  let l := low j p.A (Y j)
  have he : -p.t + theta p*(2*l+p.A) + 2*eta p*d = 0 := by
    apply mul_left_cancel₀ (show p.A ≠ 0 by linarith [p.amp.1])
    have hh : edge j p.t d (l+p.A) = edge j p.t d l := p.second.trans p.first.symm
    unfold theta eta
    unfold edge at hh
    linarith
  rw [← p.first]
  unfold slantValue slantCoeff penalty theta eta
  unfold d l theta eta at he
  unfold edge
  linarith [congrArg (fun a => a*v) he]

lemma row_exact (p : Params j) (x y : ℝ) :
    rowEdge j p.t (low j p.A (X j)+x) (low j p.A (X j)+y) - p.u =
      ((P j:ℝ)+4*C j*low j p.A (X j))*(x+y) +
        C j*((x+y)^2+slope j p.t^2*(x-y)^2) := by
  rw [← p.row]; unfold rowEdge rowValue base; ring

theorem Challenger.oblique (h : Challenger p B f) (m : ℤ) :
    losses p f (Y j*m) < ((P j:ℝ)+slantCoeff p (density p f m) (win p f (Y j*m))) *
        density p f m := by
  have he := slant_exact p (density p f m) (win p f (Y j*m))
  rw [show drift j p.A+density p f m = inc f m 1 by unfold drift density inc; ring,
    show low j p.A (Y j)+win p f (Y j*m) = inc f (Y j*m) (Y j) by unfold win; ring] at he
  unfold losses; linarith [h.slant m]

theorem Challenger.horizontal (h : Challenger p B f) (m : ℤ) (hm : CleanRow j m) :
    let x := longWin p f m
    let y := longWin p f (Y j*m)
    0 < ((P j:ℝ)+4*C j*low j p.A (X j))*(x+y) +
        C j*((x+y)^2+slope j p.t^2*(x-y)^2) := by
  dsimp only
  rw [← row_exact]
  simp only [longWin,add_sub_cancel]
  exact sub_pos.mpr (h.row m hm)

end Separation.Square.InfiniteJumps.Grid
