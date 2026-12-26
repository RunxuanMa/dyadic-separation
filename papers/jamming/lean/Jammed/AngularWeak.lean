import Jammed.AngularStruts

/-! # Local one-sided tests on the grids, strips and full wheels -/

noncomputable section
namespace Jammed.Plane.Angular

structure GridStruts (n m : ℕ) (v : Array2) (d f : Pt) : Prop where
  row : ∀ i j, i < n → j ≤ m → Strut (v i j) (v (i+1) j) d
  col : ∀ i j, i ≤ n → j < m → Strut (v i j) (v i (j+1)) f

structure StripStruts (n : ℕ) (p q : Line) (d f : Pt) : Prop where
  base : ∀ i, i ≤ n → Strut (p i) (p (i+1)) d
  top : ∀ i, i < n → Strut (q i) (q (i+1)) d
  left : ∀ i, i ≤ n → Strut (p i) (q i) f
  right : ∀ i, i ≤ n → Strut (p (i+1)) (q i) (f-d)

structure WheelStruts (v w : ℕ → Pt) (o : Pt) (b : ℕ) : Prop where
  phase : b < 2
  nearStrut : ∀ k, k < 12 → k%2 = b → Strut (v k) (w k) (near k)
  farStrut : ∀ k, k < 12 → k%2 = b → Strut (v (next k)) (w k) (far k)
  inner : ∀ k, k < 12 → k%2 = b → Strut (w k) (w (later k)) (dir (next k))
  spoke : ∀ k, k < 12 → k%2 = b → Strut (w k) o (toHub k)

structure Frame.Struts (f : Frame) (s : Gaps) : Prop where
  grid : ∀ i j, GridStruts (s i+1) (s j+1) (f.patch i j) ex ey
  gridX : ∀ i j, GridStruts (s i) 1 (f.bandX i j) ex ey
  gridY : ∀ i j, GridStruts 1 (s j) (f.bandY i j) ex ey
  bottom : ∀ i j, StripStruts (s i) (fun a => f.patch i j a 0)
    (fun a => f.bandX i j a 1) ex under
  top : ∀ i j, StripStruts (s i) (fun a => f.patch i j a (s j+1))
    (fun a => f.bandX i (j+1) a 0) ex above
  left : ∀ i j, StripStruts (s j) (f.patch i j 0) (f.bandY i j 1) ey west
  right : ∀ i j, StripStruts (s j) (f.patch i j (s i+1)) (f.bandY (i+1) j 0) ey east

end Jammed.Plane.Angular
