import Jammed.AngularBasic

/-! # Propagation through square grids and triangular strips

The lengths n and m count bars. A triangular strip has n short-row
bars, n+1 long-row bars and two slants per short-row vertex.
The case n = 0 is a single triangle.
-/

noncomputable section
namespace Jammed.Plane.Angular

abbrev Line := ℕ → Pt
abbrev Array2 := ℕ → ℕ → Pt

def Run (n : ℕ) (p : Line) (d : Pt) (a : ℝ) : Prop :=
  ∀ k, k < n → Edge (p k) (p (k+1)) d a

variable {n m : ℕ} {p q : Line} {v : Array2} {d f : Pt} {a : ℝ}

theorem Run.total (h : Run n p d a) {k : ℕ} (hk : k ≤ n) :
    Edge (p 0) (p k) d (k*a) := by
  induction k with
  | zero => constructor <;> simp
  | succ k ih =>
    have he := h k hk
    have hf := ih (by omega)
    constructor
    · rw [Nat.cast_succ]
      linear_combination he.fst + hf.fst
    · rw [Nat.cast_succ]
      linear_combination he.snd + hf.snd

theorem Run.fixed (h : Run n p d 0) {k : ℕ} (hk : k ≤ n) : p k = p 0 :=
  Edge.zero (by simpa only [mul_zero] using h.total hk : Edge (p 0) (p k) d 0)

/-- Bar conditions on a parallelogram grid. Zero widths are allowed. -/
structure Grid (n m : ℕ) (v : Array2) (d f : Pt) : Prop where
  row : ∀ i j, i < n → j ≤ m → Bar (v i j) (v (i+1) j) d
  col : ∀ i j, i ≤ n → j < m → Bar (v i j) (v i (j+1)) f

theorem Grid.swap (h : Grid n m v d f) : Grid m n (fun j i => v i j) f d :=
  ⟨fun i j hi hj => h.col j i hj hi, fun i j hi hj => h.row j i hj hi⟩

/-- Fix a horizontal edge and propagate its rate to all parallel copies. -/
theorem Grid.across (h : Grid n m v d f) (hne : cross d f ≠ 0)
    {i : ℕ} (hi : i < n) (he : Edge (v i 0) (v (i+1) 0) d a) {j : ℕ} (hj : j ≤ m) :
    Edge (v i j) (v (i+1) j) d a := by
  induction j with
  | zero => exact he
  | succ j ih =>
    exact (ih (by omega)).opposite (h.col i j hi.le hj) (h.col (i+1) j hi hj)
      (h.row i (j+1) hi hj) hne

theorem Grid.rows (h : Grid n m v d f) (hne : cross d f ≠ 0)
    (he : Run n (fun i => v i 0) d a) {j : ℕ} (hj : j ≤ m) :
    Run n (fun i => v i j) d a :=
  fun i hi => h.across hne hi (he i hi) hj

theorem Grid.fixed (h : Grid n m v d f) (hne : cross d f ≠ 0)
    (hx : Run n (fun i => v i 0) d 0) (hy : Run m (v 0) f 0)
    {i j : ℕ} (hi : i ≤ n) (hj : j ≤ m) : v i j = v 0 0 :=
  ((h.rows hne hx hj).fixed hi).trans (hy.fixed hj)

structure Strip (n : ℕ) (p q : Line) (d f : Pt) : Prop where
  base : ∀ i, i ≤ n → Bar (p i) (p (i+1)) d
  top : ∀ i, i < n → Bar (q i) (q (i+1)) d
  left : ∀ i, i ≤ n → Bar (p i) (q i) f
  right : ∀ i, i ≤ n → Bar (p (i+1)) (q i) (f-d)

private theorem cross_step (hne : cross d f ≠ 0) : cross (f-d) f ≠ 0 := by
  intro he
  apply hne
  simp only [cross, Prod.fst_sub, Prod.snd_sub] at he ⊢
  linear_combination -he

/-- The two slants transfer the rate to the next long-row edge. -/
theorem Strip.advance (h : Strip n p q d f) (hne : cross d f ≠ 0)
    {i : ℕ} (hi : i < n) (he : Edge (p i) (p (i+1)) d a) :
    Edge (p (i+1)) (p (i+2)) d a := by
  have ht := (he.triangle (h.left i hi.le) (h.right i hi.le) hne).2
  have hu := (ht.triangle (h.left (i+1) hi)
    (by rw [sub_sub_cancel]; exact h.top i hi) (cross_step hne)).1
  exact (hu.triangle (h.base (i+1) hi)
    (by rw [← neg_sub]; exact (h.right (i+1) hi).reverse) (cross_flip hne)).1

theorem Strip.base_run (h : Strip n p q d f) (hne : cross d f ≠ 0)
    (he : Edge (p 0) (p 1) d a) : Run (n+1) p d a := by
  intro i hi
  induction i with
  | zero => exact he
  | succ i ih => exact h.advance hne (by omega) (ih (by omega))

/-- All edges of a strip inherit the common angular rate. -/
theorem Strip.transfer (h : Strip n p q d f) (hne : cross d f ≠ 0)
    (he : Run (n+1) p d a) :
    Run n q d a ∧ Edge (p 0) (q 0) f a ∧ Edge (p (n+1)) (q n) (f-d) a := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    exact (he i (by omega)).opposite (h.left i hi.le) (h.left (i+1) hi)
      (h.top i hi) hne
  · exact ((he 0 (by omega)).triangle (h.left 0 (by omega)) (h.right 0 (by omega)) hne).1
  · exact ((he n (by omega)).triangle (h.left n le_rfl) (h.right n le_rfl) hne).2

end Jammed.Plane.Angular
