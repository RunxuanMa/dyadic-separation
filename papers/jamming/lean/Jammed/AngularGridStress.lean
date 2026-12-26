import Jammed.AngularFlow
import Jammed.AngularWeak

/-! # Area of a grid patch

Each square contributes its four contact derivatives. Interior fluxes
cancel. When a band has width zero, its ends are already rim bars.
-/

noncomputable section
namespace Jammed.Plane.Angular

def rectangle (n m : ℕ) (v : Array2) :=
  trail n (fun i => v i 0) ex + trail m (v n) ey -
  trail n (fun i => v i m) ex - trail m (v 0) ey

private def square (p q x y : Pt) :=
  flux p q ex + flux q y ey - flux x y ex - flux p x ey

private theorem square_eq (p q x y : Pt) :
    square p q x y = strain p q ex + strain x y ex + strain p x ey + strain q y ey := by
  simp only [square, flux, strain, ex, ey, cross, dot, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_add, Prod.snd_add]
  ring

private theorem row_eq (n : ℕ) (p q : Line) :
    total n (fun i => square (p i) (p (i+1)) (q i) (q (i+1))) =
      trail n p ex + flux (p n) (q n) ey - trail n q ex - flux (p 0) (q 0) ey := by
  induction n with
  | zero => simp [trail, total_zero]
  | succ n ih =>
    rw [total_succ, trail_succ, trail_succ, ih, square]
    ring

private theorem rectangle_eq (n m : ℕ) (v : Array2) :
    rectangle n m v = total m (fun j => total n (fun i =>
      square (v i j) (v (i+1) j) (v i (j+1)) (v (i+1) (j+1)))) := by
  induction m with
  | zero => simp [rectangle, trail, total_zero]
  | succ m ih =>
    rw [total_succ, ← ih, row_eq n (fun i => v i m) (fun i => v i (m+1))]
    unfold rectangle
    rw [trail_succ m, trail_succ m]
    ring

variable {n m : ℕ} {v : Array2}

theorem GridStruts.tight (h : GridStruts n m v ex ey) :
    Tight (rectangle n m v) (0 < n → 0 < m → Grid n m v ex ey) := by
  rw [rectangle_eq]
  have sub (j : ℕ) (hj : j < m) (i : ℕ) (hi : i < n) :=
    (((h.row i j hi hj.le).tight.add (h.row i (j+1) hi hj).tight).add
      (h.col i j hi.le hj).tight).add (h.col (i+1) j hi hj).tight
  have each (j : ℕ) (hj : j < m) (i : ℕ) (hi : i < n) :
      Tight (square (v i j) (v (i+1) j) (v i (j+1)) (v (i+1) (j+1)))
        (((Bar (v i j) (v (i+1) j) ex ∧ Bar (v i (j+1)) (v (i+1) (j+1)) ex) ∧
          Bar (v i j) (v i (j+1)) ey) ∧ Bar (v (i+1) j) (v (i+1) (j+1)) ey) := by
    rw [square_eq]
    exact sub j hj i hi
  apply (Tight.sum (fun j hj => Tight.sum (each j hj))).map
  intro hs hn hm
  constructor
  · intro i j hi hj
    rcases Nat.eq_or_lt_of_le hj with he | he
    · obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      subst j
      exact (hs a (by omega) i hi).1.1.2
    · exact (hs j he i hi).1.1.1
  · intro i j hi hj
    rcases Nat.eq_or_lt_of_le hi with he | he
    · obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      subst i
      exact (hs j hj a (by omega)).2
    · exact (hs j hj i he).1.2

end Jammed.Plane.Angular
