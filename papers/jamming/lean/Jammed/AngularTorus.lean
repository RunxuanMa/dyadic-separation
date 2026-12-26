import Jammed.AngularFlow

/-! # Every nonnegative periodic divergence is zero

Only the period of each flux in its own direction is needed. Start
the summation at an arbitrary index pair to obtain the local conclusion.
-/

noncomputable section
namespace Jammed.Plane.Angular

theorem Tight.divergence {X Y : Field} {n : ℕ} {p : Mask} (hn : 0 < n)
    (hx : ∀ i j : ℤ, X (i+n) j = X i j) (hy : ∀ i j : ℤ, Y i (j+n) = Y i j)
    (h : ∀ i j : ℤ, Tight (X i j - X (i+1) j + (Y i j - Y i (j+1))) (p i j))
    (i j : ℤ) : p i j := by
  let z (k : ℕ) (b : ℤ) := total k (fun a => Y (i+a) b)
  have line (b : ℤ) : Tight (z n b - z n (b+1)) (p i b) := by
    let f (a : ℕ) := X (i+a) b - X (i+a+1) b + (Y (i+a) b - Y (i+a) (b+1))
    have eq (k : ℕ) : total k f = X i b - X (i+k) b + (z k b - z k (b+1)) := by
      induction k with
      | zero => simp [total_zero, z]
      | succ k ih =>
        rw [total_succ, ih]
        simp only [z, f, total_succ, Nat.cast_succ, ← add_assoc]
        ring
    have ht : Tight (total n f) (∀ a : ℕ, a < n → p (i+a) b) :=
      Tight.sum (fun a _ => h (i+a) b)
    rw [eq n, hx, sub_self, zero_add] at ht
    exact ht.map (fun e => by simpa using e 0 hn)
  let g (k : ℕ) := z n (j+k)
  have wrap : g n = g 0 := by simp only [g, z, hy, Nat.cast_zero, add_zero]
  have t (k : ℕ) : Tight (g k - g (k+1)) (p i (j+k)) := by
    simp only [g, Nat.cast_succ, ← add_assoc]
    exact line (j+k)
  have ht := Tight.sum (n := n) (fun k _ => t k)
  rw [total_diff n g, wrap, sub_self] at ht
  simpa using ht.hit rfl 0 hn

end Jammed.Plane.Angular
