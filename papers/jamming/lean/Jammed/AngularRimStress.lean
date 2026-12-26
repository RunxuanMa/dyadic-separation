import Jammed.AngularFlow

/-! # Positive stress on the boundary of an empty dodecagon

Twice the signed area derivative is H times the sum of the twelve
length derivatives. The proof telescopes one vertex at a time.
-/

noncomputable section
namespace Jammed.Plane.Angular

def perimeter (v : Line) := total 12 (fun k => flux (v k) (v (next k)) (dir k))

def RimBars (v : Line) : Prop :=
  ∀ k, k < 12 → Bar (v k) (v (next k)) (dir k)

def RimStruts (v : Line) : Prop :=
  ∀ k, k < 12 → Strut (v k) (v (next k)) (dir k)

private theorem rim_vertex {k : ℕ} (hk : k < 12) (p : Pt) :
    cross p (dir k) + cross p (dir (next k)) =
      H * (dot (dir k) p - dot (dir (next k)) p) := by
  interval_cases k <;> norm_num [cross, dot, next, dir, H] <;>
    ring_nf <;> rw [r_sq] <;> ring

private def tailTerm (v : Line) (k : ℕ) :=
  cross (v (k%12)) (dir (k%12)) + H * dot (dir (k%12)) (v (k%12))

private theorem rim_edge (v : Line) {k : ℕ} (hk : k < 12) :
    flux (v k) (v (next k)) (dir k) =
      H * strain (v k) (v (next k)) (dir k) + tailTerm v k - tailTerm v (k+1) := by
  have h := rim_vertex hk (v (next k))
  unfold tailTerm
  rw [Nat.mod_eq_of_lt hk]
  simp only [next, flux, strain, dot, cross, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
    Prod.snd_sub] at h ⊢
  linear_combination h

theorem perimeter_formula (v : Line) :
    perimeter v = H * total 12 (fun k => strain (v k) (v (next k)) (dir k)) := by
  have step (n : ℕ) (hn : n ≤ 12) :
      total n (fun k => flux (v k) (v (next k)) (dir k)) =
        H * total n (fun k => strain (v k) (v (next k)) (dir k)) +
          tailTerm v 0 - tailTerm v n := by
    induction n with
    | zero => simp [total_zero]
    | succ n ih =>
      rw [total_succ, total_succ, ih (by omega), rim_edge v hn]
      ring
  have he : tailTerm v 12 = tailTerm v 0 := rfl
  unfold perimeter
  rw [step 12 le_rfl, he, add_sub_cancel_right]

theorem RimStruts.tight {v : Line} (h : RimStruts v) : Tight (perimeter v) (RimBars v) := by
  rw [perimeter_formula]
  exact (Tight.sum (fun i hi => (h i hi).tight)).scale H_pos

end Jammed.Plane.Angular
