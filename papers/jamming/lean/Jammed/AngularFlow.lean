import Jammed.AngularStruts

/-! # Contact derivatives, oriented area and finite sums

The flux on an oriented edge is the contribution to twice the first
variation of signed area. The edge vector is fixed here and its two
endpoint arguments are velocities.
-/

noncomputable section
namespace Jammed.Plane.Angular

def strain (p q d : Pt) := dot d (q-p)
def flux (p q d : Pt) := cross (p+q) d

theorem strain_reverse (p q d : Pt) : strain q p (-d) = strain p q d := by
  simp only [strain, dot, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]
  ring

theorem flux_reverse (p q d : Pt) : flux q p (-d) = -flux p q d := by
  simp only [flux, cross, Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add]
  ring

theorem Strut.reverse {p q d : Pt} (h : Strut p q d) : Strut q p (-d) := by
  change 0 ≤ strain q p (-d)
  rw [strain_reverse]
  exact h

/-- A nonnegative expression and what follows when it vanishes. -/
structure Tight (x : ℝ) (P : Prop) : Prop where
  nonneg : 0 ≤ x
  hit : x = 0 → P

variable {x y c : ℝ} {P Q : Prop}

theorem Strut.tight {p q d : Pt} (h : Strut p q d) : Tight (strain p q d) (Bar p q d) :=
  ⟨h, fun e => e⟩

theorem Tight.add (h : Tight x P) (k : Tight y Q) : Tight (x+y) (P ∧ Q) := by
  refine ⟨add_nonneg h.nonneg k.nonneg, fun e => ⟨h.hit ?_, k.hit ?_⟩⟩ <;>
    linarith only [h.nonneg, k.nonneg, e]

theorem Tight.scale (h : Tight x P) (hc : 0 < c) : Tight (c*x) P :=
  ⟨mul_nonneg hc.le h.nonneg, fun e => h.hit ((mul_eq_zero.mp e).resolve_left hc.ne')⟩

theorem Tight.unscale (h : Tight (c*x) P) (hc : 0 < c) : Tight x P := by
  refine ⟨?_, fun e => h.hit (by rw [e, mul_zero])⟩
  exact nonneg_of_mul_nonneg_right h.nonneg hc

theorem Tight.map (h : Tight x P) (f : P → Q) : Tight x Q :=
  ⟨h.nonneg, fun e => f (h.hit e)⟩

/-- Prefix sum with a definitional successor equation. -/
def total (n : ℕ) (f : ℕ → ℝ) : ℝ := Nat.rec 0 (fun i t => t + f i) n

theorem total_zero (f : ℕ → ℝ) : total 0 f = 0 := rfl

theorem total_succ (n : ℕ) (f : ℕ → ℝ) : total (n+1) f = total n f + f n := rfl

theorem total_diff (n : ℕ) (f : ℕ → ℝ) :
    total n (fun i => f i - f (i+1)) = f 0 - f n := by
  induction n with
  | zero => simp [total_zero]
  | succ n ih =>
    rw [total_succ, ih]
    ring

theorem Tight.sum {n : ℕ} {f : ℕ → ℝ} {p : ℕ → Prop}
    (h : ∀ i, i < n → Tight (f i) (p i)) : Tight (total n f) (∀ i, i < n → p i) := by
  induction n with
  | zero => exact ⟨le_rfl, fun _ _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ n ih =>
    have t := (ih fun i hi => h i (by omega)).add (h n (by omega))
    apply t.map
    intro e i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he | he
    · exact he.symm ▸ e.2
    · exact e.1 i he

def trail (n : ℕ) (p : Line) (d : Pt) :=
  total n (fun i => flux (p i) (p (i+1)) d)

theorem trail_succ (n : ℕ) (p : Line) (d : Pt) :
    trail (n+1) p d = trail n p d + flux (p n) (p (n+1)) d := rfl

end Jammed.Plane.Angular
