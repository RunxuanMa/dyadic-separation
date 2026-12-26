import Jammed.AngularWeak
import Jammed.AngularRimStress

/-! # Positive local stress in either full wheel

With a rigid-length rim the wheel inequalities are sharp. Summing
the four weighted inequalities at each chosen tip telescopes around
the six tips. The mask and the wheel orientation need no periodicity.
-/

noncomputable section
namespace Jammed.Plane.Angular.WheelStruts

private def back (k : ℕ) := dir ((k+11)%12)

private theorem back_later (k : ℕ) : back (later k) = dir (next k) := by
  unfold back later next
  congr 1
  omega

private theorem near_dot {k : ℕ} (hk : k < 12) (p : Pt) :
    dot (near k) p = 2 * dot (dir k) p - r * dot (back k) p := by
  interval_cases k <;> norm_num [near, toHub, back, tipPoint, dir, dot] <;> ring_nf
  all_goals rw [r_sq]; ring

private theorem far_dot {k : ℕ} (hk : k < 12) (p : Pt) :
    dot (far k) p = r * dot (dir (next k)) p - 2 * dot (dir k) p := by
  interval_cases k <;> norm_num [far, next, toHub, tipPoint, dir, dot] <;> ring_nf
  all_goals rw [r_sq]; ring

private theorem spoke_dot {k : ℕ} (hk : k < 12) (p : Pt) :
    dot (toHub k) p = dot (dir (next k)) p - dot (back k) p := by
  interval_cases k <;> norm_num [next, toHub, back, tipPoint, dir, dot] <;> ring

private def value (v w : Line) (o : Pt) (k : ℕ) :=
  r * dot (back k) (v k) - dot (back k) (w k) - (r-1) * dot (back k) o

private theorem identity (v w : Line) (o : Pt) {k : ℕ} (hk : k < 12) :
    strain (v k) (w k) (near k) + strain (v (next k)) (w k) (far k) +
      (r-1) * strain (w k) o (toHub k) +
      strain (w k) (w (later k)) (dir (next k)) =
    value v w o k - value v w o (later k) +
      2 * strain (v k) (v (next k)) (dir k) +
      r * strain (v (next k)) (v (later k)) (dir (next k)) := by
  unfold value strain
  rw [back_later, near_dot hk, far_dot hk, spoke_dot hk]
  simp only [dot, Prod.fst_sub, Prod.snd_sub]
  ring

private theorem around {p : ℕ → ℝ} {b k : ℕ}
    (h : ∀ i, i < 12 → i%2 = b → 0 ≤ p i - p (later i)) (hk : k < 12) (hb : k%2 = b) :
    p k - p (later k) = 0 := by
  let q (t : ℕ) := (k + 2*(t+1))%12
  have begin : q 0 = later k := by unfold q later next; omega
  have finish : q 5 = k := by unfold q; omega
  have step (t : ℕ) : q (t+1) = later (q t) := by unfold q later next; omega
  have le (t : ℕ) : p (q t) ≤ p (later k) := by
    induction t with
    | zero => rw [begin]
    | succ t ih =>
      rw [step]
      apply le_trans _ ih
      exact sub_nonneg.mp (h (q t) (Nat.mod_lt _ (by decide)) (by unfold q; omega))
  have hh := le 5
  rw [finish] at hh
  exact le_antisymm (sub_nonpos.mpr hh) (h k hk hb)

variable {v w : Line} {o : Pt} {b : ℕ}

theorem bars (h : WheelStruts v w o b) (hv : RimBars v) : Wheel v w o b := by
  have each (k : ℕ) (hk : k < 12) (hb : k%2 = b) :=
    (((h.nearStrut k hk hb).tight.add (h.farStrut k hk hb).tight).add
      ((h.spoke k hk hb).tight.scale (sub_pos.mpr r_lo))).add (h.inner k hk hb).tight
  have he (k : ℕ) (hk : k < 12) (hb : k%2 = b) :
      Tight (value v w o k - value v w o (later k))
        (((Bar (v k) (w k) (near k) ∧ Bar (v (next k)) (w k) (far k)) ∧
          Bar (w k) o (toHub k)) ∧ Bar (w k) (w (later k)) (dir (next k))) := by
    have t := each k hk hb
    have ha : strain (v k) (v (next k)) (dir k) = 0 := hv k hk
    have hc : strain (v (next k)) (v (later k)) (dir (next k)) = 0 := hv _ (next_lt _)
    rw [identity v w o hk, ha, hc, mul_zero, mul_zero, add_zero, add_zero] at t
    exact t
  have hit (k : ℕ) (hk : k < 12) (hb : k%2 = b) :=
    (he k hk hb).hit (around (fun i hi hi' => (he i hi hi').nonneg) hk hb)
  exact ⟨h.phase, fun k hk hb => (hit k hk hb).1.1.1,
    fun k hk hb => (hit k hk hb).1.1.2, fun k hk hb => (hit k hk hb).2,
    fun k hk hb => (hit k hk hb).1.2⟩

end Jammed.Plane.Angular.WheelStruts
