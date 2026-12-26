import Separation.JumpDirections
import Separation.JumpApprox

/-! # Contact directions in the spacing normalization used for counting

Use the strict capacity calibration directly. No evaluation of the optimal
two-dimensional packing density enters the argument.
-/
noncomputable section
namespace Separation.Square.Jump
open Geometry Distance Cube Filter Set Topology

def spacingWindow (ρ : ℝ) (n : ℕ) (a b : ℝ) := Ioo (a*step ρ n) (b*step ρ n)

def Rich (n : ℕ) (t c : ℝ) :=
  ∀ x, Old (allPairs (Fin n)) N B t x →
    (∃ I : Finset (Fin n), I.Nonempty ∧ Blocked x (t^2) I) ∧
    ∀ I : Finset (Fin n), I.Nonempty → Blocked x (t^2) I →
      c*Real.sqrt n ≤ (directions x t I).card

theorem sqrt_large : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
  tendsto_atTop.mpr fun b => by
    filter_upwards [eventually_ge_atTop ⌈b^2⌉₊] with n hn
    exact Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (by exact_mod_cast hn))

private lemma band_capacity {ρ b t r : ℝ} {n : ℕ} (hd : Density ρ) (hn : 0 < n)
    (ht : 0 < t) (hu : t ≤ b * step ρ n) (hr : (1+r^2)*b^2 ≤ 1)
    (P : Finset Plane) (hp : Pack t P) (hm : ∀ Q, Pack t Q → Q.card ≤ P.card) :
    (1+r^2)*(n:ℝ) ≤ P.card := by
  have ha := hd.1
  have h := (hd.2 t ht P hp hm).1.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ht.le hu 2) (Nat.cast_nonneg _))
  rw [mul_pow,step_sq ha] at h
  have hn' : (n:ℝ) ≤ (P.card:ℝ)*b^2 := by
    field_simp at h
    linarith
  linarith only [mul_le_mul_of_nonneg_left hn' (show 0 ≤ 1+r^2 by positivity),
    mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) P.card)]

theorem band_directions {ρ b : ℝ} (hd : Density ρ) (hb : 0 < b) (hb' : b < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ t : ℝ, t ≤ b*step ρ n → Event n t → Rich n t c := by
  let r := min (1/10) (1-b)
  have hr : 0 < r := lt_min (by norm_num) (sub_pos.mpr hb')
  have hr' : r ≤ 1/10 := min_le_left _ _
  have hl : r ≤ 1-b := min_le_right _ _
  have hb₂ : (1+r^2)*b^2 ≤ 1 := by
    have ha : b^2 ≤ b := by nlinarith
    have h : r^2 ≤ 1-b := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (ha.trans hb'.le) (sq_nonneg r)]
  let c := r/(2*10^42)
  have hc : 0 < c := by unfold c;positivity
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop (10^12:ℕ),
    sqrt_large.eventually (eventually_ge_atTop (4/(r^4/10^100))),
    sqrt_large.eventually (eventually_ge_atTop (1/c))] with n hn ht' hs
  intro t hu he x hx
  have hn' : 2 ≤ n := by omega
  have hn₀ : 0 < n := by omega
  have ht : t ≤ r^4/10^100 := by
    apply (event_scale hn' he).1.trans
    rw [div_le_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ (by positivity)).mp ht']
  refine ⟨event_blocked hn' he hx,?_⟩
  intro I hi hi'
  have hh := surplus_directions hn he hx hi hi' hr hr' ht
    (band_capacity hd hn₀ he.1 hu hb₂)
  have hs' := (div_le_iff₀ hc).mp hs
  unfold c at *
  linarith only [hh,hs']

end Separation.Square.Jump
