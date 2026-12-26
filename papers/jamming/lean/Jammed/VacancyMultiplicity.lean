import Jammed.VacancySymmetry
import Jammed.VacancyCode
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Uniform exponential multiplicity and strict room -/

noncomputable section
namespace Jammed.Vacancy
open Finset Filter

variable {d n : ℕ}

private lemma choose_middle (k : ℕ) : 2^k ≤ (2*k).choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : (2*k+1).choose (k+1) = (2*k+1).choose k := by
      have h : k ≤ 2*k+1 := by omega
      simpa only [show 2*k+1-k = k+1 by omega] using Nat.choose_symm h
    have hd := ih.trans (Nat.choose_le_choose k (show 2*k ≤ 2*k+1 by omega))
    rw [show 2*k.succ = (2*k+1).succ by omega, Nat.choose_succ_succ, he, pow_succ]
    omega

lemma choose_bound {k H : ℕ} (hk : k ≤ H) : 2^(min k (H-k)) ≤ H.choose k := by
  rcases le_total k (H-k) with h | h
  · rw [min_eq_left h]
    exact (choose_middle _).trans (Nat.choose_le_choose _ (by omega))
  rw [min_eq_right h, ← Nat.choose_symm hk]
  exact (choose_middle _).trans (Nat.choose_le_choose _ (by omega))

lemma exp_bound (d : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ k H N : ℕ, k ≤ H →
      c * (n:ℝ) ≤ k → c * (n:ℝ) ≤ (H-k : ℕ) → H.choose k ≤ order d * N →
      Real.exp (c * Real.log 2 / 2 * n) ≤ N := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ho : 0 < (order d:ℝ) := Nat.cast_pos.mpr (order_pos d)
  have ha : 0 < c * Real.log 2 / 2 := by positivity
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually (eventually_ge_atTop (Real.log (order d) /
    (c * Real.log 2 / 2)))] with n h
  intro k H N hk hlo hhi hcard
  have hmin : c*(n:ℝ) ≤ (min k (H-k) : ℕ) := by
    rw [Nat.cast_min]
    exact le_min hlo hhi
  have hx := mul_le_mul_of_nonneg_right hmin hl.le
  have hs := (div_le_iff₀' ha).mp h
  have he : c * Real.log 2 / 2 * n ≤
      ((min k (H-k) : ℕ) : ℝ)*Real.log 2 - Real.log (order d) := by
    linarith only [hx, hs]
  apply (Real.exp_le_exp.mpr he).trans
  rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2),
    Real.exp_log ho]
  exact (div_le_iff₀' ho).mpr (by exact_mod_cast (choose_bound hk).trans hcard)

/-- A finite unlabelled centre set admitting a strict physical local maximum. -/
def StrictSet (n : ℕ) (r : ℝ) (X : Configuration d) : Prop :=
  ∃ P : Fin n → Fin d → ℝ, univ.image P = X ∧
    Physical.Packing r P ∧ Physical.StrictMaximum r P

/-- Exponentially many strict maxima at a single positive interior radius. -/
def ManyAt (d n : ℕ) (r c : ℝ) : Prop :=
  0 < r ∧ Layers.Interior d n r ∧ ∃ S : Finset (Configuration d),
    Distinct S ∧ (∀ X ∈ S, StrictSet n r X) ∧ Real.exp (c*n) ≤ S.card

/-- Keeping the full cube with two fewer integer steps supplies a strict competitor. -/
theorem room (hd : 3 ≤ d) {u : ℕ} (hn : n ≤ mass d * (u+1)^d) :
    Layers.Interior d n (radius (side u)) := by
  have h := configuration_realises hd (show 1 ≤ 2*u+1 by omega)
    (empty_independent d (2*u+1))
    (n := mass d * (u+1)^d) (by rw [sdiff_empty, full_odd (by omega)])
  exact Layers.interior_of_larger (h.locked (radius_pos _)) hn
    (radius_strict (by unfold side; omega))

/-- Uniform binomial lower bounds at a fixed side and total capacity. -/
def SlotBound (d m F H : ℕ) : Prop :=
  ∀ k : ℕ, ∃ S : Finset (Configuration d), Distinct S ∧
    (∀ X ∈ S, Realises (F-k) (radius m) X) ∧ H.choose k ≤ order d * S.card

/-- Two linear margins in the deletion count give a uniform exponential rate.
All radii in this assertion are strictly interior, with actual competitors. -/
theorem multiplicity (hd : 0 < d) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ m F H : ℕ, SlotBound d m F H →
      Layers.Interior d n (radius m) → n ≤ F →
      c*n ≤ (F:ℝ)-n → c*n ≤ (H:ℝ)-((F:ℝ)-n) →
      ManyAt d n (radius m) (c * Real.log 2 / 2) := by
  filter_upwards [exp_bound d hc, eventually_gt_atTop 0] with n he hn
  intro m F H hslots hi hF hk hh
  let k := F-n
  have hkr : (k:ℝ) = (F:ℝ)-n := Nat.cast_sub hF
  rw [← hkr] at hk hh
  have hpos := mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) n)
  have hle : k ≤ H := Nat.cast_le (α := ℝ) |>.mp (by linarith only [hh,hpos])
  obtain ⟨S,hs,hreal,hnum⟩ := hslots k
  have hcount : F-k = n := Nat.sub_sub_self hF
  rw [hcount] at hreal
  refine ⟨radius_pos _,hi,S,hs,?_,he k H S.card hle hk ?_ hnum⟩
  · intro X hX
    exact (hreal X hX).strict (radius_pos _) hi hd hn
  rwa [Nat.cast_sub hle]

end Jammed.Vacancy
