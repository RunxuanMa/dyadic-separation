import Jammed.LayersMask
import Jammed.LayersPhysical
import Mathlib.Data.Nat.Log

/-! # Wide density intervals in large dimension -/

noncomputable section
namespace Jammed.Layers

variable {d k s : ℕ} {ω : ℝ}

/-- A length 3k word is sufficient for each of the s vertical axes. -/
theorem word_interval (hk : 0 < k) (hlo : 6 ≤ s) (hhi : s ≤ 6^k) (hω : 0 ≤ ω) :
    Set.Icc (ω / 2^(18*k+s)) (ω / 2^(18*k)) ⊆ Spectrum (18*k+s) ω := by
  obtain ⟨E,hE⟩ := word_cover hk hlo hhi
  have h := cover_interval hE (cap_many (by omega)) hω
  have he : ω / 2^(18*k+s) * 2^s = ω / 2^(18*k) := by rw [pow_add]; field_simp
  rwa [he] at h

private lemma room_bound (k : ℕ) (hk : 3 ≤ k) : 18*(k+1)+6 ≤ 6^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    omega

private lemma enough_axes (hd : 60 ≤ d) : 18 * Nat.clog 6 d + 6 ≤ d := by
  have h := Nat.pow_pred_clog_lt_self (by decide : 1 < 6) (by omega : 1 < d)
  by_cases h' : Nat.clog 6 d ≤ 3
  · omega
  have he := Nat.succ_pred_eq_of_pos (by omega : 0 < Nat.clog 6 d)
  have hb := room_bound (Nat.clog 6 d).pred (by omega)
  omega

/-- For every large dimension, all the way from the cubic density to an
endpoint with only logarithmically many factors of two in its denominator. -/
theorem wide_interval (hd : 60 ≤ d) (hω : 0 ≤ ω) :
    Set.Icc (ω / 2^d) (ω / 2^(18 * Nat.clog 6 d)) ⊆ Spectrum d ω := by
  have hk := Nat.clog_pos (by decide : 1 < 6) (by omega : 2 ≤ d)
  have hs := enough_axes hd
  have hu := Nat.le_pow_clog (by decide : 1 < 6) d
  have h := word_interval (s := d - 18 * Nat.clog 6 d) hk (by omega) (by omega) hω
  rwa [Nat.add_sub_of_le (by omega : 18 * Nat.clog 6 d ≤ d)] at h

private lemma denom_bound (hd : 60 ≤ d) : 2^(18 * Nat.clog 6 d) ≤ (6*d)^7 := by
  have hp := Nat.pow_pred_clog_lt_self (by decide : 1 < 6) (by omega : 1 < d)
  have hk := Nat.clog_pos (by decide : 1 < 6) (by omega : 2 ≤ d)
  have h : 6^Nat.clog 6 d ≤ 6*d := by
    rw [← Nat.succ_pred_eq_of_pos hk, pow_succ']
    exact Nat.mul_le_mul_left _ hp.le
  calc
    _ = (2^18)^(Nat.clog 6 d) := pow_mul _ _ _
    _ ≤ (6^7)^(Nat.clog 6 d) := Nat.pow_le_pow_left (by decide) _
    _ = (6^Nat.clog 6 d)^7 := by rw [← pow_mul, mul_comm, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left h _

/-- An explicit polynomial denominator relative to the volume of a unit ball. -/
theorem polynomial_interval (hd : 60 ≤ d) (hω : 0 ≤ ω) :
    Set.Icc (ω / 2^d) (ω / (6*(d:ℝ))^7) ⊆ Spectrum d ω := by
  refine (Set.Icc_subset_Icc le_rfl ?_).trans (wide_interval hd hω)
  exact div_le_div_of_nonneg_left hω (by positivity) (by exact_mod_cast denom_bound hd)

end Jammed.Layers
