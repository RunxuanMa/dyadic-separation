import Jammed.VacancyProfile
import Jammed.VacancyMultiplicity

/-! # Two uniform linear margins on every interior density band -/

noncomputable section
namespace Jammed.Vacancy
open Filter Topology

variable {d n : ℕ} {A B a b : ℝ}

/-- Available fraction of choices after rounding, uniform across the band. -/
def slack (d : ℕ) (A B a b : ℝ) :=
  min (A*a^d - 1) (1 - (A-B)*b^d) / 2

lemma slack_pos (h₁ : 1 < A*a^d) (h₂ : (A-B)*b^d < 1) : 0 < slack d A B a b :=
  div_pos (lt_min (sub_pos.mpr h₁) (sub_pos.mpr h₂)) (by norm_num)

private lemma normalized_gap (d : ℕ) (hn : 0 < n) (u : ℕ) (hu : abscissa d n u ≤ b) :
    (abscissa d n u)^d ≤ ((u:ℝ) / size d n)^d + (shift * d * b^(d-1)) / size d n := by
  have hs := size_pos d hn
  have hx : 0 ≤ (u:ℝ) / size d n := by positivity
  have he : abscissa d n u - (u:ℝ) / size d n = shift / size d n := by
    rw [abscissa, ← sub_div, add_sub_cancel_left]
  have hx' : (u:ℝ) / size d n ≤ abscissa d n u :=
    sub_nonneg.mp (he.symm ▸ (div_pos shift_pos hs).le)
  have h := power_gap d (hx.trans hx') hx hu (hx'.trans hu)
  rw [he, abs_of_pos (div_pos shift_pos hs), div_mul_eq_mul_div, div_mul_eq_mul_div] at h
  linarith only [(le_abs_self _).trans h]

private lemma margins (hd : 0 < d) (hB : 0 ≤ B) (hBA : B ≤ A) (ha : 0 < a)
    (hn : 0 < n) {u : ℕ} (hu : abscissa d n u ∈ Set.Icc a b)
    (he : A * ((shift * d * b^(d-1)) / size d n) ≤ slack d A B a b) :
    (1 + slack d A B a b) * n ≤ A * (u:ℝ)^d ∧
      A*((u:ℝ)+shift)^d - B*(u:ℝ)^d ≤ (1 - slack d A B a b)*n := by
  have hs := size_pos d hn
  have hb := (ha.trans_le hu.1).trans_le hu.2
  have hgap := normalized_gap d hn u hu.2
  have hA := hB.trans hBA
  have he' : B * ((shift * d * b^(d-1)) / size d n) ≤ slack d A B a b :=
    (mul_le_mul_of_nonneg_right hBA
      (div_nonneg (mul_nonneg (mul_nonneg shift_pos.le (Nat.cast_nonneg _))
        (pow_nonneg hb.le _)) hs.le)).trans he
  have hl : 2 * slack d A B a b ≤ A*a^d - 1 := by
    unfold slack
    linarith only [min_le_left (A*a^d-1) (1-(A-B)*b^d)]
  have hr : 2 * slack d A B a b ≤ 1 - (A-B)*b^d := by
    unfold slack
    linarith only [min_le_right (A*a^d-1) (1-(A-B)*b^d)]
  have h₁ : 1 + slack d A B a b ≤ A * ((u:ℝ) / size d n)^d := by
    linarith only [hl, he, mul_le_mul_of_nonneg_left hgap hA,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hu.1 d) hA]
  have h₂ : A*(abscissa d n u)^d - B*((u:ℝ)/size d n)^d ≤ 1 - slack d A B a b := by
    linarith only [hr, he', mul_le_mul_of_nonneg_left hgap hB,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha.trans_le hu.1).le hu.2 d)
        (sub_nonneg.mpr hBA)]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_pow, size_pow hd, ← mul_div_assoc, le_div_iff₀ hn'] at h₁
  rw [abscissa, div_pow, div_pow, size_pow hd, ← mul_div_assoc, ← mul_div_assoc,
    ← sub_div, div_le_iff₀ hn'] at h₂
  exact ⟨h₁, h₂⟩

/-- A family of independently optional sites at the odd side lengths.
The leading total and optional capacities are A and B per unit of u^d. -/
structure Supply (d A B : ℕ) : Prop where
  bound : B ≤ A
  room : ∀ u n, n ≤ A*u^d → Layers.Interior d n (radius (side u))
  counts : ∀ u, ∃ F H, SlotBound d (side u) F H ∧ A*u^d ≤ F ∧
    (F:ℝ) - H ≤ (A:ℝ)*((u:ℝ)+shift)^d - B*(u:ℝ)^d

variable {M H : ℕ}

/-- The integer parity array with a binary code of optional parity classes. -/
theorem supply_code {C : Finset (Point d)} (hd : 3 ≤ d) (hC : Code C) :
    Supply d (mass d) C.card := by
  refine ⟨hC.card_le (by omega), fun u _ hn => Vacancy.room hd
    (hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))), ?_⟩
  intro u
  have hc : SlotBound d (side u) (full d (side u)).card (candidates C u).card :=
    independent_count hd (side_pos u) (candidates_independent hC u)
  rw [card_candidates hC,card_full_side (by omega)] at hc
  refine ⟨_,_,hc,Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _),?_⟩
  push_cast
  exact sub_le_sub_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add_left shift_lower (u:ℝ)) d) (Nat.cast_nonneg _)) _

/-- On a compact interior band, the smaller box has room and both the
deletion count and the number of unused slots grow at least linearly. -/
theorem Supply.allocate (h : Supply d M H) (hd : 0 < d) (ha : 0 < a)
    (h₁ : 1 < (M:ℝ)*a^d) (h₂ : ((M:ℝ)-H)*b^d < 1) :
    let c := slack d M H a b
    ∀ᶠ n : ℕ in atTop, ∀ u : ℕ, abscissa d n u ∈ Set.Icc a b →
      ManyAt d n (radius (side u)) (c * Real.log 2 / 2) := by
  let c := slack d M H a b
  have hc : 0 < c := slack_pos h₁ h₂
  have ht : Tendsto (fun n => (M:ℝ) * ((shift * d * b^(d-1)) / size d n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_const_nhds (x := shift * d * b^(d-1))).div_atTop (size_unbounded hd)).const_mul
        (M:ℝ)
  filter_upwards [ht.eventually_lt_const hc, eventually_gt_atTop 0,
    multiplicity hd hc] with n he hn hmany
  intro u hu
  have hBA : (H:ℝ) ≤ M := Nat.cast_le.mpr h.bound
  obtain ⟨hl,hr⟩ := margins hd (Nat.cast_nonneg _) hBA ha hn hu he.le
  have hp : 0 ≤ c*n := mul_nonneg hc.le (Nat.cast_nonneg _)
  have hn' : n ≤ M*u^d := by
    have hh : (n:ℝ) ≤ (M:ℝ)*(u:ℝ)^d := by linarith only [hl,hp]
    exact_mod_cast hh
  obtain ⟨F,K,hslots,hF,hK⟩ := h.counts u
  have hF' : (M:ℝ)*(u:ℝ)^d ≤ F := by exact_mod_cast hF
  exact hmany _ _ _ hslots (h.room u n hn') (hn'.trans hF)
    (by linarith only [hl,hF']) (by linarith only [hr,hK])

end Jammed.Vacancy
