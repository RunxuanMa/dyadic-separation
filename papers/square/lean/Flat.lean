import SlopeSum

/-! Uniform flatness at all bounded distances above the discrete minimum. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Filter

variable {j : ℕ}

lemma shifted_cost (hj : 3 ≤ j) {p : Params j} {m u : ℤ} {C D : ℝ}
    (hm : aboveMin p m ≤ C) (hu : |((u-m:ℤ):ℝ)| ≤ D) :
    aboveMin p u ≤ C+D*3200 := by
  have h := cost_dist hj p m (u-m)
  rw [add_sub_cancel] at h
  unfold aboveMin at hm ⊢; linarith [(abs_le.mp h).2]

theorem min_interior (C : ℝ) :
    ∀ᶠ j in atTop, ∀ (p : Params j) (m : ℤ), aboveMin p m ≤ C → InteriorIndex j m := by
  filter_upwards [eventually_ge_atTop 3,controlled_eventually (by norm_num : (0:ℝ)<1),
    small_slope (C+3200) (by norm_num : (0:ℝ)<1)] with j hj h hs
  intro p m hm
  have ht := shifted_cost hj hm (show |((m-1-m:ℤ):ℝ)| ≤ 1 by push_cast; ring_nf; norm_num)
  by_contra hn
  have hh := (h p (m-1)).2
  rw [sub_add_cancel] at hh
  have ha := abs_le.mp (hs p m (by linarith))
  have hb := abs_le.mp (hs p (m-1) (by linarith))
  linarith [hh hn]

theorem min_safe (C : ℝ) (D : ℤ) :
    ∀ᶠ j in atTop, ∀ (p : Params j) (m : ℤ), aboveMin p m ≤ C → Safe j m D := by
  filter_upwards [eventually_ge_atTop 3,min_interior (C+D*3200)] with j hj h
  intro p m hm
  have hh (u : ℤ) (hu : |m-u| < D) : InteriorIndex j u := by
    refine h p u (shifted_cost hj hm ?_)
    rw [← Int.cast_abs,abs_sub_comm]
    exact_mod_cast hu.le
  constructor
  · intro a
    by_contra! ha
    exact (hh _ ha).1 (dvd_mul_left _ _)
  · intro a
    by_contra! ha
    exact (hh _ ha).2 (dvd_mul_left _ _)

theorem small_step_cost (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (p : Params j) (m : ℤ), aboveMin p m ≤ C →
      |cost p m-cost p (m-1)| ≤ ε := by
  filter_upwards [eventually_ge_atTop 3,min_interior C,small_slope C he] with j hj hi hs
  intro p m hm
  rw [cost_interior hj p (hi p m hm)]
  exact hs p m hm

lemma interval_diff {F : ℤ → ℝ} {ε : ℝ} (a b : ℤ) (hab : a ≤ b)
    (h : ∀ i, a < i → i ≤ b → |F i-F (i-1)| ≤ ε) :
    |F b-F a| ≤ ((b-a:ℤ):ℝ)*ε := by
  have he : (∑ i ∈ Finset.range (b-a).toNat, (F (a+(i:ℤ)+1)-F (a+i))) = F b-F a := by
    have he := Finset.sum_range_sub (fun i : ℕ => F (a+i)) (b-a).toNat
    simpa only [Nat.cast_add,Nat.cast_one,← add_assoc,Nat.cast_zero,add_zero,
      Int.toNat_of_nonneg (show 0 ≤ b-a by omega),add_sub_cancel] using he
  rw [← he]
  apply (sum_abs_bound _ _ ε ?_).trans
  · rw [Finset.card_range,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  intro i hi
  rw [Finset.mem_range] at hi
  simpa using h (a+i+1) (by omega) (by omega)

theorem min_local (C D : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (p : Params j) (m u : ℤ), aboveMin p m ≤ C →
      |((u-m:ℤ):ℝ)| ≤ D → |cost p u-cost p m| ≤ |((u-m:ℤ):ℝ)| * ε := by
  filter_upwards [eventually_ge_atTop 3,small_step_cost (C+D*3200) he] with j hj h
  intro p m u hm hu
  have hi (i : ℤ) (h₁ : |i-m| ≤ |u-m|) : |cost p i-cost p (i-1)| ≤ ε :=
    h p i (shifted_cost hj hm ((by exact_mod_cast h₁ : |((i-m:ℤ):ℝ)| ≤ |((u-m:ℤ):ℝ)|).trans hu))
  rcases le_total m u with hl|hl
  · rw [← Int.cast_abs,abs_of_nonneg (sub_nonneg.mpr hl)]
    apply interval_diff m u hl
    intro i h₁ h₂
    apply hi
    rw [abs_of_nonneg (sub_nonneg.mpr hl),abs_le]; omega
  · rw [abs_sub_comm,← Int.cast_abs,abs_sub_comm u m,abs_of_nonneg (sub_nonneg.mpr hl)]
    apply interval_diff u m hl
    intro i h₁ h₂
    apply hi
    rw [abs_sub_comm u m,abs_of_nonneg (sub_nonneg.mpr hl),abs_le]; omega

/-- A global lower support with arbitrarily small slope at each bounded near-minimum. -/
theorem min_flat (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (p : Params j) (m u : ℤ), aboveMin p m ≤ C →
      aboveMin p m - aboveMin p u ≤ |((u-m:ℤ):ℝ)| * ε := by
  filter_upwards [min_local C (C/ε) he] with j h
  intro p m u hm
  rcases le_total |((u-m:ℤ):ℝ)| (C/ε) with hl|hl
  · have hh := (abs_le.mp (h p m u hm hl)).1
    unfold aboveMin; linarith
  rw [div_le_iff₀ he] at hl
  linarith [aboveMin_nn p u]

theorem bounded_pair : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ j in atTop, ∀ p : Params j,
    ∃ m : ℤ, Safe j m 80 ∧ P j-3*X j ≤ 2*m ∧ 2*m ≤ X j ∧
      aboveMin p m + aboveMin p (m+X j) ≤ A := by
  obtain ⟨A,ha,h⟩ := near_pair
  refine ⟨A,ha,?_⟩
  filter_upwards [h,min_safe A 80] with j hh hs
  intro p
  obtain ⟨m,hl,hu,he⟩ := hh p
  exact ⟨m,hs p m (by linarith [aboveMin_nn p (m+X j)]),hl,hu,he⟩

end Separation.Square.InfiniteJumps.Grid
