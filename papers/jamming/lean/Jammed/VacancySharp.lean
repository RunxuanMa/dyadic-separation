import Jammed.VacancyOptimum
import Jammed.VacancyBand

/-! # The lower endpoint for independent integer vacancies

Every independent deletion pattern has the same limiting lower bound
given by an optimal binary code. The bound also holds if extra sites
are added. In the lattice family its endpoint is attained along every
large population.
-/

noncomputable section
namespace Jammed.Vacancy
open Finset Filter Topology

variable {d m n : ℕ} {D : Finset (Point d)} {ω φ a b : ℝ}

private lemma small_full (hd : 0 < d) (hm : 1 ≤ m) :
    m^d ≤ 2*(full d m).card := by
  by_cases h : m % 2 = 1
  · rw [half_box hd h]
    exact Nat.pow_le_pow_left (by omega) _
  have hs : full d (m-1) ⊆ full d m := by
    intro p hp
    obtain ⟨hx,he⟩ := mem_full.mp hp
    exact mem_full.mpr ⟨fun i => ⟨(hx i).1, (hx i).2.trans (by omega)⟩,he⟩
  have hh := Nat.mul_le_mul_left 2 (card_le_card hs)
  rw [half_box hd (by omega), Nat.sub_add_cancel hm] at hh
  exact hh

private lemma deletion_bound (hD : Independent m D) :
    2^d * D.card ≤ optimum d * m^d := by
  let u := (m-2)/2
  have hu : m ≤ side u := by unfold side u; omega
  have hs : Independent (side u) D := by
    refine ⟨?_,?_,hD.apart⟩
    · intro p hp
      obtain ⟨hx,he⟩ := mem_full.mp (hD.sub hp)
      exact mem_full.mpr ⟨fun i => ⟨(hx i).1, (hx i).2.trans (by omega)⟩,he⟩
    intro p hp i
    exact ⟨(hD.deep p hp i).1,(hD.deep p hp i).2.trans (by omega)⟩
  have h := Nat.mul_le_mul_left (2^d) hs.card_bound
  rw [mul_left_comm, ← mul_pow] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold u; omega) _))

/-- Any population retaining the independently perforated integer coset
has this lower bound, whether or not the second coset is used. -/
theorem Independent.population_lower (hD : Independent m D)
    (hd : 0 < d) (hm : 1 ≤ m) (hn : (full d m \ D).card ≤ n) :
    (mass d - optimum d) * m^d ≤ 2^d * n := by
  have hs := Nat.mul_le_mul_left (mass d) (small_full hd hm)
  have he : mass d * 2 = 2^d := by rw [mass, ← pow_succ, Nat.sub_add_cancel hd]
  rw [← mul_assoc, he, ← card_sdiff_add_card_eq_card hD.sub, mul_add] at hs
  have hh := deletion_bound hD
  have hx := Nat.mul_le_mul_left (2^d) hn
  rw [Nat.sub_mul]
  omega

/-- The binary-code endpoint of the independently perforated integer coset. -/
def minimumDensity (d : ℕ) (ω : ℝ) :=
  coefficient d ω*((mass d:ℝ)-optimum d)

theorem minimum_interval (hd : 3 ≤ d) (hω : 0 < ω) :
    Set.Icc (minimumDensity d ω) (high d ω) ⊆ AllLimits d ω := by
  obtain ⟨C,hC,hne,he⟩ := largest_code d
  have h := closed_interval hd hC hne hω
  rw [low,he] at h
  exact h

theorem minimum_quantitative (hd : 3 ≤ d) (hω : 0 < ω)
    (ha : minimumDensity d ω < a) (hab : a < b) (hb : b < high d ω) :
    ∃ c E : ℝ, 0 < c ∧ 0 < E ∧ ∀ᶠ n : ℕ in atTop, Mesh d n ω a b c E := by
  obtain ⟨C,hC,_,he⟩ := largest_code d
  exact mesh hd hC hω (by rwa [low,he]) hab hb

private lemma normalized (d n m : ℕ) (ω : ℝ) :
    Layers.density d n ω (radius m) =
      coefficient d ω*((2:ℝ)^d*n)/(m+Real.sqrt 2)^d := by
  have he : radius m = 2 / ((2 * Real.sqrt 2)*(m + Real.sqrt 2)) := by
    rw [radius_eq]
    have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    field_simp
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [Layers.density,he,div_pow,mul_pow,coefficient]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem Independent.density_lower (hD : Independent m D)
    (hd : 0 < d) (hm : 1 ≤ m) (hn : (full d m \ D).card ≤ n) (hω : 0 < ω) :
    minimumDensity d ω*((m:ℝ)/(m+Real.sqrt 2))^d ≤ Layers.density d n ω (radius m) := by
  obtain ⟨_,hC,_,hc⟩ := largest_code d
  have hopt : optimum d ≤ mass d := hc.ge.trans (hC.card_le hd)
  have hp := Nat.cast_le (α := ℝ) |>.mpr (hD.population_lower hd hm hn)
  rw [Nat.cast_mul,Nat.cast_sub hopt,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    Nat.cast_ofNat] at hp
  rw [minimumDensity,div_pow, ← mul_div_assoc, mul_assoc, normalized]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (coefficient_pos d hω).le) (by positivity)

private lemma wall_factor {M : ℕ → ℕ} (hm : Tendsto M atTop atTop) (a : ℝ) :
    Tendsto (fun i => ((M i:ℝ)+a)/(M i+Real.sqrt 2)) atTop (𝓝 1) := by
  have ht : Tendsto (fun i => (M i:ℝ) + Real.sqrt 2) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (Real.sqrt_nonneg _))
      (tendsto_natCast_atTop_atTop.comp hm)
  have hd := (tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_const_nhds (x := Real.sqrt 2-a)).div_atTop ht)
  rw [sub_zero] at hd
  apply hd.congr'
  exact Eventually.of_forall fun i => by
    have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    field_simp
    ring

/-- No independent pattern, periodic or otherwise, can beat the binary-code
lower endpoint. Extra sites in the same box are allowed in the inequality. -/
theorem limit_lower {M N : ℕ → ℕ} (hd : 0 < d) (hω : 0 < ω) (hm : Tendsto M atTop atTop)
    (hp : ∀ᶠ i in atTop, ∃ D : Finset (Point d), Independent (M i) D ∧
      (full d (M i) \ D).card ≤ N i)
    (ht : Tendsto (fun i => Layers.density d (N i) ω (radius (M i))) atTop (𝓝 φ)) :
    minimumDensity d ω ≤ φ := by
  have hf := ((wall_factor hm 0).pow d).const_mul (minimumDensity d ω)
  rw [one_pow,mul_one] at hf
  simp only [add_zero] at hf
  apply le_of_tendsto_of_tendsto hf ht
  filter_upwards [hm.eventually (eventually_ge_atTop 1),hp] with i hi hh
  obtain ⟨D,hD,hn⟩ := hh
  exact hD.density_lower hd hi hn hω

private lemma large_full (hd : 0 < d) (m : ℕ) :
    2*(full d m).card ≤ (m+2)^d := by
  by_cases h : m % 2 = 1
  · rw [half_box hd h]
    exact Nat.pow_le_pow_left (by omega) _
  have hs : full d m ⊆ full d (m+1) := by
    intro p hp
    obtain ⟨hx,he⟩ := mem_full.mp hp
    exact mem_full.mpr ⟨fun i => ⟨(hx i).1,(hx i).2.trans (by omega)⟩,he⟩
  exact (Nat.mul_le_mul_left 2 (card_le_card hs)).trans_eq (half_box hd (by omega))

private lemma population_upper {L : ℕ} (hd : 0 < d) (hn : n ≤ L*(full d m).card) :
    2^d*n ≤ mass d * L * (m+2)^d := by
  have he : mass d * 2 = 2^d := by rw [mass, ← pow_succ, Nat.sub_add_cancel hd]
  apply (Nat.mul_le_mul_left _ hn).trans
  rw [← he]
  apply le_trans _ (Nat.mul_le_mul_left _ (large_full hd m))
  exact le_of_eq (by ring)

/-- For one or more cosets with at most the full integer-site capacity each. -/
theorem limit_upper {M N : ℕ → ℕ} {L : ℕ} (hd : 0 < d) (hω : 0 < ω)
    (hm : Tendsto M atTop atTop) (hp : ∀ᶠ i in atTop, N i ≤ L*(full d (M i)).card)
    (ht : Tendsto (fun i => Layers.density d (N i) ω (radius (M i))) atTop (𝓝 φ)) :
    φ ≤ high d ω * L := by
  have hf := ((wall_factor hm 2).pow d).const_mul (high d ω * L)
  rw [one_pow,mul_one] at hf
  apply le_of_tendsto_of_tendsto ht hf
  filter_upwards [hp] with i hi
  have hh := Nat.cast_le (α := ℝ) |>.mpr (population_upper hd hi)
  push_cast at hh
  rw [normalized,high,div_pow, ← mul_div_assoc, mul_assoc, mul_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (coefficient_pos d hω).le
  simpa only [mul_assoc] using hh

end Jammed.Vacancy
