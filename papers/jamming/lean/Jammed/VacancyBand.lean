import Jammed.VacancyLimit
import Jammed.VacancyLargeCode

/-! # The explicit higher-dimensional interval and radius count -/

noncomputable section
namespace Jammed.Vacancy
open Filter Finset

variable {d : ℕ} {ω a b : ℝ} {C : Finset (Point d)}

/-- Density of the full parity array in the large-cube limit. -/
theorem high_eq (hd : 0 < d) (ω : ℝ) :
    high d ω = ω / (Real.sqrt 2)^d * (1/2) := by
  have hm : (2:ℝ) * mass d = (2:ℝ)^d := by
    rw [mass, Nat.cast_pow, Nat.cast_ofNat, ← pow_succ', Nat.sub_add_cancel hd]
  rw [high, coefficient, mul_pow]
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  field_simp
  linarith only [congrArg (fun x : ℝ => x * ω) hm]

theorem low_eq (hd : 0 < d) (C : Finset (Point d)) (ω : ℝ) :
    low ω C = ω / (Real.sqrt 2)^d * (1/2 - (C.card:ℝ)/2^d) := by
  have hh := high_eq hd ω
  rw [low, mul_sub, ← high, hh, mul_sub, coefficient, mul_pow]
  ring

/-- Guaranteed endpoint from distinct binary labels on the axes. -/
def guaranteed (d : ℕ) (ω : ℝ) := high d ω * (1 - 1/(2:ℝ)^(Nat.clog 2 d))

theorem guaranteed_lt (hd : 0 < d) (hω : 0 < ω) : guaranteed d ω < high d ω := by
  have hh : 0 < high d ω := by rw [high_eq hd]; positivity
  unfold guaranteed
  exact mul_lt_of_lt_one_right hh (sub_lt_self _ (by positivity))

lemma code_improves (hω : 0 < ω) (hc : mass d ≤ 2^(Nat.clog 2 d) * C.card) :
    low ω C ≤ guaranteed d ω := by
  have hp := coefficient_pos d hω
  have he : (mass d:ℝ) ≤ (2:ℝ)^(Nat.clog 2 d) * C.card := by exact_mod_cast hc
  have hl := (div_le_iff₀' (by positivity : 0 < (2:ℝ)^(Nat.clog 2 d))).mpr he
  rw [low, guaranteed, high, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hp.le
  rw [mul_sub, mul_one, ← mul_div_assoc, mul_one]
  linarith only [hl]

/-- The whole closed band consists of limits along every large population. -/
theorem interval (hd : 3 ≤ d) (hω : 0 < ω) :
    Set.Icc (guaranteed d ω) (high d ω) ⊆ AllLimits d ω := by
  obtain ⟨C,hC,hne,hb⟩ := logarithmic_code (by omega : 0 < d)
  exact (Set.Icc_subset_Icc (code_improves hω hb) le_rfl).trans
    (closed_interval hd hC hne hω)

/-- Quantitative coverage and exponential multiplicity on any compact interior band. -/
theorem quantitative (hd : 3 ≤ d) (hω : 0 < ω) (ha : guaranteed d ω < a)
    (hab : a < b) (hb : b < high d ω) :
    ∃ c E : ℝ, 0 < c ∧ 0 < E ∧ ∀ᶠ n : ℕ in atTop, Mesh d n ω a b c E := by
  obtain ⟨C,hC,_,hc⟩ := logarithmic_code (by omega : 0 < d)
  exact mesh hd hC hω ((code_improves hω hc).trans_lt ha) hab hb

/-- No volume constant enters the count of radii or the count per radius. -/
theorem all_populations (hd : 3 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∃ M : Finset ℝ, c * (n:ℝ)^(1/(d:ℝ)) ≤ (M.card:ℝ) ∧ ∀ r ∈ M, ManyAt d n r c := by
  have h := guaranteed_lt (by omega : 0 < d) (by norm_num : (0:ℝ) < 1)
  obtain ⟨a,ha,hb⟩ := exists_between h
  obtain ⟨b,hab,hb'⟩ := exists_between hb
  obtain ⟨c,_,hc,_,ht⟩ := quantitative hd zero_lt_one ha hab hb'
  refine ⟨c,hc,?_⟩
  filter_upwards [ht] with n hn
  obtain ⟨M,hM,hmem,_⟩ := hn
  exact ⟨M, hM, fun r hr => (hmem r hr).2⟩

end Jammed.Vacancy
