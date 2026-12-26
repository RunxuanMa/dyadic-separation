import Jammed.VacancyMargins
import Jammed.VacancyMultiplicity

/-! # Quantitative coverage with exponentially many strict maxima -/

noncomputable section
namespace Jammed.Vacancy
open Filter Finset

variable {d n : ℕ} {ω a b c E : ℝ} {C : Finset (Point d)}

def low (ω : ℝ) (C : Finset (Point d)) :=
  coefficient d ω * ((mass d:ℝ) - C.card)

def high (d : ℕ) (ω : ℝ) := coefficient d ω * (mass d:ℝ)

lemma coefficient_pos (d : ℕ) (hω : 0 < ω) : 0 < coefficient d ω := by
  unfold coefficient
  positivity

lemma low_nonneg (hd : 0 < d) (hC : Code C) (hω : 0 < ω) : 0 ≤ low ω C :=
  mul_nonneg (coefficient_pos d hω).le (sub_nonneg.mpr (Nat.cast_le.mpr (hC.card_le hd)))

lemma low_lt_high (hC : C.Nonempty) (hω : 0 < ω) : low ω C < high d ω :=
  mul_lt_mul_of_pos_left (sub_lt_self _ (Nat.cast_pos.mpr (card_pos.mpr hC)))
    (coefficient_pos d hω)

/-- The same finite set of physical radii certifies the count, the exponential
multiplicity and the quantitative coverage, including the two test endpoints. -/
def Mesh (d n : ℕ) (ω a b c E : ℝ) : Prop :=
  ∃ M : Finset ℝ, c * size d n ≤ (M.card:ℝ) ∧
    (∀ r ∈ M, Layers.density d n ω r ∈ Set.Icc a b ∧ ManyAt d n r c) ∧
    (∀ φ ∈ Set.Icc a b, ∃ r ∈ M, |Layers.density d n ω r - φ| ≤ E / size d n)

lemma ManyAt.weaken {r c' : ℝ} (h : ManyAt d n r c) (hc : c' ≤ c) : ManyAt d n r c' := by
  obtain ⟨hr,hi,S,hs,hp,hn⟩ := h
  exact ⟨hr,hi,S,hs,hp, (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))).trans hn⟩

theorem side_radius_injective : Function.Injective (fun u => radius (side u)) := by
  intro x y he
  have hh := radius_strict.injective he
  unfold side at hh
  omega

def rateLower (d : ℕ) (A B u v : ℝ) := min ((v-u)/2) (slack d A B u v * Real.log 2 / 2)

/-- All constants are uniform over the chosen compact subinterval. -/
theorem Supply.mesh_explicit {M H : ℕ} (h : Supply d M H) (hd : 0 < d) (hω : 0 < ω)
    (ha : coefficient d ω*((M:ℝ)-H) < a) (hab : a < b) (hb : b < coefficient d ω*M) :
    let P := coefficient d ω
    let u := inverseProfile d P b
    let v := inverseProfile d P a
    let c := rateLower d M H u v
    let E := error d P u v
    0 < c ∧ 0 < E ∧ ∀ᶠ n : ℕ in atTop, Mesh d n ω a b c E := by
  let P := coefficient d ω
  let u := inverseProfile d P b
  let v := inverseProfile d P a
  have hP : 0 < P := coefficient_pos d hω
  have ha' := (mul_nonneg hP.le (sub_nonneg.mpr
    (Nat.cast_le.mpr h.bound))).trans_lt ha
  have hb' := ha'.trans hab
  have hu : 0 < u := inverse_pos d hP hb'
  have huv : u < v := inverse_anti hd hP ha' hab
  have hv := hu.trans huv
  have h₁ : 1 < (M:ℝ)*u^d := by
    rw [show u^d = P/b from inverse_pow hd hP hb', ← mul_div_assoc, lt_div_iff₀ hb',
      one_mul, mul_comm]
    exact hb
  have h₂ : ((M:ℝ)-H) * v^d < 1 := by
    rw [show v^d = P/a from inverse_pow hd hP ha', ← mul_div_assoc, div_lt_iff₀ ha',
      one_mul, mul_comm]
    exact ha
  have hs := slack_pos h₁ h₂
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < rateLower d M H u v :=
    lt_min (by linarith only [huv]) (by positivity)
  have hE : 0 < error d P u v := by unfold error; positivity
  refine ⟨hc, hE, ?_⟩
  filter_upwards [eventually_gt_atTop 0, grid hd hu huv,
    h.allocate hd hu h₁ h₂] with n hn hgrid hall
  obtain ⟨U, hm, hz, hnet⟩ := hgrid
  have hx := size_pos d hn
  refine ⟨U.image (fun z => radius (side z)), ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ side_radius_injective]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hx.le).trans hm
  · intro r hr
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hr
    have ht := (hz z).mp hz'
    refine ⟨?_, (hall z ht).weaken (min_le_right _ _)⟩
    rw [density_eq hd]
    exact profile_mem hd hP ha' hb' ht
  intro φ hφ
  have ht := inverse_mem d hP ha' hφ
  obtain ⟨z,hz',hnear⟩ := hnet _ ht
  refine ⟨_, mem_image_of_mem _ hz', ?_⟩
  have hg := profile_gap d hP hu ((hz z).mp hz') ht
  rw [inverse_eq hd hP (ha'.trans_le hφ.1)] at hg
  rw [density_eq hd]
  exact hg.trans ((mul_le_mul_of_nonneg_left hnear hE.le).trans_eq
    (by rw [← mul_div_assoc, mul_one]))

theorem Supply.mesh {M H : ℕ} (h : Supply d M H) (hd : 0 < d) (hω : 0 < ω)
    (ha : coefficient d ω*((M:ℝ)-H) < a) (hab : a < b) (hb : b < coefficient d ω*M) :
    ∃ c E : ℝ, 0 < c ∧ 0 < E ∧ ∀ᶠ n : ℕ in atTop, Mesh d n ω a b c E :=
  ⟨_, _, h.mesh_explicit hd hω ha hab hb⟩

/-- Explicit constants for the parity array with optional code sites. -/
theorem mesh_explicit (hd : 3 ≤ d) (hC : Code C) (hω : 0 < ω)
    (ha : low ω C < a) (hab : a < b) (hb : b < high d ω) :
    let P := coefficient d ω
    let u := inverseProfile d P b
    let v := inverseProfile d P a
    let c := rateLower d (mass d) C.card u v
    let E := error d P u v
    0 < c ∧ 0 < E ∧ ∀ᶠ n : ℕ in atTop, Mesh d n ω a b c E :=
  (supply_code hd hC).mesh_explicit (by omega) hω ha hab hb

/-- Every sufficiently large population in every fixed dimension at least
three. The parity code controls the lower endpoint of the band. -/
theorem mesh (hd : 3 ≤ d) (hC : Code C) (hω : 0 < ω)
    (ha : low ω C < a) (hab : a < b) (hb : b < high d ω) :
    ∃ c E : ℝ, 0 < c ∧ 0 < E ∧ ∀ᶠ n : ℕ in atTop, Mesh d n ω a b c E :=
  ⟨_, _, mesh_explicit hd hC hω ha hab hb⟩

end Jammed.Vacancy
