import Jammed.PopulationDensity

/-! # The count, coverage and filling arithmetic in one interval

For a prescribed compact interval of positive length in the open band,
the same finite family of side indices witnesses all three conclusions.
The theorem concerns the arithmetic parameters. The geometric realization
of each filling is a separate question.
-/

noncomputable section
namespace Jammed.Population
open Filter

/-- The common lower coefficient for the number of radii and the number of
seven-disk fillings per radius. Here `u` and `v` are normalized abscissae. -/
def rate (u v : ℝ) : ℝ := min ((v - u) / 2) ((1 - 23*v^2) / 14)

/-- The error coefficient for the profile `P / t²` on `[u,v]`. -/
def error (P u v : ℝ) : ℝ := P * (2*v) / (u^2 * u^2)

/-- A single set of side indices with a distinct positive radius for
each index, the specified populations and density coverage. -/
def GoodMesh (L A B c C : ℝ) (n : ℕ) (M : Finset ℕ) : Prop :=
  c * Real.sqrt n ≤ (M.card:ℝ) ∧ Set.InjOn (radius L) (↑M : Set ℕ) ∧
    (∀ m ∈ M, 2 ≤ m ∧ 0 < radius L m ∧ density L n m ∈ Set.Icc A B ∧
      ∃ a b : ℕ, a ≤ 6 ∧ a + b ≤ (m - 1)^2 ∧
        23*m^2 + 4*m + 4*a + 7*b = n ∧ c * (n:ℝ) ≤ b) ∧
    (∀ φ ∈ Set.Icc A B, ∃ m ∈ M, |density L n m - φ| ≤ C / Real.sqrt n)

/-- Explicit coefficients for the quantitative mesh. -/
theorem mesh_explicit {L A B : ℝ} (hL : 0 < L)
    (ha : 23*Real.pi/(4*L^2) < A) (hab : A < B) (hb : B < 30*Real.pi/(4*L^2)) :
    let P := Real.pi / (4 * L^2)
    let u := Real.sqrt (P / B)
    let v := Real.sqrt (P / A)
    0 < rate u v ∧ 0 < error P u v ∧
      ∀ᶠ n : ℕ in atTop, ∃ M : Finset ℕ, GoodMesh L A B (rate u v) (error P u v) n M := by
  let P := Real.pi / (4 * L^2)
  let u := Real.sqrt (P / B)
  let v := Real.sqrt (P / A)
  have hP : 0 < P := by unfold P; positivity
  have ha' : 23*P < A := by unfold P; rwa [← mul_div_assoc]
  have hb' : B < 30*P := by unfold P; rwa [← mul_div_assoc]
  have hA : 0 < A := by linarith only [ha', hP]
  have hB : 0 < B := hA.trans hab
  have hu : 0 < u := by unfold u; positivity
  have huv : u < v := root_anti hP hA hab
  have hv := hu.trans huv
  have hu2 : 1 < 30*u^2 := by
    rw [show u^2 = P / B from Real.sq_sqrt (by positivity), ← mul_div_assoc]
    exact (lt_div_iff₀ hB).mpr (by simpa using hb')
  have hv2 : 23*v^2 < 1 := by
    rw [show v^2 = P / A from Real.sq_sqrt (by positivity), ← mul_div_assoc]
    exact (div_lt_iff₀ hA).mpr (by simpa using ha')
  have hrate : 0 < rate u v :=
    lt_min (by linarith only [huv]) (by linarith only [hv2])
  have herr : 0 < error P u v := by unfold error; positivity
  refine ⟨hrate, herr, ?_⟩
  filter_upwards [eventually_ge_atTop 1, grid hu huv (1 / L),
    allocate_band hu (show 0 ≤ 1 / L by positivity) hu2 hv2] with n hn hgrid hfill
  have hs : 0 < Real.sqrt n := by positivity
  obtain ⟨M, hc, hm, hcov⟩ := hgrid
  refine ⟨M, ?_, (radius_strictAnti hL).injective.injOn, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hs.le).trans hc
  · intro m hmem
    have ht := (hm m).mp hmem
    have hm' := (point_mem hs).mp ht
    obtain ⟨hm2, a, b, hex, hcap, hpop, hbnd⟩ := hfill m hm'.1 hm'.2
    refine ⟨hm2, radius_pos hL m, ?_, a, b, hex, hcap, hpop, ?_⟩
    · rw [density_eq hL hn]
      exact profile_mem hP hA hB ht
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)).trans hbnd
  · intro φ hφ
    have ht : Real.sqrt (P / φ) ∈ Set.Icc u v := root_mem hP hA hφ
    obtain ⟨m, hmem, hdist⟩ := hcov _ ht
    refine ⟨m, hmem, ?_⟩
    have h := profile_bound hP hu ((hm m).mp hmem) ht
    rw [profile_sqrt hP (hA.trans_le hφ.1)] at h
    rw [density_eq hL hn]
    exact h.trans ((mul_le_mul_of_nonneg_left hdist herr.le).trans_eq
      (by rw [← mul_div_assoc, mul_one]))

/-- Simultaneous quantitative coverage and linearly many seven-site choices
at every selected radius, for every sufficiently large natural population. -/
theorem mesh {L A B : ℝ} (hL : 0 < L)
    (ha : 23*Real.pi/(4*L^2) < A) (hab : A < B) (hb : B < 30*Real.pi/(4*L^2)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∃ M : Finset ℕ, c * Real.sqrt n ≤ (M.card:ℝ) ∧ Set.InjOn (radius L) (↑M : Set ℕ) ∧
        (∀ m ∈ M, 2 ≤ m ∧ 0 < radius L m ∧ density L n m ∈ Set.Icc A B ∧
          ∃ a b : ℕ, a ≤ 6 ∧ a + b ≤ (m - 1)^2 ∧
            23*m^2 + 4*m + 4*a + 7*b = n ∧ c * (n:ℝ) ≤ b) ∧
        (∀ φ ∈ Set.Icc A B, ∃ m ∈ M, |density L n m - φ| ≤ C / Real.sqrt n) := by
  exact ⟨_, _, mesh_explicit hL ha hab hb⟩

/-- A uniform margin below the fully filled bulk density guarantees room
on a strictly smaller array. This implication uses only the upper endpoint. -/
theorem room {L B : ℝ} (hL : 0 < L) (hB : 0 < B) (hb : B < 30*Real.pi/(4*L^2)) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, density L n m ≤ B →
      3 ≤ m ∧ n ≤ 23*(m-1)^2 + 4*(m-1) + 7*(m-1-1)^2 := by
  let P := Real.pi / (4 * L^2)
  let u := Real.sqrt (P / B)
  let g := Real.sqrt (1 / 30)
  have hP : 0 < P := by unfold P; positivity
  have hg : 0 < g := by unfold g; positivity
  have hb' : B < 30*P := by unfold P; rwa [← mul_div_assoc]
  have hgu : g < u := Real.sqrt_lt_sqrt (by norm_num)
    ((div_lt_div_iff₀ (by norm_num : (0:ℝ) < 30) hB).mpr
      (by linarith only [hb']))
  filter_upwards [eventually_ge_atTop 1, eventually_sqrt_mul (sub_pos.mpr hgu) (2 + 1 / L)]
    with n hn hmargin
  intro m hd
  have hs : 0 < Real.sqrt n := by positivity
  have ht : 0 < point (1 / L) n m := by unfold point; positivity
  have hu : u ≤ point (1 / L) n m := by
    rw [density_eq hL hn, profile, div_le_iff₀ (by positivity)] at hd
    apply le_of_sq_le_sq _ ht.le
    rw [show u^2 = P / B from Real.sq_sqrt (by positivity)]
    exact (div_le_iff₀' hB).mpr hd
  rw [point, le_div_iff₀ hs] at hu
  have hms : g * Real.sqrt n ≤ (m:ℝ) - 1 - 1 := by linarith only [hu, hmargin]
  have hm : 3 ≤ m := by
    have h : 2 < m := by
      exact_mod_cast show (2:ℝ) < m by linarith only [hms, mul_pos hg hs]
    omega
  have hn' : n ≤ 30 * (m-1-1)^2 := by
    have hsq := pow_le_pow_left₀ (mul_pos hg hs).le hms 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
      show g^2 = 1 / 30 from Real.sq_sqrt (by norm_num)] at hsq
    have hr : (n:ℝ) ≤ 30 * ((m - 1 - 1 : ℕ):ℝ)^2 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m - 1), Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      linarith only [hsq]
    exact_mod_cast hr
  have hmono : (m-1-1)^2 ≤ (m-1)^2 := Nat.pow_le_pow_left (Nat.sub_le _ _) _
  exact ⟨hm, by omega⟩

/-- The same mesh with a numerical witness to strict interiority. The
`m - 1` array with seven disks in every interior hole accommodates `n`. -/
theorem mesh_room {L A B : ℝ} (hL : 0 < L)
    (ha : 23*Real.pi/(4*L^2) < A) (hab : A < B) (hb : B < 30*Real.pi/(4*L^2)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∃ M : Finset ℕ, c * Real.sqrt n ≤ (M.card:ℝ) ∧ Set.InjOn (radius L) (↑M : Set ℕ) ∧
        (∀ m ∈ M, 3 ≤ m ∧ n ≤ 23*(m-1)^2 + 4*(m-1) + 7*(m-1-1)^2 ∧
          0 < radius L m ∧ density L n m ∈ Set.Icc A B ∧
          ∃ a b : ℕ, a ≤ 6 ∧ a + b ≤ (m - 1)^2 ∧
            23*m^2 + 4*m + 4*a + 7*b = n ∧ c * (n:ℝ) ≤ b) ∧
        (∀ φ ∈ Set.Icc A B, ∃ m ∈ M, |density L n m - φ| ≤ C / Real.sqrt n) := by
  obtain ⟨c, C, hc, hC, hmesh⟩ := mesh hL ha hab hb
  have hB := lt_trans (by positivity : (0:ℝ) < 23*Real.pi/(4*L^2)) (ha.trans hab)
  refine ⟨c, C, hc, hC, ?_⟩
  filter_upwards [hmesh, room hL hB hb] with n hn hr
  obtain ⟨M, hcard, hinj, hsel, hcov⟩ := hn
  refine ⟨M, hcard, hinj, ?_, hcov⟩
  intro m hm
  obtain ⟨_, hpos, hd, hfill⟩ := hsel m hm
  obtain ⟨hm3, hcap⟩ := hr m hd.2
  exact ⟨hm3, hcap, hpos, hd, hfill⟩

end Jammed.Population
