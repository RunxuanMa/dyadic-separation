import Jammed.UniformBand

/-! # A linear mesh of radii at any strict suboptimal rate

See `band` for arbitrary compact nondegenerate density intervals. Here a
compact neighborhood of the maximizing density realizes every strict
threshold below the explicit optimum, with the neighborhood allowed to
depend on the threshold.
-/

noncomputable section
namespace Jammed.Plane.Uniform
open Filter Topology Refinement Jammed.Population Jammed.Population.Entropy

theorem neighborhood {x c : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 7) (hc : c < diskRate x) :
    ∃ a b : ℝ, lower < a ∧ target L x ∈ Set.Ioo a b ∧ b < upper ∧ Mesh a b c := by
  have hc' : c < value (target L x) := by rwa [value,average_target]
  have ho := isOpen_Ioo.mem_nhds (target_inside hx)
  have ht := (continuous_value.continuousAt ho).preimage_mem_nhds (Ioi_mem_nhds hc')
  obtain ⟨l,u,hlu,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem ho ht)
  obtain ⟨a,hl,ha⟩ := exists_between hlu.1
  obtain ⟨b,hb,hu⟩ := exists_between hlu.2
  have hab := ha.trans hb
  have hs (y : ℝ) (hy : y ∈ Set.Icc a b) : y ∈ Set.Ioo lower upper ∧ c < value y :=
    hsub ⟨hl.trans_le hy.1,hy.2.trans_lt hu⟩
  have ha' := (hs a ⟨le_rfl,hab.le⟩).1.1
  have hb' := (hs b ⟨hab.le,le_rfl⟩).1.2
  obtain ⟨φ,hφ,he,_⟩ := minimum_attained ha' hab.le hb'
  exact ⟨a,b,ha',⟨ha,hb⟩,hb',band ha' hab hb' ((hs φ hφ).2.trans_eq he)⟩

/-- The maximum refers to the checkerboard rate `diskRate`. -/
theorem optimized :
    ∃ s x : ℝ, x ∈ Set.Ioo (0:ℝ) 7 ∧ surplus s = 0 ∧ diskRate x = s ∧
      (∀ y ∈ Set.Icc (0:ℝ) 7, diskRate y ≤ s) ∧
      ∀ c < s, ∃ a b : ℝ, lower < a ∧ target L x ∈ Set.Ioo a b ∧ b < upper ∧
        Mesh a b c := by
  obtain ⟨s,hs,_⟩ := root_exists
  obtain ⟨x,hx,he⟩ := rate_attained hs
  exact ⟨s,x,hx,hs,he,fun _ hy => rate_upper hs hy,
    fun _ hc => neighborhood hx (hc.trans_eq he.symm)⟩

/-- A fixed rational base valid on a whole mesh, with a linear number of
distinct radii for each sufficiently large disk count. -/
theorem explicit_multiplicity :
    ∃ a b : ℝ, lower < a ∧ a < b ∧ b < upper ∧
      ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        ∃ D : Finset ℝ, d*n ≤ (D.card:ℝ) ∧
          (∀ ρ ∈ D, Interior n ρ ∧ fraction n ρ ∈ Set.Icc a b ∧
            ∃ R : Finset (Finset Pt), (∀ Y ∈ R, Jam n ρ Y) ∧
              (∀ Y ∈ R, ∀ Z ∈ R, Equivalent 1 Y Z → Y = Z) ∧
              (135199237/100000000:ℝ)^n ≤ R.card) ∧
          (∀ φ ∈ Set.Icc a b, ∃ ρ ∈ D, |fraction n ρ - φ| ≤ C/n) := by
  obtain ⟨s,_,_,hs,_,_,he⟩ := optimized
  have hp : 0 < (135199237/100000000:ℝ) := by norm_num
  have hl := (Real.log_lt_iff_lt_exp hp).mpr (root_bracket hs).1
  obtain ⟨a,b,ha,ht,hb,d,C,hd,hC,hr⟩ := he _ hl
  refine ⟨a,b,ha,ht.1.trans ht.2,hb,d,C,hd,hC,?_⟩
  filter_upwards [hr] with n hn
  obtain ⟨D,hD,hall,hcov⟩ := hn
  refine ⟨D,hD,?_,hcov⟩
  intro ρ hρ
  obtain ⟨hi,hf,R,h₁,h₂,h₃⟩ := hall ρ hρ
  rw [mul_comm,Real.exp_nat_mul,Real.exp_log hp] at h₃
  exact ⟨hi,hf,R,h₁,h₂,h₃⟩

end Jammed.Plane.Uniform
