import Jammed.AlphabetEntropy
import Jammed.PopulationRoot

/-! # Optimized multiplicity for the fixed checkerboard arrays -/

noncomputable section
namespace Jammed.Plane.Alphabet
open Filter Topology Jammed.Population Jammed.Population.Entropy

/-- There is a density in the open band at which every exponent strictly
below the maximal checkerboard rate is achieved for all large populations. -/
theorem optimal_rate :
    ∃ s x : ℝ, x ∈ Set.Ioo (0:ℝ) 7 ∧ surplus s = 0 ∧ diskRate x = s ∧
      (∀ y ∈ Set.Icc (0:ℝ) 7, diskRate y ≤ s) ∧
      ∀ c < s, ∃ ρ : ℕ → ℝ, Tendsto (fun n => fraction n (ρ n)) atTop (𝓝 (target L x)) ∧
        ∀ᶠ n in atTop, Interior n (ρ n) ∧ Rich n (ρ n) c := by
  obtain ⟨s,hs,_⟩ := root_exists
  obtain ⟨x,hx,he⟩ := rate_attained hs
  refine ⟨s,x,hx,hs,he,fun _ hy => rate_upper hs hy,?_⟩
  intro c hc
  exact entropy_band (Set.Ioo_subset_Icc_self hx) (hc.trans_eq he.symm)

/-- A rational base below the optimal one. Labels have already been
removed, as have all identifications by the eight square symmetries. -/
theorem explicit_multiplicity :
    ∃ x ∈ Set.Ioo (0:ℝ) 7, ∃ ρ : ℕ → ℝ,
      Tendsto (fun n => fraction n (ρ n)) atTop (𝓝 (target L x)) ∧
      ∀ᶠ n in atTop, Interior n (ρ n) ∧
        ∃ D : Finset (Finset Pt), (∀ Y ∈ D, Jam n (ρ n) Y) ∧
          (∀ Y ∈ D, ∀ Z ∈ D, Equivalent 1 Y Z → Y = Z) ∧
          (135199237/100000000:ℝ)^n ≤ D.card := by
  obtain ⟨s,x,hx,hs,_,_,he⟩ := optimal_rate
  have hp : 0 < (135199237/100000000:ℝ) := by norm_num
  have hl := (Real.log_lt_iff_lt_exp hp).mpr (root_bracket hs).1
  obtain ⟨ρ,ht,hr⟩ := he _ hl
  refine ⟨x,hx,ρ,ht,?_⟩
  filter_upwards [hr] with n hn
  obtain ⟨hi,D,h₁,h₂,h₃⟩ := hn
  rw [mul_comm,Real.exp_nat_mul,Real.exp_log hp] at h₃
  exact ⟨hi,D,h₁,h₂,h₃⟩

end Jammed.Plane.Alphabet
