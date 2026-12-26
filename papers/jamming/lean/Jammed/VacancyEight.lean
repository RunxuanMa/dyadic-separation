import Jammed.VacancyEightCount
import Jammed.VacancySharp

/-! # A closed band up to the eight-dimensional lattice density

Every large integer population is used. On each compact interior band
one obtains a quantitative net of radii with exponential multiplicity.
No optimality theorem for the infinite-space density is needed.
-/

noncomputable section
namespace Jammed.Vacancy.Eight
open Finset Filter Topology

variable {ω a b : ℝ}

/-- Sixteen optional integer parity classes, in addition to the 128
half-integral classes, out of the 256 classes of the two cosets. -/
theorem standard_supply : Supply 8 256 144 := by
  obtain ⟨C,hC,_,hc⟩ := largest_code 8
  have hs := supply hC
  rw [hc,optimum_eight] at hs
  exact hs

theorem coefficient_eight (ω : ℝ) : coefficient 8 ω = ω / 4096 := by
  have h : (2 * Real.sqrt 2)^2 = 8 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [coefficient, show 8 = 2*4 by decide, pow_mul, h]
  norm_num

private lemma lo (ω : ℝ) :
    coefficient 8 ω * ((256:ℕ) - ((144:ℕ):ℝ)) = 7*ω/256 := by
  rw [coefficient_eight]
  push_cast
  ring

private lemma hi (ω : ℝ) : coefficient 8 ω * (256:ℕ) = ω/16 := by
  rw [coefficient_eight]
  push_cast
  ring

/-- Closed interval of limits along all large populations in dimension eight. -/
theorem interval (hω : 0 < ω) :
    Set.Icc (7*ω/256) (ω/16) ⊆ AllLimits 8 ω := by
  have h := standard_supply.closed_interval (by decide) (by decide) hω
  rwa [lo,hi] at h

/-- The net crosses the integer-coset density without an entropy gap. -/
theorem quantitative (hω : 0 < ω) (ha : 7*ω/256 < a) (hab : a < b) (hb : b < ω/16) :
    ∃ c E : ℝ, 0 < c ∧ 0 < E ∧ ∀ᶠ n : ℕ in atTop, Mesh 8 n ω a b c E :=
  standard_supply.mesh (by decide) hω (by rwa [lo]) hab (by rwa [hi])

/-- Exact restrictions on limits for the two-coset construction itself.
The numerical upper bound here is only a count of available sites. -/
theorem limit_bounds {M N : ℕ → ℕ} {φ : ℝ} (hω : 0 < ω) (hm : Tendsto M atTop atTop)
    (hp : ∀ᶠ i in atTop, ∃ D : Finset (Point 8), Independent (M i) D ∧
      (full 8 (M i) \ D).card ≤ N i ∧ N i ≤ 2*(full 8 (M i)).card)
    (ht : Tendsto (fun i => Layers.density 8 (N i) ω (radius (M i))) atTop (𝓝 φ)) :
    φ ∈ Set.Icc (7*ω/256) (ω/16) := by
  have hl := limit_lower (d := 8) (by decide) hω hm
    (hp.mono fun i ⟨D,hD,hn,_⟩ => ⟨D,hD,hn⟩) ht
  have hu := limit_upper (d := 8) (L := 2) (by decide) hω hm
    (hp.mono fun i ⟨_,_,_,hn⟩ => hn) ht
  rw [minimumDensity,optimum_eight,coefficient_eight,show mass 8 = 128 by decide] at hl
  rw [high,coefficient_eight,show mass 8 = 128 by decide] at hu
  push_cast at hl hu
  exact ⟨by linarith only [hl], by linarith only [hu]⟩

end Jammed.Vacancy.Eight
