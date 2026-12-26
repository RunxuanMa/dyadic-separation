import Jammed.PopulationEntropy
import Jammed.PopulationTilt

/-! # Interior entropy of the coefficient sequence -/

noncomputable section
namespace Jammed.Population.Entropy
open Filter Topology Slots Polynomial

variable {α : Type*} [Fintype α] {w : α → ℕ} {Q B : ℕ}
  {ι : Type*} {l : Filter ι} {n k : ι → ℕ}

/-- Strict concavity in the mean population of a site. -/
theorem Extremes.strict_concavity (h : Extremes w Q) {x y z : Set.Ioo (0:ℝ) Q}
    {a b : ℝ} (hxy : x ≠ y) (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (hz : a*x.val + b*y.val = z.val) : a*h.rate x + b*h.rate y < h.rate z := by
  have hneq : x.val ≠ y.val := fun e => hxy (Subtype.ext e)
  have hx : h.tilt x ≠ h.tilt z := by
    intro he
    have hh : x.val = z.val := (h.tilt_spec x).symm.trans
      ((congrArg (slope w) he).trans (h.tilt_spec z))
    apply hneq
    apply mul_left_cancel₀ hb.ne'
    linarith only [hz,hh,congrArg (· * x.val) hab]
  have hy : h.tilt y ≠ h.tilt z := by
    intro he
    have hh : y.val = z.val := (h.tilt_spec y).symm.trans
      ((congrArg (slope w) he).trans (h.tilt_spec z))
    apply hneq
    apply mul_left_cancel₀ ha.ne'
    linarith only [hz,hh,congrArg (· * y.val) hab]
  apply lt_of_lt_of_eq (add_lt_add (mul_lt_mul_of_pos_left (h.minimizer x hx) ha)
    (mul_lt_mul_of_pos_left (h.minimizer y hy) hb))
  unfold Extremes.rate
  linarith only [congrArg (· * pressure w (h.tilt z)) hab,congrArg (· * h.tilt z) hz]

theorem Extremes.limit (h : Extremes w Q) (hw : CanFill w Q B)
    (x : Set.Ioo (0:ℝ) Q) (hn : Tendsto n l atTop)
    (hk : Tendsto (fun i => (k i:ℝ) / n i) l (𝓝 x.val)) :
    (∀ᶠ i in l, 0 < ((inventory w)^(n i)).coeff (k i)) ∧
    Tendsto (fun i => Real.log (((inventory w)^(n i)).coeff (k i)) / n i)
      l (𝓝 (h.rate x)) := by
  haveI : Nonempty α := ⟨h.lo.choose⟩
  have hs := h.bounds (h.tilt x)
  have hh := coefficient_limit hw hs.1 hs.2 hn
    (k := k) (by rwa [h.tilt_spec])
  rwa [entropy,h.tilt_spec] at hh

def poly : ℕ[X] := 1 + 40*X^4 + 93*X^5 + 38*X^6 + 2*X^7

theorem cavity_inventory : inventory Gaps.weight = poly := Gaps.inventory_filling

/-- The limit applies to every interior x and every sequence of exact
weights, without congruence restrictions. -/
theorem cavity_limit (x : Set.Ioo (0:ℝ) (7:ℕ)) (hn : Tendsto n l atTop)
    (hk : Tendsto (fun i => (k i:ℝ) / n i) l (𝓝 x.val)) :
    (∀ᶠ i in l, 0 < (poly^(n i)).coeff (k i)) ∧
    Tendsto (fun i => Real.log ((poly^(n i)).coeff (k i)) / n i)
      l (𝓝 (cavity_extremes.rate x)) := by
  have ht := cavity_extremes.limit can_fill_cavity x hn hk
  rwa [cavity_inventory] at ht

end Jammed.Population.Entropy
