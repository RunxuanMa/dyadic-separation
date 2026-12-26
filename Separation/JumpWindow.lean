import Separation.JumpSize
import Separation.JumpCorner

/-! # Global jumps, their scale and their total contribution -/
noncomputable section
namespace Separation.Square.Jump
open Geometry Distance Finset Filter Topology

/-- Interior downward jumps of the optimal value, not just lost components. -/
def Event (n : ℕ) (t : ℝ) := 0 < t ∧ Room n t ∧ 0 < drop n t

def meanLoss (n : ℕ) (t : ℝ) := 2 * drop n t / ((n:ℝ)*(n-1:ℝ))

variable {n : ℕ} {t : ℝ}
theorem window (hn : 2 ≤ n) (hj : Event n t) :
    1/100 < t * Real.sqrt n ∧ t * Real.sqrt n ≤ 2+t ∧ t ≤ 2 := by
  obtain ⟨ht,hr,hpos⟩ := hj
  have hlo : 1/100 < t * Real.sqrt n := by
    by_contra! hb
    have hu : Tendsto (fun h : ℝ => t+h) (𝓝[>] 0) (𝓝 t) := by
      simpa using (show Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).const_add t
    have h := tendsto_nhds_unique ((jumpCorner_continuous hn ht hb).tendsto.comp hu)
      (right_limit hn ht hr)
    exact hpos.ne' (sub_eq_zero.mpr h)
  obtain ⟨s,hs,x,hx⟩ := hr
  have hbox (i) : Inside (x i) := inside_iff.mpr (hx.2 i)
  have hd (i j) (h : i ≠ j) : t ≤ ‖x i-x j‖ := by
    nlinarith [hx.1 _ _ h,norm_nonneg (x i-x j)]
  haveI : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hn)
  obtain ⟨i,j,hij⟩ := exists_pair_ne (Fin n)
  exact ⟨hlo,by simpa using upper_scale ht hbox hd,
    (hd i j hij).trans (diameter (hbox i) (hbox j))⟩

theorem uniform (hn : 2 ≤ n) (hj : Event n t) :
    0 < meanLoss n t ∧ meanLoss n t * Real.sqrt n ≤ 96 := by
  obtain ⟨_,h₁,h₂⟩ := window hn hj
  have nn : (2:ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 < (n:ℝ)-1 := by linarith
  have hp := hj.2.2
  constructor
  · unfold meanLoss;positivity
  have h : meanLoss n t ≤ 24*t := (mean_drop hn hj.1 hj.2.1).2
  linarith [mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg n)]

/-- Uniform over any choice of interior jumps as the population grows. -/
theorem vanishing {u : ℕ → ℕ} {s : ℕ → ℝ} (hu : Tendsto u atTop atTop)
    (he : ∀ᶠ j in atTop, Event (u j) (s j)) :
    Tendsto (fun j => meanLoss (u j) (s j)) atTop (𝓝 0) := by
  have hs : Tendsto (fun j => Real.sqrt (u j)) atTop atTop :=
    tendsto_atTop.mpr fun b => by
      have hf : Tendsto (fun j => (u j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hu
      filter_upwards [hf.eventually (eventually_ge_atTop (b^2))] with j hj
      exact Real.le_sqrt_of_sq_le hj
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop hs (a := (96:ℝ))) ?_ ?_
  · filter_upwards [hu.eventually (eventually_ge_atTop 2),he] with j hj e
    exact (uniform hj e).1.le
  filter_upwards [hu.eventually (eventually_ge_atTop 2),he] with j hj e
  have h : 0 < u j := by omega
  exact (le_div_iff₀ (by positivity : 0 < Real.sqrt (u j))).mpr (uniform hj e).2

/-- A quantitative sufficient test for many genuine jumps. An independent
lower bound on total atomic loss would turn this into a counting theorem. -/
theorem total (hn : 2 ≤ n) (S : Finset ℝ) (hS : ∀ t ∈ S, Event n t) :
    (∑ t ∈ S, meanLoss n t) * Real.sqrt n ≤ 96 * (S.card:ℝ) := by
  rw [sum_mul]
  have h := sum_le_sum (s := S) (fun t ht => (uniform hn (hS t ht)).2)
  simpa [mul_comm] using h

end Separation.Square.Jump
