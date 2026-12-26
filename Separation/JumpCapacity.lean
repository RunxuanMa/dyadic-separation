import Separation.JumpCapacityBox

/-! # A common density with a boundary error for strict square packings

Copy any fixed pattern with period `1+t+1/k` in a k by k array, then count
points in cells of side `t/s`. Letting k tend to infinity compares the
capacities at two arbitrary scales without using a packing-density formula.
-/
noncomputable section
namespace Separation.Square.Jump
open Finset Filter Topology
open scoped Classical

variable {s t : ℝ} {P Q : Finset Plane}

/-- Compare the replication density of any pattern with the capacity of a
test cell at any chosen scale. -/
theorem capacity_ratio (ht : 0 < t) (hs : 0 < s) (hp : Pack t P)
    (hm : ∀ Q', Pack s Q' → Q'.card ≤ Q.card) :
    (P.card : ℝ)*t^2 ≤ (Q.card : ℝ)*s^2*(1+t)^2 := by
  have hv : Tendsto (fun k : ℕ => (s+t)/(k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun k : ℕ => (s*(1+t)+(s+t)/(k:ℝ))^2 * Q.card) atTop
      (𝓝 ((Q.card:ℝ)*s^2*(1+t)^2)) := by
    convert ((hv.const_add (s*(1+t))).pow 2).mul_const (Q.card:ℝ) using 2
    ring
  apply ge_of_tendsto hlim
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hD : 1 + t < 1+t+1/(k:ℝ) := lt_add_of_pos_right _ (by positivity)
  have h := mul_le_mul_of_nonneg_left (tile_capacity ht hs hp hm k hD) (sq_nonneg (t/(k:ℝ)))
  convert h using 1 <;> field_simp
  ring

/-- A single positive density for all largest strict packings, with a
boundary correction of order `t`. -/
theorem capacity_density :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ t : ℝ, 0 < t → ∀ P : Finset Plane, Pack t P →
      (∀ Q, Pack t Q → Q.card ≤ P.card) →
      ρ ≤ (P.card:ℝ)*t^2 ∧ (P.card:ℝ)*t^2 ≤ ρ*(1+t)^2 := by
  let A := {r : ℝ | ∃ s : ℝ, 0 < s ∧ ∃ Q : Finset Plane, Pack s Q ∧
            (∀ U, Pack s U → U.card ≤ Q.card) ∧ r = (Q.card:ℝ)*s^2}
  have h1 : (0:ℝ) < 1 := by norm_num
  have hne : A.Nonempty := by
    obtain ⟨Q,hq,hm⟩ := largest h1
    exact ⟨_,1,h1,Q,hq,hm,rfl⟩
  have hl : ∀ r ∈ A, 1/4 ≤ r := by
    rintro _ ⟨s,hs,Q,_,hm,rfl⟩
    have h0 : Pack 1 {0} := by simp [Pack, Inside]
    have h := capacity_ratio h1 hs h0 hm
    simp only [card_singleton, Nat.cast_one] at h
    linarith only [h]
  refine ⟨sInf A, lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) (le_csInf hne hl), ?_⟩
  intro t ht P hp hm
  refine ⟨csInf_le (show BddBelow A from ⟨1/4, hl⟩) ⟨t,ht,P,hp,hm,rfl⟩, ?_⟩
  rw [← div_le_iff₀ (by positivity : 0 < (1+t)^2)]
  apply le_csInf hne
  rintro _ ⟨s,hs,Q,_,hu,rfl⟩
  exact (div_le_iff₀ (by positivity)).mpr (capacity_ratio ht hs hp hu)

end Separation.Square.Jump
