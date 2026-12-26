import Separation.JumpBand
import Separation.JumpBalance
import Separation.JumpLocalBudget

/-! # Localized counting with a cap on each finite slope loss

All intervals of a fixed band, even those depending on n, share the
same constants. Only turns in the chosen interval contribute. A single
finite turn is counted at most once, however large the change of slope.
-/
noncomputable section
namespace Separation.Square.Jump
open JumpMesh Filter Set Topology
open scoped Classical

def turnCost (n : ℕ) (W : Set ℝ) (B : ℝ) :=
  ((verticalsOn n W).card:ℝ) + cappedLoss n W (B*(n:ℝ)^2*root n)

lemma event_count_le (n : ℕ) (W : Set ℝ) : (eventsOn n W).card ≤ J n := by
  rw [J,ncard_eq_toFinset_card _ (event_finite n)]
  exact Finset.card_filter_le _ _

lemma turnCost_le {B : ℝ} {n : ℕ} (hn : 0 < n) (hB : 0 < B) (W : Set ℝ) :
    turnCost n W B ≤ (V n:ℝ)+L n/(B*(n:ℝ)^2*root n) := by
  have hr : 0 < root n := by unfold root; positivity
  apply add_le_add _ (cappedLoss_le n W (by positivity))
  have hv : (verticalsOn n W).card ≤ V n := by
    rw [V,ncard_eq_toFinset_card _ (vertical_finite n)]
    exact Finset.card_filter_le _ _
  exact_mod_cast hv

/-- Joint local estimate with a necessary geometric condition on each jump. -/
structure Band (ρ a b c B d : ℝ) : Prop where
  start : 0 < a
  length : a < b
  stop : b < 1
  rate : 0 < c
  threshold : 0 < B
  angle : 0 < d
  large : ∀ᶠ n : ℕ in atTop, ∀ u v : ℝ, a ≤ u → u < v → v ≤ b →
    let W := spacingWindow ρ n u v
    c*(v-u)*root n ≤ 1 + ((eventsOn n W).card:ℝ) + turnCost n W B ∧
    ∀ t ∈ eventsOn n W, Rich n t d

theorem band_exists {ρ : ℝ} (hd : Density ρ) :
    ∃ a b c B d : ℝ, Band ρ a b c B d := by
  obtain ⟨a,κ,C,ha₀,ha,hκ,hC,he⟩ := loss_barrier hd
  obtain ⟨b,hab,hb⟩ := exists_between ha
  obtain ⟨d,hd₀,hdir⟩ := band_directions hd (ha₀.trans hab) hb
  have hρ := hd.1
  let M := Real.sqrt (8*C/κ)
  have hM : 0 < M := by unfold M; positivity
  have hM' : 8*C ≤ κ*M^2 := by
    unfold M
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hκ.ne']
  refine ⟨a,b,1/(2*M),κ*M/(4*Real.sqrt ρ),d,ha₀,hab,hb,by positivity,by positivity,hd₀,?_⟩
  filter_upwards [he,eventually_gt_atTop 0,hdir] with n h hn hdirs
  intro u v hu huv hv W
  have hr : 0 < root n := by unfold root; positivity
  have hd' := step_pos hρ hn
  constructor
  · let y := (v-u)/(2*(M/root n))
    let k := ⌊y⌋₊
    have ht : (k:ℝ) ≤ y := Nat.floor_le (by unfold y;have := sub_pos.mpr huv;positivity)
    obtain ⟨x,hx,hs⟩ := loss_windows hd' (by positivity : 0 < M/root n)
      (a := u) (b := v) ht
    have hW (i : Fin k) :
        Ioo ((x i-M/root n)*step ρ n) ((x i+M/root n)*step ρ n) ⊆ W :=
      Ioo_subset_Ioo (mul_le_mul_of_nonneg_right (hx i).1 hd'.le)
        (mul_le_mul_of_nonneg_right (hx i).2 hd'.le)
    let D := κ*M/(4*Real.sqrt ρ)*(n:ℝ)^2*root n
    have hD : 0 < D := by unfold D; positivity
    have budget := local_budget (n := n) hD hs hW fun i hj hnv =>
      local_cost hn hρ hM hM' (h (x i) (M/root n) (by positivity)
        (hu.trans (hx i).1) (((hx i).2.trans hv).trans_lt hb) hj hnv)
    have hlow : y < (k:ℝ)+1 := Nat.lt_floor_add_one _
    have heq : 1/(2*M)*(v-u)*root n = y := by unfold y;field_simp
    change _ ≤ _ + ((verticalsOn n W).card + cappedLoss n W D)
    linarith only [heq,hlow,budget]
  · intro t ht
    obtain ⟨ht',hw⟩ := Finset.mem_filter.mp ht
    exact hdirs t (le_trans hw.2.le (mul_le_mul_of_nonneg_right hv hd'.le))
      ((Set.Finite.mem_toFinset (event_finite n)).mp ht')

/-- If J is bounded, continuous turns have a lower density on every
interval of length at least a constant times n^(-1/4). -/
theorem Band.bounded_forces_turns {ρ a b c B d : ℝ} (h : Band ρ a b c B d)
    {M : ℕ} (hJ : ∀ n, J n ≤ M) :
    ∀ᶠ n : ℕ in atTop, ∀ u v : ℝ, a ≤ u → u < v → v ≤ b →
      2*((M:ℝ)+1) ≤ c*(v-u)*root n →
      c/2*(v-u)*root n ≤ turnCost n (spacingWindow ρ n u v) B := by
  filter_upwards [h.large] with n h'
  intro u v hu huv hv hl
  have he : ((eventsOn n (spacingWindow ρ n u v)).card:ℝ) ≤ M := by
    exact_mod_cast (event_count_le n _).trans (hJ n)
  linarith only [(h' u v hu huv hv).1,he,hl]

end Separation.Square.Jump
