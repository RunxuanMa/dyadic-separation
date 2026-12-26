import Separation.JumpTiltBend
import Separation.JumpExposedBudget
import Separation.JumpSubsequence

/-! # Distribution of supporting turns on one fixed dense band

The support test is made over the *same* closed band for all the
subintervals. This discards turns hidden below the upper concave envelope.
-/
noncomputable section
namespace Separation.Square.Jump
open JumpMesh Filter Set Topology
open scoped Classical

def supportZone (ρ : ℝ) (n : ℕ) (a b u v : ℝ) :=
  exposedWindow n (a*step ρ n) (b*step ρ n) (spacingWindow ρ n u v)

structure SupportBand (ρ a b c B d : ℝ) : Prop where
  start : 0 < a
  length : a < b
  stop : b < 1
  rate : 0 < c
  threshold : 0 < B
  angle : 0 < d
  large : ∀ᶠ n : ℕ in atTop, ∀ u v : ℝ, a ≤ u → u < v → v ≤ b →
    let Z := supportZone ρ n a b u v
    c*(v-u)*root n ≤ 1 + ((eventsOn n Z).card:ℝ) + turnCost n Z B ∧
    ∀ t ∈ eventsOn n Z, Rich n t d

theorem support_band_exists {ρ : ℝ} (hd : Density ρ) :
    ∃ a b c B d : ℝ, SupportBand ρ a b c B d := by
  obtain ⟨a,b,κ,C,hhalf,hab,hb,hκ,hC,he⟩ := curve_exists hd
  have ha : 0 < a := by linarith
  obtain ⟨d,hd₀,hdir⟩ := band_directions hd (ha.trans hab) hb
  have hρ := hd.1
  let M := Real.sqrt (8*(3*C)/κ)
  have hM : 0 < M := by unfold M; positivity
  have hM' : 8*(3*C) ≤ κ*M^2 := by
    unfold M
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hκ.ne']
  refine ⟨a,b,1/(2*M),κ*M/(4*Real.sqrt ρ),d,ha,hab,hb,by positivity,by positivity,hd₀,?_⟩
  filter_upwards [he,eventually_ge_atTop 2,hdir] with n h hn hdirs
  intro u v hu huv hv Z
  have hn' : 0 < n := by omega
  have hr : 0 < root n := by unfold root; positivity
  have hd' := step_pos hρ hn'
  constructor
  · let y := (v-u)/(2*(M/root n))
    let k := ⌊y⌋₊
    have ht : (k:ℝ) ≤ y := Nat.floor_le (by unfold y;have := sub_pos.mpr huv;positivity)
    obtain ⟨x,hx,hs⟩ := loss_windows hd' (by positivity : 0 < M/root n)
      (a := u) (b := v) ht
    have hW (i : Fin k) :
        Ioo ((x i-M/root n)*step ρ n) ((x i+M/root n)*step ρ n) ⊆ spacingWindow ρ n u v :=
      Ioo_subset_Ioo (mul_le_mul_of_nonneg_right (hx i).1 hd'.le)
        (mul_le_mul_of_nonneg_right (hx i).2 hd'.le)
    let D := κ*M/(4*Real.sqrt ρ)*(n:ℝ)^2*root n
    have hD : 0 < D := by unfold D; positivity
    have budget := exposed_local_budget (n := n) (A := a*step ρ n) (D := b*step ρ n)
      hD hs hW fun i hj hnv =>
      local_cost hn' hρ hM hM' (h.barrier hn hd' ha
        (density_room hd hn' (ha.trans hab) hb) hκ hC (by positivity)
        (hu.trans (hx i).1) ((hx i).2.trans hv) hj hnv)
    have hlow : y < (k:ℝ)+1 := Nat.lt_floor_add_one _
    have heq : 1/(2*M)*(v-u)*root n = y := by unfold y;field_simp
    change (k:ℝ) ≤ ((eventsOn n Z).card:ℝ) + ((verticalsOn n Z).card:ℝ) +
      cappedLoss n Z D at budget
    change _ ≤ _ + ((verticalsOn n Z).card + cappedLoss n Z D)
    linarith only [heq,hlow,budget]
  · intro t ht
    obtain ⟨ht',hw⟩ := Finset.mem_filter.mp ht
    exact hdirs t (le_trans hw.1.2.le (mul_le_mul_of_nonneg_right hv hd'.le))
      ((Set.Finite.mem_toFinset (event_finite n)).mp ht')

lemma filter_subset_of_set {X Y : Set ℝ} (h : X ⊆ Y) (S : Finset ℝ) :
    S.filter (· ∈ X) ⊆ S.filter (· ∈ Y) := by
  intro t ht
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨hm,h he⟩

lemma turnCost_mono {n : ℕ} {X Y : Set ℝ} {B : ℝ}
    (hB : 0 < B) (h : X ⊆ Y) : turnCost n X B ≤ turnCost n Y B := by
  apply add_le_add
  · exact Nat.cast_le.mpr (Finset.card_le_card (filter_subset_of_set h _))
  unfold cappedLoss
  apply Finset.sum_le_sum_of_subset_of_nonneg (filter_subset_of_set h _)
  intro t ht _
  have hp := rate_gap_pos (Finset.mem_filter.mp ht).1
  unfold root
  exact le_min zero_le_one (div_nonneg hp.le (by positivity))

variable {ρ a b c B d u v : ℝ}

theorem SupportBand.toBand (h : SupportBand ρ a b c B d) (hd : Density ρ) :
    ∃ d' : ℝ, Band ρ a b c B d' := by
  obtain ⟨d',hd',he⟩ := band_directions hd (h.start.trans h.length) h.stop
  refine ⟨d',h.start,h.length,h.stop,h.rate,h.threshold,hd',?_⟩
  filter_upwards [h.large,he,eventually_gt_atTop 0] with n hn hh hp
  intro u v hu huv hv W
  have hsub : supportZone ρ n a b u v ⊆ W := fun _ ht => ht.1
  constructor
  · refine (hn u v hu huv hv).1.trans (add_le_add (add_le_add le_rfl ?_)
      (turnCost_mono h.threshold hsub))
    exact Nat.cast_le.mpr (Finset.card_le_card (filter_subset_of_set hsub _))
  intro t ht
  obtain ⟨ht',hw⟩ := Finset.mem_filter.mp ht
  exact hh t (le_trans hw.2.le (mul_le_mul_of_nonneg_right hv (step_pos hd.1 hp).le))
    ((Set.Finite.mem_toFinset (event_finite n)).mp ht')

end Separation.Square.Jump
