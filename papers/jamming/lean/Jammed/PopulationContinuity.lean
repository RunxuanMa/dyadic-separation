import Jammed.PopulationClosed

/-! # The closed entropy curve of the cavity

The zero-weight count supplies a lower bound for the partition function.
The reversed weights supply its second supporting line. At either end the
lower chord and a fixed tilt together give a continuity estimate.
-/

noncomputable section
namespace Jammed.Population.Entropy
open Filter Topology Finset

variable {α : Type*} [Fintype α] (w : α → ℕ)

theorem zeros_le (hw : 0 < zeros w) (θ : ℝ) :
    Real.log (zeros w) ≤ pressure w θ := by
  apply Real.log_le_log (by exact_mod_cast hw)
  let S := univ.filter (fun i => w i = 0)
  calc
    (zeros w:ℝ) = ∑ _ ∈ S, (1:ℝ) := by simp [S,zeros]
    _ = ∑ i ∈ S, Real.exp ((w i:ℝ)*θ) := by
      apply sum_congr rfl
      intro i hi
      have hh : w i = 0 := (mem_filter.mp hi).2
      simp [hh]
    _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le

theorem reverse_pressure [Nonempty α] {Q : ℕ} (hw : ∀ i, w i ≤ Q) (θ : ℝ) :
    pressure w θ = (Q:ℝ)*θ + pressure (reverseWeight w Q) (-θ) := by
  have hsum (u : α → ℕ) (t : ℝ) :
      0 < ∑ i, Real.exp ((u i:ℝ)*t) := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  apply Real.exp_injective
  rw [pressure,Real.exp_log (hsum _ _),Real.exp_add,pressure,Real.exp_log (hsum _ _),mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [← Real.exp_add,reverseWeight,Nat.cast_sub (hw i)]
  congr 1
  ring

theorem pressure_lines (θ : ℝ) :
    0 ≤ pressure Gaps.weight θ ∧ 7*θ+Real.log 2 ≤ pressure Gaps.weight θ := by
  have h₁ := zeros_le Gaps.weight (by rw [count_empty]; decide) θ
  have h₂ := zeros_le (reverseWeight Gaps.weight 7) (by rw [count_full]; decide) (-θ)
  rw [count_empty,Nat.cast_one,Real.log_one] at h₁
  rw [count_full,Nat.cast_ofNat] at h₂
  refine ⟨h₁,?_⟩
  rw [reverse_pressure Gaps.weight cavity_extremes.bound θ,Nat.cast_ofNat]
  linarith only [h₂]

theorem slot_bounds {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 7) (θ : ℝ) :
    x/7*Real.log 2 ≤ slotRate x ∧ slotRate x ≤ pressure Gaps.weight θ - x*θ := by
  obtain ⟨h₁,h₂⟩ := pressure_lines θ
  rcases eq_or_lt_of_le hx.1 with h | h₀
  · subst x
    rw [slot_zero]
    constructor <;> linarith only [h₁]
  rcases eq_or_lt_of_le hx.2 with h | h₇
  · subst x
    rw [slot_seven]
    constructor <;> linarith only [h₂]
  have hi : x ∈ Set.Ioo (0:ℝ) ((7:ℕ):ℝ) := by norm_num; exact ⟨h₀,h₇⟩
  let u : Set.Ioo (0:ℝ) ((7:ℕ):ℝ) := ⟨x,hi⟩
  let η := cavity_extremes.tilt u
  rw [slot_interior hi]
  constructor
  · obtain ⟨h₃,h₄⟩ := pressure_lines η
    change x/7*Real.log 2 ≤ pressure Gaps.weight η - x*η
    linarith only [mul_nonneg (sub_nonneg.mpr h₇.le) h₃,
      mul_le_mul_of_nonneg_left h₄ h₀.le]
  · by_cases he : η = θ
    · subst θ
      exact le_rfl
    · exact (cavity_extremes.minimizer u he).le

private theorem end_continuity {x : ℝ} (he : slotRate x = x/7*Real.log 2)
    (ha : ∀ a, slotRate x < a → ∃ θ, pressure Gaps.weight θ - x*θ < a) :
    ContinuousWithinAt slotRate (Set.Icc (0:ℝ) 7) x := by
  apply tendsto_order.mpr
  constructor
  · intro a h
    rw [he] at h
    have hc : Continuous (fun y : ℝ => y/7*Real.log 2) :=
      (continuous_id.div_const _).mul continuous_const
    have ht := ((hc.tendsto x).mono_left
      (nhdsWithin_le_nhds (s := Set.Icc (0:ℝ) 7)))
    filter_upwards [self_mem_nhdsWithin,tendsto_const_nhds.eventually_lt ht h] with y hy hy'
    exact hy'.trans_le (slot_bounds hy 0).1
  · intro a h
    obtain ⟨θ,hθ⟩ := ha _ h
    have hc : Continuous (fun y : ℝ => pressure Gaps.weight θ-y*θ) :=
      continuous_const.sub (continuous_id.mul continuous_const)
    have ht := ((hc.tendsto x).mono_left
      (nhdsWithin_le_nhds (s := Set.Icc (0:ℝ) 7)))
    filter_upwards [self_mem_nhdsWithin,ht.eventually_lt tendsto_const_nhds hθ] with y hy hy'
    exact (slot_bounds hy θ).2.trans_lt hy'

theorem continuous_slot : ContinuousOn slotRate (Set.Icc (0:ℝ) 7) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with h | h₀
  · subst x
    apply end_continuity (by simp [slot_zero])
    intro a ha
    rw [slot_zero] at ha
    have ht := pressure_bot Gaps.weight (by rw [count_empty]; decide)
    rw [count_empty,Nat.cast_one,Real.log_one] at ht
    obtain ⟨θ,hθ⟩ := (ht.eventually_lt tendsto_const_nhds ha).exists
    exact ⟨θ,by simpa using hθ⟩
  rcases eq_or_lt_of_le hx.2 with h | h₇
  · subst x
    apply end_continuity (by rw [slot_seven];ring)
    intro a ha
    rw [slot_seven] at ha
    have ht := pressure_bot (reverseWeight Gaps.weight 7) (by rw [count_full]; decide)
    rw [count_full,Nat.cast_ofNat] at ht
    obtain ⟨θ,hθ⟩ := (ht.eventually_lt tendsto_const_nhds ha).exists
    refine ⟨-θ,?_⟩
    rw [reverse_pressure Gaps.weight cavity_extremes.bound,Nat.cast_ofNat,neg_neg]
    linarith only [hθ]
  have hi : x ∈ Set.Ioo (0:ℝ) ((7:ℕ):ℝ) := by norm_num; exact ⟨h₀,h₇⟩
  have hc : ContinuousOn slotRate (Set.Ioo (0:ℝ) ((7:ℕ):ℝ)) := by
    rw [continuousOn_iff_continuous_restrict,show
      (Set.Ioo (0:ℝ) ((7:ℕ):ℝ)).restrict slotRate = cavity_extremes.rate
        from funext fun x => slot_interior x.property]
    exact cavity_extremes.continuous_rate
  exact (hc.continuousAt (isOpen_Ioo.mem_nhds hi)).continuousWithinAt

end Jammed.Population.Entropy
