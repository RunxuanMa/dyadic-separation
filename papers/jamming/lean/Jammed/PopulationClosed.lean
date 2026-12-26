import Jammed.PopulationEnds

/-! # Exact entropy on the closed population interval of the cavity -/

noncomputable section
namespace Jammed.Population.Entropy
open Filter Topology Finset Slots

def slotRate (x : ℝ) : ℝ :=
  if hx : x ∈ Set.Ioo (0:ℝ) ((7:ℕ):ℝ) then cavity_extremes.rate ⟨x,hx⟩
  else if x ≤ 0 then 0 else Real.log 2

theorem slot_zero : slotRate 0 = 0 := by simp [slotRate]
theorem slot_seven : slotRate 7 = Real.log 2 := by norm_num [slotRate]

theorem count_empty : zeros Gaps.weight = 1 := by
  simp [zeros,card_filter,-sum_boole,Fintype.sum_sum_type,Gaps.weight]

theorem count_full : zeros (reverseWeight Gaps.weight 7) = 2 := by
  simp [zeros,card_filter,-sum_boole,Fintype.sum_sum_type,reverseWeight,Gaps.weight,Gaps.card_six]

theorem slot_interior {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) ((7:ℕ):ℝ)) :
    slotRate x = cavity_extremes.rate ⟨x,hx⟩ := dif_pos hx

theorem slot_limit {ι : Type*} {l : Filter ι} {n k : ι → ℕ}
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 7) (hn : Tendsto n l atTop)
    (hk : Tendsto (fun i => (k i:ℝ) / n i) l (𝓝 x))
    (hp : ∀ᶠ i in l, k i ≤ 7*n i ∧ 0 < (poly^(n i)).coeff (k i)) :
    Tendsto (fun i => Real.log ((poly^(n i)).coeff (k i)) / n i)
      l (𝓝 (slotRate x)) := by
  rcases eq_or_lt_of_le hx.1 with rfl | h₀
  · rw [slot_zero,← cavity_inventory]
    rw [← cavity_inventory] at hp
    have h := zero_end Gaps.weight (by rw [count_empty]; decide) hn hk (hp.mono fun _ i => i.2)
    simpa only [count_empty,Nat.cast_one,Real.log_one] using h
  rcases eq_or_lt_of_le hx.2 with h | h₇
  · subst x
    rw [slot_seven,← cavity_inventory]
    rw [← cavity_inventory] at hp
    have he := high_end Gaps.weight cavity_extremes.bound
      (by rw [count_full]; decide) hn (k := k) (by norm_num; exact hk) hp
    simpa only [count_full,Nat.cast_ofNat] using he
  have hi : x ∈ Set.Ioo (0:ℝ) ((7:ℕ):ℝ) := by norm_num; exact ⟨h₀,h₇⟩
  rw [slot_interior hi]
  exact (cavity_limit ⟨x,hi⟩ hn hk).2

end Jammed.Population.Entropy
