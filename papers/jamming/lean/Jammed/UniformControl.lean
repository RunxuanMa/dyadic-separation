import Jammed.UniformLimit

/-! # A single positive strip allowance over the target interval -/

noncomputable section
namespace Jammed.Plane.Uniform
open Filter Topology Refinement Jammed.Population

/-- If every sufficiently thin array failed somewhere, choose a failure
with relative width at most 1/(j+1) and at least j+1 disks for each j.
The width coordinates have a convergent subsequence in the same interval. -/
theorem control {u v c : ℝ} (hu : 0 < u)
    (hc : ∀ t ∈ Set.Icc u v, profile kappa t ∈ Set.Ioo lower upper ∧
      c < value (profile kappa t)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ m p : ℕ, Enough n m p →
      (p:ℝ) ≤ δ*Real.sqrt n → chart n m p ∈ Set.Icc u v →
      Real.exp (c*n) ≤ count n m p := by
  by_contra h
  have bad (j : ℕ) : ∃ n m p : ℕ, j+1 ≤ n ∧ Enough n m p ∧
      (p:ℝ) ≤ (1/((j+1:ℕ):ℝ))*Real.sqrt n ∧ chart n m p ∈ Set.Icc u v ∧
      count n m p < Real.exp (c*n) := by
    by_contra hn
    apply h
    refine ⟨1/((j+1:ℕ):ℝ),by positivity,eventually_atTop.mpr ⟨j+1,?_⟩⟩
    intro n hn' m p he hp ht
    exact le_of_not_gt (fun hlt => hn ⟨n,m,p,hn',he,hp,ht,hlt⟩)
  obtain ⟨n,h₁⟩ := Classical.axiomOfChoice bad
  obtain ⟨m,h₂⟩ := Classical.axiomOfChoice h₁
  obtain ⟨p,h₃⟩ := Classical.axiomOfChoice h₂
  have hn : Tendsto n atTop atTop :=
    tendsto_atTop_mono' atTop (Eventually.of_forall fun i =>
      (Nat.le_succ i).trans (h₃ i).1) tendsto_id
  have hd : Tendsto (fun i : ℕ => ((i+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono' atTop
      (Eventually.of_forall fun i => Nat.le_succ i) tendsto_id)
  have hp : Tendsto (fun i => (p i:ℝ) / Real.sqrt (n i)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
      (tendsto_const_nhds.div_atTop (a := 1) hd)
    refine Eventually.of_forall fun i => ?_
    have hpos : 0 < n i := (Nat.succ_pos _).trans_le (h₃ i).1
    exact (div_le_iff₀ (by positivity : 0 < Real.sqrt (n i))).mpr (h₃ i).2.2.1
  obtain ⟨t,ht,σ,hσ,ht'⟩ := isCompact_Icc.tendsto_subseq
    (x := fun i => chart (n i) (m i) (p i)) (fun i => (h₃ i).2.2.2.1)
  have hs : Scaling (n ∘ σ) (m ∘ σ) (p ∘ σ) t :=
    ⟨hn.comp hσ.tendsto_atTop,hp.comp hσ.tendsto_atTop,ht',
      fun i => (h₃ (σ i)).2.1,hu.trans_le ht.1⟩
  obtain ⟨i,hi⟩ := (hs.exponential (hc t ht).1 (hc t ht).2).exists
  exact not_lt_of_ge hi (h₃ (σ i)).2.2.2.2

end Jammed.Plane.Uniform
