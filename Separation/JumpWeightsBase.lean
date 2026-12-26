import Separation.JumpEnergyBase

/-! # The maximum distance energy with finite site capacities

A distribution of mass a may use at most p i of each site i. The energy is
the ordered pair sum. In this finite-dimensional problem the optimum is
attained by compactness. The algebraic identities also apply to signed weights.
-/
noncomputable section
namespace Separation.Square.JumpWeights
open JumpEnergy Set Finset
variable {ι : Type*} [Fintype ι]

def potential (X : ι → Plane) (w : ι → ℝ) (i : ι) : ℝ := ∑ j, w j * ‖X i - X j‖

def feasible (p : ι → ℝ) (a : ℝ) : Set (ι → ℝ) :=
  {w | w ∈ Set.Icc 0 p ∧ ∑ i, w i = a}

def optimum (X : ι → Plane) (p : ι → ℝ) (a : ℝ) : ℝ :=
  sSup (energy X '' feasible p a)

variable {X : ι → Plane} {p w v : ι → ℝ} {a b r s : ℝ}

lemma compact (p : ι → ℝ) (a : ℝ) : IsCompact (feasible p a) := by
  have hc : Continuous (fun w : ι → ℝ => ∑ i, w i) := by fun_prop
  exact isCompact_Icc.inter_right (isClosed_eq hc continuous_const)

lemma nonempty (hp : 0 ≤ p) (hs : ∑ i, p i = 1) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    (feasible p a).Nonempty := by
  refine ⟨fun i => a*p i,⟨fun i => mul_nonneg ha.1 (hp i),fun i => ?_⟩,?_⟩
  · exact mul_le_of_le_one_left (hp i) ha.2
  rw [← mul_sum,hs,mul_one]

lemma exists_optimizer (X : ι → Plane) (hp : 0 ≤ p) (hs : ∑ i, p i = 1)
    (ha : a ∈ Set.Icc (0:ℝ) 1) :
    ∃ w ∈ feasible p a, energy X w = optimum X p a ∧
      ∀ v ∈ feasible p a, energy X v ≤ energy X w := by
  have hc : Continuous (energy X) := by unfold energy; fun_prop
  obtain ⟨w,hw,hm⟩ := (compact p a).exists_isMaxOn (nonempty hp hs ha) hc.continuousOn
  have hu : IsGreatest (energy X '' feasible p a) (energy X w) := by
    refine ⟨⟨w,hw,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hm hy
  exact ⟨w,hw,hu.csSup_eq.symm,fun _ hv => hm hv⟩

lemma le_optimum (X : ι → Plane) (hw : w ∈ feasible p a) :
    energy X w ≤ optimum X p a := by
  have hc : Continuous (energy X) := by unfold energy; fun_prop
  exact le_csSup ((compact p a).image hc).bddAbove (mem_image_of_mem _ hw)

lemma full (X : ι → Plane) (hp : 0 ≤ p) (hs : ∑ i, p i = 1) :
    optimum X p 1 = energy X p := by
  obtain ⟨w,hw,he,_⟩ := exists_optimizer X hp hs (Set.right_mem_Icc.mpr zero_le_one)
  have hw' : w = p := funext fun i =>
    (sum_eq_sum_iff_of_le (s := univ) (f := w) (g := p) (fun j _ => hw.1.2 j)).mp
      (hw.2.trans hs.symm) i (mem_univ i)
  rw [← he,hw']

lemma convex_mix (hw : w ∈ feasible p a) (hv : v ∈ feasible p b)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (he : r+s = 1) :
    (fun i => r*w i + s*v i) ∈ feasible p (r*a+s*b) := by
  refine ⟨⟨fun i => add_nonneg (mul_nonneg hr (hw.1.1 i)) (mul_nonneg hs (hv.1.1 i)),
    fun i => ?_⟩,?_⟩
  · change r*w i + s*v i ≤ p i
    exact (add_le_add (mul_le_mul_of_nonneg_left (hw.1.2 i) hr)
      (mul_le_mul_of_nonneg_left (hv.1.2 i) hs)).trans_eq
      (by rw [← add_mul,he,one_mul])
  rw [sum_add_distrib,← mul_sum,← mul_sum,hw.2,hv.2]

lemma energy_mix (X : ι → Plane) (w v : ι → ℝ) (he : r+s = 1) :
    energy X (fun i => r*w i + s*v i) =
      r*energy X w + s*energy X v - r*s*energy X (w-v) := by
  simp only [energy,Pi.sub_apply,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  linear_combination (r*w i*w j+s*v i*v j)*‖X i-X j‖ * he

lemma energy_potential (X : ι → Plane) (w : ι → ℝ) :
    energy X w = ∑ i, w i * potential X w i := by
  simp only [energy,potential,mul_sum,mul_assoc]

lemma energy_add (X : ι → Plane) (w v : ι → ℝ) :
    energy X (w+v) = energy X w + 2*(∑ i, v i * potential X w i) + energy X v := by
  have hsym : ∑ i, ∑ j, w i * v j * ‖X i-X j‖ = ∑ i, v i * potential X w i := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [potential,mul_sum]
    exact sum_congr rfl fun i _ => by rw [norm_sub_rev (X i)];ring
  rw [two_mul,← hsym]
  conv_rhs => lhs; rhs; rhs; rw [hsym]
  simp only [energy,potential,Pi.add_apply,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

end Separation.Square.JumpWeights
