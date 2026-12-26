import Jammed.PopulationPressure
import Mathlib.Topology.Order.IntermediateValue

/-! # Every mean in the open support interval has a unique tilt

Multiplication by (1-t)^Q at exp θ = t/(1-t) gives a polynomial on
the closed unit interval. Its endpoint signs suffice for existence.
-/

noncomputable section
namespace Jammed.Population.Entropy
open Finset

variable {α : Type*} [Fintype α] {w : α → ℕ} {Q : ℕ}

theorem Extremes.exists_slope (h : Extremes w Q) {x : ℝ} (hx : 0 < x) (hy : x < Q) :
    ∃ θ : ℝ, slope w θ = x := by
  obtain ⟨a,ha⟩ := h.lo
  obtain ⟨b,hb⟩ := h.hi
  haveI : Nonempty α := ⟨a⟩
  let f (t : ℝ) := ∑ i, ((w i:ℝ)-x)*t^(w i)*(1-t)^(Q-w i)
  have hf : Continuous f := by
    refine continuous_finset_sum _ fun i _ => ?_
    exact (continuous_const.mul (continuous_id.pow _)).mul
      ((continuous_const.sub continuous_id).pow _)
  have h₀ : f 0 < 0 := by
    apply sum_neg'
    · intro i _
      by_cases hi : w i = 0
      · simp [hi,hx.le]
      · simp [zero_pow hi]
    · exact ⟨a,mem_univ _,by simp [ha,hx]⟩
  have h₁ : 0 < f 1 := by
    apply sum_pos'
    · intro i _
      by_cases hi : w i = Q
      · simp [hi,hy.le]
      · have ht : Q-w i ≠ 0 := by have := h.bound i; omega
        simp [zero_pow ht]
    · exact ⟨b,mem_univ _,by simp [hb,hy]⟩
  obtain ⟨t,⟨ht,ht'⟩,he⟩ := intermediate_value_Ioo
    (zero_le_one : (0:ℝ) ≤ 1) hf.continuousOn (show (0:ℝ) ∈ Set.Ioo (f 0) (f 1) from ⟨h₀,h₁⟩)
  have hd := sub_pos.mpr ht'
  let θ := Real.log (t/(1-t))
  have htθ : Real.exp θ = t/(1-t) := Real.exp_log (div_pos ht hd)
  have hh (i : α) : ((w i:ℝ)-x)*t^(w i)*(1-t)^(Q-w i) =
      gibbs w θ i * ((w i:ℝ)-x) * (Real.exp (pressure w θ)*(1-t)^Q) := by
    have hp : (1-t)^Q = (1-t)^(Q-w i)*(1-t)^(w i) := by
      rw [← pow_add,Nat.sub_add_cancel (h.bound i)]
    rw [gibbs,Real.exp_sub,Real.exp_nat_mul,htθ,div_pow,hp]
    field_simp
  unfold f at he
  rw [sum_congr rfl (fun i _ => hh i),← sum_mul] at he
  have hz := (mul_eq_zero.mp he).resolve_right (by positivity)
  simp only [mul_sub,sum_sub_distrib,← sum_mul,gibbs_sum,one_mul] at hz
  exact ⟨θ,sub_eq_zero.mp hz⟩

def Extremes.orderIso (h : Extremes w Q) : ℝ ≃o Set.Ioo (0:ℝ) Q :=
  StrictMono.orderIsoOfSurjective (fun θ => ⟨slope w θ,h.bounds θ⟩)
    (fun _ _ he => h.strictMono he)
    (by
      intro x
      obtain ⟨θ,he⟩ := h.exists_slope x.property.1 x.property.2
      exact ⟨θ,Subtype.ext he⟩)

def Extremes.tilt (h : Extremes w Q) (x : Set.Ioo (0:ℝ) Q) : ℝ := h.orderIso.symm x

def Extremes.rate (h : Extremes w Q) (x : Set.Ioo (0:ℝ) Q) : ℝ :=
  pressure w (h.tilt x) - x.val * h.tilt x

theorem Extremes.tilt_spec (h : Extremes w Q) (x : Set.Ioo (0:ℝ) Q) :
    slope w (h.tilt x) = x.val :=
  congrArg Subtype.val (h.orderIso.apply_symm_apply x)

theorem Extremes.minimizer (h : Extremes w Q) (x : Set.Ioo (0:ℝ) Q)
    {η : ℝ} (hne : h.tilt x ≠ η) : h.rate x < pressure w η - x.val*η := by
  have hlt := h.tangent hne
  rw [h.tilt_spec] at hlt
  unfold Extremes.rate
  linarith only [hlt]

theorem Extremes.continuous_rate (h : Extremes w Q) : Continuous h.rate := by
  have ht : Continuous h.tilt := h.orderIso.symm.continuous
  haveI : Nonempty α := ⟨h.lo.choose⟩
  refine Continuous.sub ?_ (continuous_subtype_val.mul ht)
  refine Continuous.log (continuous_finset_sum _ fun i _ => ?_) ?_
  · exact Real.continuous_exp.comp (continuous_const.mul ht)
  · intro x
    exact (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty).ne'

end Jammed.Population.Entropy
