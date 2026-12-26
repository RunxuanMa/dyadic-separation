import Separation.JumpWeightsLocal

/-! # Shape of the weighted optimal value near full capacity -/
noncomputable section
namespace Separation.Square.JumpWeights
open JumpEnergy Set
variable {ι : Type*} [Fintype ι] {X : ι → Plane} {p : ι → ℝ}
    {a₀ R D U : ℝ} {o : Plane} {A : Finset ι}

/-- The optimizer on every dense mass is full outside the small ball. -/
private lemma dense (hp : 0 ≤ p) (hs : ∑ i, p i = 1) (hX : ∀ i, Inside (X i))
    (h₀ : 0 ≤ a₀) (hA : 1-a₀ < ∑ i ∈ A, p i)
    (hgap : ∀ i, R < ‖X i-o‖ → ∀ j ∈ A, potential X p j + 2*(1-a₀) ≤ potential X p i)
    {a : ℝ} (ha : a ∈ Ioc a₀ 1) :
    ∃ w ∈ feasible p a, energy X w = optimum X p a ∧
      ∀ i, R < ‖X i-o‖ → w i = p i := by
  obtain ⟨w,hw,he,hm⟩ := exists_optimizer X hp hs ⟨h₀.trans ha.1.le,ha.2⟩
  exact ⟨w,hw,he,confined hs hX hA hgap ha.1 hw hm⟩

/-- Use a signed energy estimate on differences of maximizers. -/
theorem adjusted_concave (hp : 0 ≤ p) (hs : ∑ i, p i = 1) (hX : ∀ i, Inside (X i))
    (h₀ : 0 ≤ a₀) (hA : 1-a₀ < ∑ i ∈ A, p i)
    (hgap : ∀ i, R < ‖X i-o‖ → ∀ j ∈ A, potential X p j + 2*(1-a₀) ≤ potential X p i)
    (hloc : ∀ v : ι → ℝ, (∀ i, v i ≠ 0 → ‖X i-o‖ ≤ R) →
      energy X v ≤ 2*R*(∑ i, v i)^2) :
    ConcaveOn ℝ (Ioc a₀ 1) (fun a => optimum X p a - 2*R*a^2) := by
  refine ⟨convex_Ioc _ _,?_⟩
  intro a ha b hb r s hr hs' he
  obtain ⟨w,hw,hw',hw''⟩ := dense hp hs hX h₀ hA hgap ha
  obtain ⟨v,hv,hv',hv''⟩ := dense hp hs hX h₀ hA hgap hb
  have h := hloc (w-v) (fun i hi => le_of_not_gt fun h =>
    hi (by rw [Pi.sub_apply,hw'' _ h,hv'' _ h,sub_self]))
  simp only [Pi.sub_apply,Finset.sum_sub_distrib,hw.2,hv.2] at h
  have hu := le_optimum X (convex_mix hw hv hr hs' he)
  rw [energy_mix X w v he,hw',hv'] at hu
  simp only [smul_eq_mul]
  have hsq : (r*a+s*b)^2 = r*a^2 + s*b^2 - r*s*(a-b)^2 := by
    linear_combination (r*a^2+s*b^2)*he
  rw [hsq]
  linarith only [hu,mul_le_mul_of_nonneg_left h (mul_nonneg hr hs')]

/-- Full capacity has a supporting quadratic with slope twice the minimum
full-site potential. -/
theorem endpoint (hp : 0 ≤ p) (hs : ∑ i, p i = 1) (hX : ∀ i, Inside (X i))
    (h₀ : 0 ≤ a₀) (hA : 1-a₀ < ∑ i ∈ A, p i)
    (hgap : ∀ i, R < ‖X i-o‖ → ∀ j ∈ A, potential X p j + 2*(1-a₀) ≤ potential X p i)
    (hU : ∀ i, U ≤ potential X p i)
    (hloc : ∀ v : ι → ℝ, (∀ i, v i ≠ 0 → ‖X i-o‖ ≤ R) →
      energy X v ≤ 2*R*(∑ i, v i)^2) :
    ∀ a ∈ Ioo a₀ 1, optimum X p a ≤ optimum X p 1 - 2*U*(1-a) + 2*R*(1-a)^2 := by
  intro a ha
  obtain ⟨w,hw,hw',hw''⟩ := dense hp hs hX h₀ hA hgap (show a ∈ Ioc a₀ 1 from ⟨ha.1,ha.2.le⟩)
  have h := hloc (w-p) (fun i hi => le_of_not_gt fun h =>
    hi (by rw [Pi.sub_apply,hw'' _ h,sub_self]))
  simp only [Pi.sub_apply,Finset.sum_sub_distrib,hw.2,hs] at h
  have hmix := energy_add X p (w-p)
  rw [add_sub_cancel,hw'] at hmix
  have hle : ∑ i, (w-p) i * potential X p i ≤ (a-1)*U := by
    calc
      _ ≤ ∑ i, (w i-p i)*U := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonpos_left (hU i) (sub_nonpos.mpr (hw.1.2 i))
      _ = _ := by rw [← Finset.sum_mul,Finset.sum_sub_distrib,hw.2,hs]
  rw [full X hp hs]
  linarith only [hmix,hle,h]

end Separation.Square.JumpWeights
