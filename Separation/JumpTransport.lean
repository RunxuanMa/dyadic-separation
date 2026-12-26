import Separation.JumpWeightsBase

/-! # Transport of capacity-constrained distance energies
Finite couplings need not be supported on distinct points. A transport
cost on the *full* site capacities bounds the cost at every occupancy.
-/
noncomputable section
namespace Separation.Square.JumpWeights
open JumpEnergy Finset
open scoped Classical

variable {ι ν τ : Type} [Fintype ι] [Fintype ν] [Fintype τ]

def Marginal (m : τ → ℝ) (f : τ → ι) (p : ι → ℝ) : Prop :=
  ∀ h : ι → ℝ, ∑ t, m t * h (f t) = ∑ i, p i * h i

variable {X : ι → Plane} {Y : ν → Plane} {p : ι → ℝ} {q : ν → ℝ}
  {m : τ → ℝ} {f : τ → ι} {g : τ → ν} {a b : ℝ}

lemma Marginal.total (h : Marginal m f p) : ∑ t, m t = ∑ i, p i := by
  simpa using h (fun _ => 1)

lemma Marginal.energy_eq (h : Marginal m f p) (X : ι → Plane) :
    energy (X ∘ f) m = energy X p := by
  rw [energy_potential,energy_potential]
  refine Eq.trans ?_ (h (potential X p))
  refine sum_congr rfl fun t _ => congrArg (m t * ·) ?_
  exact h (fun j => ‖X (f t) - X j‖)

lemma lift {w : ι → ℝ} (hm : 0 ≤ m) (h : Marginal m f p) (hw : w ∈ feasible p a) :
    ∃ z ∈ feasible m a, Marginal z f w := by
  let r (i : ι) := w i / p i
  have hp (i) : 0 ≤ p i := (hw.1.1 i).trans (hw.1.2 i)
  have hw' (i) : 0 ≤ w i := hw.1.1 i
  have hr (i) : 0 ≤ r i ∧ r i ≤ 1 :=
    ⟨div_nonneg (hw' i) (hp i), div_le_one_of_le₀ (hw.1.2 i) (hp i)⟩
  let z t := m t * r (f t)
  have hz : Marginal z f w := by
    intro h'
    unfold z
    simp_rw [mul_assoc]
    rw [h (fun i => r i * h' i)]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_assoc]
    rcases (hp i).eq_or_lt with he|he
    · have e : w i = 0 := (hw.1.2 i).trans_eq he.symm |>.antisymm (hw' i)
      rw [e,← he,zero_mul]
    rw [show p i*r i = w i from mul_div_cancel₀ _ he.ne']
  exact ⟨z,⟨⟨fun t => mul_nonneg (hm t) (hr _).1,fun t =>
    mul_le_of_le_one_right (hm t) (hr _).2⟩,hz.total.trans hw.2⟩,hz⟩

lemma project {z : τ → ℝ} (h : Marginal m g q) (hz : z ∈ feasible m a) :
    ∃ w ∈ feasible q a, Marginal z g w := by
  let w i := ∑ t, if g t = i then z t else 0
  have hw : Marginal z g w := by
    intro u
    simp only [w,sum_mul,ite_mul,zero_mul]
    rw [sum_comm (s := univ) (t := (univ : Finset τ))]
    simp
  refine ⟨w,⟨⟨fun i => sum_nonneg fun t _ => ite_nonneg (hz.1.1 t) le_rfl,?_⟩,
    hw.total.symm.trans hz.2⟩,hw⟩
  intro i
  have hh := h (fun j => if j = i then 1 else 0)
  simp [mul_ite] at hh
  change w i ≤ q i
  rw [← hh]
  unfold w
  simpa using (sum_le_sum (s := univ) (f := fun t => if g t = i then z t else 0)
    (g := fun t => if g t = i then m t else 0) (fun t _ => by by_cases hhg : g t = i <;> simp [hhg,hz.1.2 t]))

lemma energy_cost (X Y : τ → Plane) {z : τ → ℝ} (hz : z ∈ feasible m a) :
    energy X z - energy Y z ≤ 2*a*∑ t, m t*‖X t-Y t‖ := by
  let d t := ‖X t-Y t‖
  have h0 (t) : 0 ≤ z t := hz.1.1 t
  have ha : 0 ≤ a := hz.2 ▸ sum_nonneg (s := univ) (fun t _ => h0 t)
  calc
    _ ≤ ∑ i, ∑ j, (z i*d i*z j + z i*(z j*d j)) := by
      rw [energy,energy,← sum_sub_distrib]
      apply sum_le_sum
      intro i _
      rw [← sum_sub_distrib]
      apply sum_le_sum
      intro j _
      have hh := norm_sub_le_norm_sub_add_norm_sub (Y i) (Y j) (X j)
      rw [norm_sub_rev (Y j)] at hh
      have hle : ‖X i-X j‖-‖Y i-Y j‖ ≤ d i+d j := by
        unfold d
        linarith [norm_sub_le_norm_sub_add_norm_sub (X i) (Y i) (X j)]
      linarith only [mul_le_mul_of_nonneg_left hle (mul_nonneg (h0 i) (h0 j))]
    _ = 2*a*∑ i, z i*d i := by
      simp only [sum_add_distrib,← mul_sum,← sum_mul,hz.2]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hz.1.2 i) (norm_nonneg _)) (by positivity)

lemma transfer_optimum (hp : 0 ≤ p) (hs : ∑ i, p i = 1) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hm : 0 ≤ m) (hf : Marginal m f p) (hg : Marginal m g q) (X : ι → Plane) (Y : ν → Plane) :
    optimum X p a - optimum Y q a ≤ 2*a*∑ t, m t*‖X (f t)-Y (g t)‖ := by
  obtain ⟨w,hw,he,_⟩ := exists_optimizer X hp hs ha
  obtain ⟨z,hz,hf'⟩ := lift hm hf hw
  obtain ⟨v,hv,hg'⟩ := project hg hz
  have h := energy_cost (X ∘ f) (Y ∘ g) hz
  rw [hf'.energy_eq,hg'.energy_eq,he] at h
  exact (sub_le_sub_left (le_optimum Y hv) _).trans h

theorem transport_optimum (hp : 0 ≤ p) (hs : ∑ i, p i = 1) (hq : 0 ≤ q)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hm : 0 ≤ m) (hf : Marginal m f p) (hg : Marginal m g q)
    (X : ι → Plane) (Y : ν → Plane) :
    |optimum X p a - optimum Y q a| ≤ 2*a*∑ t, m t*‖X (f t)-Y (g t)‖ := by
  have ht := hg.total.symm.trans (hf.total.trans hs)
  rw [abs_sub_le_iff]
  have h := transfer_optimum hq ht ha hm hg hf Y X
  simp_rw [norm_sub_rev (Y _)] at h
  exact ⟨transfer_optimum hp hs ha hm hf hg X Y,h⟩

end Separation.Square.JumpWeights
