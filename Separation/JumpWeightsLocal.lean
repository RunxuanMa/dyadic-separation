import Separation.JumpWeightsBase

/-! # Confinement of the deficit to a small ball

Moving an arbitrarily small mass from an occupied site to an unsaturated
site tests the order of their potentials. At high total mass this confines
the deficit to a prescribed ball, using just a gap in the full potential
and a positive amount of capacity on its low side.
-/
noncomputable section
namespace Separation.Square.JumpWeights
open JumpEnergy Finset
open scoped Classical
variable {ι : Type*} [Fintype ι] {X : ι → Plane} {p w : ι → ℝ}
    {a a₀ R : ℝ} {o : Plane} {A : Finset ι} {i j : ι}

def transfer (i j : ι) (e : ℝ) (k : ι) :=
  (if k = i then e else 0) - (if k = j then e else 0)

lemma transfer_sum (i j : ι) (e : ℝ) (g : ι → ℝ) :
    ∑ k, transfer i j e k * g k = e*g i - e*g j := by
  simp only [transfer,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',mem_univ,if_true]

lemma transfer_feasible (hw : w ∈ feasible p a) (hij : i ≠ j)
    {e : ℝ} (hp : 0 < e) (hi : e ≤ p i - w i) (hj : e ≤ w j) :
    w + transfer i j e ∈ feasible p a := by
  have hk (k : ι) : (w + transfer i j e) k ∈ Set.Icc (0:ℝ) (p k) := by
    have h₁ : 0 ≤ w k := hw.1.1 k
    have h₂ : w k ≤ p k := hw.1.2 k
    by_cases h : k = i
    · subst k
      simp only [Pi.add_apply,transfer,if_true,if_neg hij,Set.mem_Icc]
      constructor <;> linarith
    by_cases h' : k = j
    · subst k
      simp only [Pi.add_apply,transfer,if_true,if_neg h,Set.mem_Icc]
      constructor <;> linarith
    simpa [transfer,h,h'] using (show w k ∈ Set.Icc (0:ℝ) (p k) from ⟨h₁,h₂⟩)
  refine ⟨⟨fun k => (hk k).1,fun k => (hk k).2⟩,?_⟩
  simp only [Pi.add_apply,transfer,sum_add_distrib,hw.2,sum_sub_distrib,sum_ite_eq',
    mem_univ,if_true,sub_self,add_zero]

lemma exchange (hw : w ∈ feasible p a)
    (hm : ∀ v ∈ feasible p a, energy X v ≤ energy X w)
    (hi : w i < p i) (hj : 0 < w j) : potential X w i ≤ potential X w j := by
  by_contra! h
  have hij : i ≠ j := fun he => h.ne (congrArg (potential X w) he.symm)
  let g := potential X w i - potential X w j
  have hg : 0 < g := sub_pos.mpr h
  let d := ‖X i - X j‖
  have hd : 0 ≤ d := norm_nonneg _
  let e := min (min (p i - w i) (w j)) (g/(d+1))
  have he : 0 < e := lt_min (lt_min (sub_pos.mpr hi) hj) (by positivity)
  have h₁ : e ≤ p i - w i := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : e ≤ w j := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : e*(d+1) ≤ g := (le_div_iff₀ (by positivity : 0 < d+1)).mp (min_le_right _ _)
  have h₄ : 0 < e*(g-e*d) := mul_pos he (by linarith)
  have hq : energy X (transfer i j e) = -2*e^2*d := by
    rw [energy_potential,transfer_sum]
    unfold potential d
    rw [transfer_sum,transfer_sum,sub_self,sub_self,norm_zero,norm_sub_rev (X j)]
    ring
  have hmax := hm _ (transfer_feasible hw hij he h₁ h₂)
  rw [energy_add,transfer_sum,hq] at hmax
  unfold g at h₄
  linarith only [hmax,h₄]

lemma variation (hX : ∀ i, Inside (X i)) (hs : ∑ i, p i = 1)
    (hw : w ∈ feasible p a) (i : ι) :
    0 ≤ potential X p i - potential X w i ∧
      potential X p i - potential X w i ≤ 2*(1-a) := by
  unfold potential
  rw [← sum_sub_distrib]
  simp_rw [← sub_mul]
  refine ⟨sum_nonneg fun j _ => mul_nonneg (sub_nonneg.mpr (hw.1.2 j)) (norm_nonneg _),?_⟩
  calc
    _ ≤ ∑ j, (p j-w j)*2 := sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (diameter (hX i) (hX j)) (sub_nonneg.mpr (hw.1.2 j))
    _ = _ := by rw [← sum_mul,sum_sub_distrib,hs,hw.2,mul_comm]

theorem confined (hs : ∑ i, p i = 1) (hX : ∀ i, Inside (X i))
    (hA : 1-a₀ < ∑ i ∈ A, p i)
    (hgap : ∀ i, R < ‖X i-o‖ → ∀ j ∈ A, potential X p j + 2*(1-a₀) ≤ potential X p i)
    (ha : a₀ < a) (hw : w ∈ feasible p a)
    (hm : ∀ v ∈ feasible p a, energy X v ≤ energy X w) :
    ∀ i, R < ‖X i-o‖ → w i = p i := by
  have hex : ∃ j ∈ A, 0 < w j := by
    by_contra! hn
    have h₁ : ∑ i ∈ A, p i ≤ ∑ i ∈ A, (p i-w i) :=
      sum_le_sum fun i hi => by linarith [hn i hi]
    have h₂ := sum_le_sum_of_subset_of_nonneg (subset_univ A)
      (f := fun i => p i - w i) (fun i _ _ => sub_nonneg.mpr (hw.1.2 i))
    rw [sum_sub_distrib (s := univ) p w,hs,hw.2] at h₂
    linarith
  obtain ⟨j,hj,hj'⟩ := hex
  intro i hi
  refine (hw.1.2 i).eq_or_lt.resolve_right ?_
  intro h
  linarith only [exchange hw hm h hj', (variation hX hs hw i).2,
    (variation hX hs hw j).1, ha, hgap i hi j hj]

end Separation.Square.JumpWeights
