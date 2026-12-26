import Separation.JumpSamples
import Separation.JumpComparison

/-! # Uniform stability of the combined slope mass across point counts -/
noncomputable section
namespace Separation.Square.Jump
open JumpMesh Set Filter Topology

variable {ρ A D a b u v w κ C H δ E M c : ℝ} {n m : ℕ}

private lemma sample_gap (f g : ℝ → ℝ) (h : ∀ s, A ≤ s → s < D → |f s-g s| ≤ E)
    (hl : A ≤ u-w) (hr : v+w < D) (hw : 0 < w) (huv : u < v) :
    |samples f u v w - samples g u v w| ≤ 4*E := by
  have h₁ := abs_le.mp (h (u+w) (by linarith) (by linarith))
  have h₂ := abs_le.mp (h _ hl (by linarith))
  have h₃ := abs_le.mp (h _ (by linarith) hr)
  have h₄ := abs_le.mp (h (v-w) (by linarith) (by linarith))
  unfold samples
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

private lemma compare_samples {x y p q : ℝ} (hw : 0 < w)
    (hx : |4*x*w-p| ≤ 4*H*w^2) (hy : |4*y*w-q| ≤ 4*H*w^2)
    (hp : |p-q| ≤ 4*(E*w^2)) : |x-y| ≤ (2*H+E)*w := by
  rw [abs_le] at hx hy hp ⊢
  constructor <;> apply le_of_mul_le_mul_right _ hw <;> linarith only [hx,hy,hp]

def Stable (ρ A D a b M : ℝ) :=
  ∀ᶠ n : ℕ in atTop, ∀ m, n ≤ m → ∀ u v, a ≤ u → u < v → v ≤ b →
    |totalMass ρ n A D u v - totalMass ρ m A D u v| ≤ M/root n

theorem stable_of_shape (hd : Density ρ) (h : Distribution ρ A D a b c M)
    (hH : 0 < H)
    (hs : ∀ᶠ n : ℕ in atTop, Shape n (step ρ n) A D κ C H δ ∧ Interior n A D a b δ) :
    ∃ K : ℝ, 0 < K ∧ Stable ρ A D a b K := by
  obtain ⟨E,hE,hcomp⟩ := scaled_comparison hd h.start
  have hM := h.upper
  refine ⟨2*H+E+2*M,by positivity,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hs.and h.large)
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0,hcomp] with n hn hn₀ hc
  intro m hnm u v hu huv hv
  have hr : 0 < root n := by unfold root; positivity
  have hmn : 1/root m ≤ 1/root n := one_div_le_one_div_of_le hr
    (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by exact_mod_cast hnm)))
  obtain ⟨⟨h₁,i₁⟩,d₁⟩ := hN n hn
  obtain ⟨⟨h₂,i₂⟩,d₂⟩ := hN m (hn.trans hnm)
  rw [div_eq_mul_one_div]
  by_cases hwide : u+1/root n < v
  · have hs' := sample_gap _ _ (fun s ha hb => hc m hnm s ha hb)
      (u := u) (v := v) (w := 1/root n) (by linarith [i₁.2.2.2.1])
      (by linarith [i₁.2.2.2.2,h.stop]) (by positivity) huv
    rw [show E/Real.sqrt n = E*(1/root n)^2 by rw [← root_sq];ring] at hs'
    refine (compare_samples (by positivity : 0 < 1/root n)
      (h₁.four_samples i₁ hu hv le_rfl hwide) (h₂.four_samples i₂ hu hv hmn hwide) hs').trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  obtain ⟨hp,hq,_,_,hh⟩ := d₁ u v hu huv hv
  obtain ⟨hp',hq',_,_,hh'⟩ := d₂ u v hu huv hv
  have hl : v-u ≤ 1/root n := by linarith
  have ht := mul_le_mul_of_nonneg_left hl hM.le
  have ht' := mul_le_mul_of_nonneg_left hmn hM.le
  have hz : 0 ≤ (2*H+E)*(1/root n) := by positivity
  unfold totalMass
  rw [abs_le]
  constructor <;> linarith only [hh,hh',hp,hq,hp',hq',ht,ht',hz]

end Separation.Square.Jump
