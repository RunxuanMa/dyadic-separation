import Separation.JumpGlue
import Separation.JumpCount
import Separation.JumpTriangular
import Separation.JumpConcavitySquare

/-! # From energy estimates to counts on the actual square optimum

The observation window is open. Its endpoints do not contribute to the
lower bound, even if one or both happen to be jumps. The comparison function
is allowed to vary with n, e.g. a finite-dimensional density optimization.
-/
noncomputable section
namespace Separation.Square.Jump
open Filter Set Topology JumpMesh JumpConcavity

variable {n : ℕ} {a b d κ ε : ℝ} {g : ℝ → ℝ}

theorem scaled_midpoint (hn : 2 ≤ n) (hd : 0 < d) (ha : 0 < a)
    (hr : Room n (b*d)) {x y : ℝ} (hx : a ≤ x) (hxy : x < y) (hy : y ≤ b)
    (h : Disjoint (Ioo x y) (observed n d a b)) :
    2*scaled n d ((x+y)/2) ≤ scaled n d x + scaled n d y := by
  have hxy' := mul_lt_mul_of_pos_right hxy hd
  have ho : Room n (y*d) := by
    obtain ⟨s,hs,hh⟩ := hr
    exact ⟨s,(mul_le_mul_of_nonneg_right hy hd.le).trans_lt hs,hh⟩
  have hh : Disjoint (Ioo (x*d) (y*d)) (breaks n) := by
    refine Set.disjoint_left.mpr fun t ht hb => ?_
    have hm : t/d ∈ Ioo x y := ⟨(lt_div_iff₀ hd).mpr ht.1,(div_lt_iff₀ hd).mpr ht.2⟩
    apply Set.disjoint_left.mp h hm
    exact ⟨⟨hx.trans_lt hm.1,hm.2.trans_le hy⟩,by simpa [div_mul_cancel₀ t hd.ne']⟩
  have he := midpoint hn (mul_pos (ha.trans_le hx) hd) hxy' ho hh
  unfold scaled
  rw [← mul_div_assoc,← add_div,show (x+y)/2*d = (x*d+y*d)/2 by ring]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

theorem square_error_floor (hn : 2 ≤ n) (hd : 0 < d) (ha : 0 < a) (hab : a < b)
    (hr : Room n (b*d)) (hc : Bend g a b κ)
    (herr : ∀ x ∈ Icc a b, |scaled n d x - g x| ≤ ε) :
    κ*(b-a)^2 ≤ 16*ε*(((observed n d a b).ncard:ℝ)+1)^2 :=
  error_floor hab hc herr (observed_le n hd).1
    (fun _ _ => scaled_midpoint hn hd ha hr)

/-- A benchmark only has to be available for this one fixed window. -/
theorem window_count (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hk : 0 < κ) {C : ℝ} (hC : 0 < C)
    (h : ∀ᶠ n : ℕ in atTop, ∃ g : ℝ → ℝ, Bend g a b κ ∧
      ∀ x ∈ Icc a b, |scaled n (unit n) x - g x| ≤ C/Real.sqrt n) :
    Growth (fun n => (observed n (unit n) a b).ncard) ∧
      Growth (fun n => J n + K n) := by
  have ht : Growth (fun n => (observed n (unit n) a b).ncard) := by
    apply count_rate hab hk hC
    filter_upwards [h,eventually_room hb,eventually_ge_atTop 2] with n h' hr hn
    obtain ⟨g,hg,he⟩ := h'
    exact square_error_floor hn (unit_pos (by omega)) ha hab hr hg he
  refine ⟨ht,?_⟩
  obtain ⟨c,hc,he⟩ := ht
  refine ⟨c,hc,?_⟩
  filter_upwards [he,eventually_gt_atTop 0] with n hn hp
  exact hn.trans (Nat.cast_le.mpr (observed_le n (unit_pos hp)).2)

/-- This comparison is exactly the parameter-uniform estimate needed from
the discrete geometry, including its rate. No convergence of derivatives. -/
def Approx (f : ℕ → ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ s ∈ Icc a b,
    |scaled n (unit n) s - f n (s^2)/s^4| ≤ C/Real.sqrt n

/-- Uniform finite or continuum benchmarks. The shape and error assumptions
are explicit so no analytic input is hidden in a count or a definition. -/
theorem count_of_energy {D U L a₀ : ℝ} {f : ℕ → ℝ → ℝ}
    (ha : a₀ < 1) (hs : 20*D-28*U+8*L < 0)
    (hshape : ∀ᶠ n : ℕ in atTop, ConcaveOn ℝ (Ioc a₀ 1) (fun u => f n u - L*u^2) ∧
      f n 1 ≤ D ∧ ∀ u ∈ Ioo a₀ 1, f n u ≤ f n 1 - 2*U*(1-u) + L*(1-u)^2)
    (he : ∀ a b, 0 < a → a < b → b < 1 → Approx f a b) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ < 1 ∧
      ∀ a b, s₀ < a → a < b → b < 1 →
        Growth (fun n => (observed n (unit n) a b).ncard) ∧
        Growth (fun n => J n + K n) := by
  obtain ⟨s₀,k,h₀,h₁,hk,hc⟩ := dense_uniform ha hs
  refine ⟨s₀,h₀,h₁,?_⟩
  intro a b hₐ hab hb
  obtain ⟨C,hC,herr⟩ := he a b (h₀.trans hₐ) hab hb
  apply window_count (h₀.trans hₐ) hab hb hk hC
  filter_upwards [hshape,herr] with n hn h
  exact ⟨fun s => f n (s^2)/s^4, fun s w hw hl hr =>
    hc _ hn.1 hn.2.1 hn.2.2 s w hw (hₐ.trans_le hl) (hr.trans_lt hb),h⟩

theorem count_of_limit {a₀ : ℝ} {f : ℝ → ℝ} (ha : a₀ < 1)
    (hc : ConcaveOn ℝ (Ioc a₀ 1) (fun u => f u - 1/100*u^2))
    (hD : f 1 = pairConstant)
    (hl : Tendsto (fun a => (pairConstant - f a)/(1-a)) (𝓝[<] 1) (𝓝 (2*centerConstant)))
    (he : ∀ a b, 0 < a → a < b → b < 1 → Approx (fun _ => f) a b) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c*(n:ℝ)^((1:ℝ)/4) ≤ (J n:ℝ) + K n := by
  obtain ⟨s₀,k,h₀,h₁,hk,hcurv⟩ := dense_curvature ha hc hD hl square_sign
  obtain ⟨a,ha,ha'⟩ := exists_between h₁
  obtain ⟨b,hb,hb'⟩ := exists_between ha'
  obtain ⟨C,hC,herr⟩ := he a b (h₀.trans ha) hb hb'
  have hu : Bend (fun s => f (s^2)/s^4) a b k :=
    fun s w hw hl hr => hcurv s w hw (ha.trans_le hl) (hr.trans_lt hb')
  have h := (window_count (h₀.trans ha) hb hb' hk hC
    (herr.mono fun _ h => ⟨_,hu,h⟩)).2
  simpa only [Growth,Nat.cast_add] using h

end Separation.Square.Jump
