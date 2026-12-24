import Separation.Descent

/-! # Radial descent for arbitrary squared-distance levels

At a nearby tuple y with a fixed active pattern, x-y is in the cone of
that pattern at x. Any row forced there has zero relative displacement.
One simultaneous witness corrects the other rows at y. -/
noncomputable section
namespace Separation.Geometry
open Deletion Contact Filter Topology Set
open scoped RealInnerProductSpace Classical
variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] {n : F → E} {b : F → ℝ} {s : ℝ} {x y : V → E}

omit [Fintype V] [Fintype F] in
lemma chord_identity (e : V × V) (h : ‖D e x‖^2 = ‖D e y‖^2) :
    A x e (x-y) = ‖D e (x-y)‖^2 := by
  have he := pair_gain x e (y-x)
  rw [← Pi.add_apply,← Pi.add_apply,add_sub_cancel,← neg_sub x y,map_neg,map_neg,norm_neg] at he
  simp only [D_apply] at h
  linarith

omit [Fintype F] in
lemma radial_cost (e : V × V) (h : ‖D e x‖^2 = ‖D e y‖^2) (hp : 0 < dist y x) :
    -(8*dist y x) ≤ (2/dist y x)*A y e (x-y) := by
  rw [← neg_sub y x,map_neg,chord_identity e h.symm]
  have hd : ‖D e (y-x)‖ ≤ 2*dist y x := by
    rw [dist_eq_norm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm (y-x) e.1) (norm_le_pi_norm (y-x) e.2))
  rw [← mul_div_right_comm,le_div_iff₀ hp]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hd 2]

omit [Fintype F] in
lemma radial_pattern (x : V → E) (n : F → E) (S : Finset (V × V)) (W : Finset (V × F)) :
    ∀ᶠ y in 𝓝 x, 0 < dist y x → (∀ e ∈ S, ‖D e x‖^2 = ‖D e y‖^2) →
      (∀ w ∈ W, B n w (x-y) = 0) →
        ∃ u : V → E, ‖u‖ ≤ 1 ∧ Cone (A y) (B n) S W ((2/dist y x) • (x-y) + u) := by
  obtain ⟨v,hv,he⟩ := simultaneous (A x) (B n) S W S (A x)
  let c := (‖v‖+1)⁻¹
  have hc : 0 < c := by unfold c;positivity
  let u := c • v
  have hu : ‖u‖ ≤ 1 := by
    rw [show u = c • v from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
    exact (inv_mul_le_iff₀ (by positivity : 0 < ‖v‖+1)).mpr (by linarith)
  have hr : ∀ᶠ y in 𝓝 x, ∀ e ∈ S, 0 < A x e v → 8*dist y x < A y e u := by
    apply (eventually_all_finset S).mpr
    intro e _
    by_cases hz : 0 < A x e v
    · have hf : Continuous (fun y => A y e u) := by
        simp only [A_apply]
        fun_prop
      have h1 : 8*dist x x < A x e u := by
        simp only [u,dist_self,mul_zero,map_smul,smul_eq_mul]
        exact mul_pos hc hz
      exact (((continuous_const.mul (continuous_id.dist continuous_const)).continuousAt).eventually_lt
        hf.continuousAt h1).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (hz h).elim
  filter_upwards [hr] with y hy hp hq hw
  have ha : Cone (A x) (B n) S W (x-y) :=
    ⟨fun e h => (chord_identity e (hq e h)).symm ▸ sq_nonneg _,fun w h => (hw w h).ge⟩
  refine ⟨u,hu,?_,?_⟩
  · intro e h
    rw [map_add,map_smul,smul_eq_mul]
    rcases (hv.1 e h).eq_or_lt with hz|hz
    · have hd : D e (x-y) = 0 := by
        have h0 := he e h hz.symm _ ha
        rw [chord_identity e (hq e h),sq_eq_zero_iff,norm_eq_zero] at h0
        exact h0
      have h1 : D e x = D e y := sub_eq_zero.mp ((map_sub _ _ _).symm.trans hd)
      have h2 : A y e u = A x e u := by
        rw [A_apply,A_apply]
        simp only [D_apply] at h1
        rw [h1]
      rw [compatible y e (x-y) hd,h2,mul_zero,zero_add]
      simp only [u,map_smul,smul_eq_mul,← hz,mul_zero,le_refl]
    linarith [radial_cost e (hq e h) hp,hy e h hz]
  intro w h
  simp only [u,map_add,map_smul,smul_eq_mul,hw w h,mul_zero,zero_add]
  exact mul_nonneg hc.le (hv.2 w h)

lemma inward_secant (x : V → E) (n : F → E) (b : F → ℝ) (s : ℝ) :
    ∀ᶠ y in 𝓝 x, 0 < dist y x → ∃ u : V → E, ‖u‖ ≤ 1 ∧
      direction n b s y ((2/dist y x) • (x-y) + u) := by
  have h := eventually_all.mpr fun S => eventually_all.mpr fun W => radial_pattern x n S W
  filter_upwards [eventually_fewer_contacts x n b s,h] with y hy hp hd
  apply hp (pairs (active y n b s)) (walls (active y n b s)) hd
  · intro e he
    have h1 := (mem_pairs _ _).mp he
    exact (hy.1 h1).2.trans h1.2.symm
  intro w hw
  have h1 := (mem_walls _ _).mp hw
  have h2 : ⟪n w.2,x w.1⟫ = b w.2 := hy.2 _ _ h1
  have h3 : ⟪n w.2,y w.1⟫ = b w.2 := h1
  rw [B_apply,Pi.sub_apply,inner_sub_right,h2,h3,sub_self]

end Separation.Geometry
