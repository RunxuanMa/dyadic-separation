import Separation.Fourth16JetWitness

/-!
# Lower bound from the residual stress

Comparing an arbitrary jet against the attaining terminal vector converts
the inhomogeneous last-scale comparison into a homogeneous stress test.
-/
noncomputable section
namespace Separation.Fourth.Example16
open Deletion Geometry
open scoped RealInnerProductSpace
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
variable {u v w : Motion}

lemma sign_of_h1 (hv : Admissible (M data) S1 v) : 0 ≤ -(v 14 1) := by
  have hs := sign_pos
  have h : 0 ≤ weigh data.P v signCert := by
    apply weigh_nonneg
    · intro q hq
      have hh := List.all_eq_true.mp hs _ hq
      simp only [Bool.and_eq_true] at hh
      exact pos_sound hh.1.1
    intro q hq
    have hh := List.all_eq_true.mp hs _ hq
    simp only [Bool.and_eq_true] at hh
    apply checked.eval_nonneg hv
    have he := checked.present hh.1.2
    have hm := hh.2
    cases e : q.2 with
    | edge i j =>
      rw [e] at he hm
      obtain ⟨hi,hj⟩ := Bool.and_eq_true_iff.mp hm
      refine ⟨he,fun y hy => ?_⟩
      exact (checked.fixed y (checked.vanish0 hy) i hi).trans
        (checked.fixed y (checked.vanish0 hy) j hj).symm
    | side i f =>
      rw [e] at he hm
      refine ⟨he,fun y hy => ?_⟩
      rw [checked.fixed y (checked.vanish0 hy) i hm,(M data).wall_zero]
  rw [col_eq sign_check,pick,sum_put,form_basis] at h
  norm_num [val,signK] at h
  linarith

lemma shape_of_h1 (hv : Admissible (M data) S1 v) :
    ∃ q : ℝ, 0 ≤ q ∧ ∀ i, baseSite i → v i = q • move Z i := by
  let q : ℝ := -(v 14 1)/8
  refine ⟨q,div_nonneg (sign_of_h1 hv) (by norm_num),?_⟩
  have hz : Vanish data.P (v - q • move Z) aug := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · change ⟪inward (1,false),(v-q • move Z) 14⟫ = 0
      rw [inner_inward]
      change v 14 1 - q * val (-8,0) = 0
      norm_num [val,q]
    have h1 := checked.vanish1 hv a ha
    have h2 := checked.vanish1 (scale_adm Z_ok (show 0 ≤ q from
      div_nonneg (sign_of_h1 hv) (by norm_num))) a ha
    cases e : a.2 with
    | edge i j =>
      rw [e] at h1 h2
      simp only [test,form,Pi.sub_apply,PiLp.sub_apply] at h1 h2 ⊢
      linarith only [h1,h2]
    | side i f =>
      rw [e] at h1 h2
      rw [test] at h1 h2
      rw [test,Pi.sub_apply,inner_sub_right,h1,h2,sub_zero]
  intro i hi
  exact sub_eq_zero.mp (residual_fixed hz hi)

lemma second_sites (a : Q × Test 16) (ha : a ∈ data.second) {i j : V}
    (e : a.2 = .edge i j) : baseSite i ∧ baseSite j := by
  have all : data.second.all (fun b => match b.2 with
    | .edge i j => decide (baseSite i ∧ baseSite j)
    | .side _ _ => true) := by decide +kernel
  have h := List.all_eq_true.mp all a ha
  rw [e] at h
  exact of_decide_eq_true h

lemma second_force {a : Q × Test 16} (ha : a ∈ data.second) {i j : V}
    (e : a.2 = .edge i j) : S1.graph.Adj i j ∧ Forced (M data) S1 i j := by
  have h := checked.remains ha
  rw [e] at h
  refine ⟨h,fun y hy => ?_⟩
  have ht := checked.vanish1 hy a ha
  rw [e,calc_edge_row checked] at ht
  exact (mul_eq_zero.mp ht).resolve_left checked.side_pos.ne'

lemma second_wall {a : Q × Test 16} (ha : a ∈ data.second) {i : V} {f : Face}
    (e : a.2 = .side i f) : S2.walls i f := by
  have h := checked.remains ha
  rw [e] at h
  refine ⟨h,fun y hy => ?_⟩
  have ht := checked.vanish1 hy a ha
  rw [e] at ht
  exact ht

lemma terminal_diff (h : Form u v w) {q : ℝ}
    (hv : ∀ i, baseSite i → v i = q • move Z i)
    {a : Q × Test 16} (ha : a ∈ data.second) {i j : V} (e : a.2 = .edge i j) :
    (qOpt^2-q^2) * ‖move Z i-move Z j‖^2 ≤ A X (i,j) (w-terminal) := by
  obtain ⟨he,hf⟩ := second_force ha e
  obtain ⟨hi,hj⟩ := second_sites a ha e
  have hc := h.second i j he (fun hr => checked.empty_after_two i j ⟨he,hr⟩) hf
  rw [hv i hi,hv j hj,← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hc
  rw [map_sub]
  linarith only [hc,exact_last he]

lemma terminal_lower (h : Form u v w) {q : ℝ} (hq : 0 ≤ q)
    (hv : ∀ i, baseSite i → v i = q • move Z i) : qOpt ≤ q := by
  by_contra! hlt
  have hp := sub_pos.mpr (pow_lt_pow_left₀ hlt hq (by decide : (2:ℕ) ≠ 0))
  have hz : Vanish data.P (w-terminal) data.second := by
    apply stress_sound checked.stress1
    intro a ha
    cases e : a.2 with
    | edge i j =>
      have hle := terminal_diff h hv ha e
      have hnn := (mul_nonneg hp.le (sq_nonneg _)).trans hle
      rw [A_as_test] at hnn
      exact nonneg_of_mul_nonneg_right hnn (div_pos (by norm_num) checked.side_pos)
    | side i f =>
      have hw := second_wall ha e
      have ht : ⟪inward f,terminal i⟫ = 0 := by
        rw [terminal,Pi.smul_apply,real_inner_smul_right]
        have hw' : ⟪inward f,move W i⟫ = 0 := (wall_zero hw.1.1).2
        rw [hw',mul_zero]
      rw [test,Pi.sub_apply,inner_sub_right,ht,sub_zero]
      exact h.h2.2 _ _ hw
  have ha : ((3,0),Test.edge 0 4) ∈ data.second := by decide +kernel
  have e := hz _ ha
  have hh := terminal_diff h hv ha (i:=0) (j:=4) rfl
  have hdiff : move Z 0 ≠ move Z 4 := pairApart_sound (a := Z 0) (b := Z 4) (by decide +kernel)
  have hpos := mul_pos hp (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hdiff)))
  have hn : test data.P (w-terminal) (.edge 0 4) = 0 := e
  rw [A_as_test] at hh
  change _ ≤ (2 / val data.L) * test data.P (w-terminal) (.edge 0 4) at hh
  rw [hn,mul_zero] at hh
  exact hpos.not_ge hh

end Separation.Fourth.Example16
end
