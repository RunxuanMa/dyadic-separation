import Separation.JumpWeightsLocal

/-! # Rounding a fractional selection without losing more than a linear error

Maximize ordered energy plus twice the squared norm of the weights. Along a
two-site mass transfer this objective is strictly convex, since the diameter
of the square is strictly below two. Thus the maximizer at integer mass has
binary weights.
-/
noncomputable section
namespace Separation.Square.JumpWeights
open JumpEnergy Finset
open scoped Classical
variable {ι : Type*} [Fintype ι] {X : ι → Plane} {w : ι → ℝ}
    {n : ℕ} {i j : ι}

private def adjusted (X : ι → Plane) (w : ι → ℝ) : ℝ :=
  energy X w + 2 * ∑ k, (w k)^2

private lemma strict_diam {x y : Plane} (hx : Inside x) (hy : Inside y) : ‖x-y‖ < 2 := by
  have bound (a : Fin 2) : ((x-y) a)^2 ≤ 1 := by
    rw [PiLp.sub_apply]
    nlinarith only [mul_nonneg (show 0 ≤ 1 - (x a - y a) by linarith [(hx a).2,(hy a).1])
      (show 0 ≤ 1 + (x a - y a) by linarith [(hx a).1,(hy a).2])]
  nlinarith only [norm_eq (x-y),bound 0,bound 1]

private lemma binary_of_single (hw : w ∈ feasible 1 n)
    (hi : 0 < w i ∧ w i < 1)
    (h : ∀ j, i ≠ j → ¬ (0 < w j ∧ w j < 1)) : False := by
  let A := univ.filter fun k => w k = 1
  have hsum : ∑ k, w k = (A.card : ℝ) + w i := by
    have hterm (k : ι) : w k = (if k ∈ A then (1:ℝ) else 0) +
        (if k = i then w i else 0) := by
      by_cases hki : k = i
      · subst k
        simp [A,hi.2.ne]
      by_cases hk : w k = 1
      · simp [A,hk,hki]
      have hzero : w k = 0 := by
        exact (show 0 ≤ w k from hw.1.1 k).eq_or_lt.resolve_right
          (fun hpos => h k (Ne.symm hki) ⟨hpos,lt_of_le_of_ne (hw.1.2 k) hk⟩) |>.symm
      simp [A,hzero,hki]
    calc
      _ = ∑ k, ((if k ∈ A then (1:ℝ) else 0) + (if k = i then w i else 0)) :=
        sum_congr rfl fun k _ => hterm k
      _ = _ := by rw [sum_add_distrib,← sum_filter]; simp
  rw [hw.2] at hsum
  have hlo : A.card < n := by
    exact_mod_cast (show (A.card : ℝ) < n by linarith [hi.1])
  have hhi : n < A.card + 1 := by
    exact_mod_cast (show (n : ℝ) < A.card + 1 by linarith [hi.2])
  omega

private lemma adjusted_gain (X : ι → Plane) (w : ι → ℝ) (hij : i ≠ j) (e : ℝ) :
    adjusted X (w+transfer i j e) = adjusted X w +
      2*e*((potential X w i+2*w i)-(potential X w j+2*w j)) +
      2*e^2*(2-‖X i-X j‖) := by
  have hq : energy X (transfer i j e) = -2*e^2*‖X i-X j‖ := by
    rw [energy_potential,transfer_sum]
    unfold potential
    rw [transfer_sum,transfer_sum,sub_self,sub_self,norm_zero,norm_sub_rev (X j)]
    ring
  have ht : ∑ k, ((w+transfer i j e) k)^2 =
      ∑ k, (w k)^2 + (e * (2*w i+e) - e * (2*w j-e)) := by
    have hu : ∑ k, ((w+transfer i j e) k)^2 =
        ∑ k, ((w k)^2 + transfer i j e k * (2*w k+transfer i j e k)) :=
      sum_congr rfl fun k _ => by rw [Pi.add_apply];ring
    rw [hu,sum_add_distrib,transfer_sum i j e (fun k => 2*w k+transfer i j e k)]
    simp [transfer,hij,hij.symm,sub_eq_add_neg]
  unfold adjusted
  rw [energy_add,transfer_sum,hq,ht]
  ring

private lemma adjusted_binary (hX : ∀ i, Inside (X i)) (hw : w ∈ feasible 1 n)
    (hm : ∀ v ∈ feasible 1 (n:ℝ), adjusted X v ≤ adjusted X w) :
    ∀ i, w i = 0 ∨ w i = 1 := by
  intro i
  by_contra! hh
  have hi : 0 < w i ∧ w i < 1 :=
    ⟨lt_of_le_of_ne (hw.1.1 i) (Ne.symm hh.1),lt_of_le_of_ne (hw.1.2 i) hh.2⟩
  apply binary_of_single hw hi
  intro j hij hj
  let e := min (min (w i) (1-w i)) (min (w j) (1-w j))
  have he : 0 < e := lt_min (lt_min hi.1 (sub_pos.mpr hi.2))
    (lt_min hj.1 (sub_pos.mpr hj.2))
  have hi₁ : e ≤ w i := (min_le_left _ _).trans (min_le_left _ _)
  have hi₂ : e ≤ 1-w i := (min_le_left _ _).trans (min_le_right _ _)
  have hj₁ : e ≤ w j := (min_le_right _ _).trans (min_le_left _ _)
  have hj₂ : e ≤ 1-w j := (min_le_right _ _).trans (min_le_right _ _)
  have h₁ := hm _ (transfer_feasible hw hij he hi₂ hj₁)
  have h₂ := hm _ (transfer_feasible hw hij.symm he hj₂ hi₁)
  rw [adjusted_gain X w hij] at h₁
  rw [adjusted_gain X w hij.symm,norm_sub_rev (X j)] at h₂
  linarith only [h₁,h₂,mul_pos (sq_pos_of_pos he)
    (sub_pos.mpr (strict_diam (hX i) (hX j)))]

theorem round_energy (hX : ∀ i, Inside (X i)) (hw : w ∈ feasible 1 n) :
    ∃ w' : ι → ℝ, (∀ i, w' i = 0 ∨ w' i = 1) ∧
      (∑ i, w' i = (n:ℝ)) ∧ energy X w ≤ energy X w' + 2*(n:ℝ) := by
  have hc : Continuous (adjusted X) := by unfold adjusted energy; fun_prop
  obtain ⟨u,hu,hm⟩ := (compact 1 (n:ℝ)).exists_isMaxOn ⟨w,hw⟩ hc.continuousOn
  have hbinary := adjusted_binary hX hu (fun _ hv => hm hv)
  refine ⟨u,hbinary,hu.2,?_⟩
  have hs : ∑ i, (u i)^2 = (n:ℝ) := by
    refine Eq.trans (sum_congr rfl (g := u) fun i _ => ?_) hu.2
    rcases hbinary i with h|h <;> simp [h]
  have hle : adjusted X w ≤ adjusted X u := hm hw
  unfold adjusted at hle
  rw [hs] at hle
  have hpos : 0 ≤ ∑ i, (w i)^2 := sum_nonneg fun i _ => sq_nonneg _
  linarith only [hle,hpos]

end Separation.Square.JumpWeights
