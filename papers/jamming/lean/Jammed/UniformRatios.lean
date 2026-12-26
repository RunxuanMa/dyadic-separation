import Jammed.UniformScale

/-! # The compulsory and optional populations in the thin-strip regime -/

noncomputable section
namespace Jammed.Plane.Uniform
open Filter Topology Refinement Jammed.Population

theorem extra_eq {n m p : ℕ} (h : Enough n m p) :
    Board.base m + E m p + extra n m p = n := by
  obtain ⟨_,_,_,_,a,b,_,_,he⟩ := h
  exact Nat.add_sub_of_le (by omega)

private theorem full_estimate {j : ℕ} (hj : 3 ≤ j) :
    (j:ℝ)^2 ≤ 2*Board.F j ∧ 2*(Board.F j:ℝ) ≤ (j:ℝ)^2 + 4*j := by
  have hh := Board.base_bound (show 2 ≤ j by omega)
  unfold Board.base at hh
  exact ⟨by exact_mod_cast Board.half_full (show 2 ≤ j by omega),
    by exact_mod_cast show 2*Board.F j ≤ j^2+4*j by omega⟩

private theorem optional_count {j : ℕ} (hj : 3 ≤ j) :
    (Board.H j:ℝ) = 2*(j:ℝ)^2-2*j+1-Board.F j := by
  have he : (Board.F j:ℝ)+Board.Q j = (j:ℝ)^2 := by exact_mod_cast Board.full_add_open j
  rw [Board.H,Nat.cast_add,Nat.cast_pow,Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one]
  linarith only [he]

variable {n m p : ℕ → ℕ} {t : ℝ}

theorem Scaling.compulsory (h : Scaling n m p t) :
    Tendsto (fun i => (Board.F (m i):ℝ)/n i) atTop (𝓝 (t^2/2)) := by
  have hl := h.area.div_const 2
  have hu := hl.add (h.edge.const_mul 2)
  rw [mul_zero,add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [h.large.eventually (eventually_gt_atTop 0)] with i hi
    field_simp
    linarith only [(full_estimate (h.enough i).1).1]
  · filter_upwards [h.large.eventually (eventually_gt_atTop 0)] with i hi
    field_simp
    linarith only [(full_estimate (h.enough i).1).2]

theorem Scaling.optional (h : Scaling n m p t) :
    Tendsto (fun i => (Board.H (m i):ℝ)/n i) atTop (𝓝 (3*t^2/2)) := by
  have he := (((h.area.const_mul 2).sub (h.edge.const_mul 2)).add
    (tendsto_const_nhds.div_atTop (a := (1:ℝ)) (tendsto_natCast_atTop_atTop.comp h.large))).sub
    h.compulsory
  rw [show 2*t^2-2*0+0-t^2/2 = 3*t^2/2 by ring] at he
  apply he.congr'
  refine Eventually.of_forall fun i => ?_
  simp only [Function.comp_apply,optional_count (h.enough i).1]
  ring

theorem Scaling.many (h : Scaling n m p t) :
    Tendsto (fun i => Board.H (m i)) atTop atTop := by
  have ht := h.pos
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  apply (h.optional.pos_mul_atTop (by positivity)
    (tendsto_natCast_atTop_atTop.comp h.large)).congr'
  filter_upwards [h.large.eventually (eventually_gt_atTop 0)] with i hi
  exact div_mul_cancel₀ _ (by positivity)

theorem Scaling.weights (h : Scaling n m p t) :
    Tendsto (fun i => (extra (n i) (m i) (p i):ℝ)/Board.H (m i))
      atTop (𝓝 (average (profile kappa t))) := by
  have ht := h.pos
  have hk := ((((h.area.const_mul 16).add (h.edge.const_mul 4)).add
    (h.compulsory.const_mul 7)).add h.strips).const_sub 1
  have hq := hk.div h.optional (by positivity)
  have he : (1-(16*t^2+4*0+7*(t^2/2)+0))/(3*t^2/2) = average (profile kappa t) := by
    rw [average_profile ht]
    field_simp
    ring
  rw [he] at hq
  apply hq.congr'
  filter_upwards [h.large.eventually (eventually_gt_atTop 0)] with i hi
  have hp : 16*(m i:ℝ)^2 + 4*m i + 7*Board.F (m i) + E (m i) (p i) +
      extra (n i) (m i) (p i) = n i := by exact_mod_cast extra_eq (h.enough i)
  have hy : 1-(16*((m i:ℝ)^2/n i)+4*((m i:ℝ)/n i)+7*((Board.F (m i):ℝ)/n i)
      +(E (m i) (p i):ℝ)/n i) = (extra (n i) (m i) (p i):ℝ)/n i := by
    field_simp
    linarith only [hp]
  simp only [Pi.div_apply]
  rw [hy,div_div_div_cancel_right₀ (by positivity : (n i:ℝ) ≠ 0)]

end Jammed.Plane.Uniform
