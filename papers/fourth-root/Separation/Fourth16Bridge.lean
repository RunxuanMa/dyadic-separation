import Separation.Fourth16Table
import Separation.Geometry

/-! # From exact coordinate checks to the Euclidean deletion algorithm -/
noncomputable section
namespace Separation.Fourth
open Deletion Geometry
open scoped RealInnerProductSpace

variable {n : ℕ}

def position (D : Table n) (i : Fin n) : Plane :=
  (val D.L)⁻¹ • asPlane (D.P i)

def level (D : Table n) : ℝ := 8 / (val D.L)^2
def move (u : Data n) (i : Fin n) : Plane := asPlane (u i)
abbrev M (D : Table n) := model (position D) inward
abbrev start (D : Table n) := active (position D) inward offset (level D)
abbrev nextState (D : Table n) := step (M D) (start D)

variable {D : Table n}

lemma Checked.side_pos (h : Checked D) : 0 < val D.L := by
  have hs := h.support
  simp only [sourceCheck,Bool.and_eq_true] at hs
  exact pos_sound hs.1.1.1.1.1

lemma calc_pair (D : Table n) (i j : Fin n) :
    ‖position D i - position D j‖^2 - level D =
    val (gap (D.P i) (D.P j)) / val D.L ^ 2 := by
  have hp (x y : Plane) : ‖x-y‖^2 = (x 0-y 0)^2 + (x 1-y 1)^2 := by
    simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs]
  rw [hp]
  simp only [position,PiLp.smul_apply,smul_eq_mul,asPlane_zero,asPlane_one,level,gap,dp,diff,
    val_minus,val_plus,val_times,show val (8,0) = 8 by norm_num [val],div_eq_mul_inv,← inv_pow]
  ring

lemma calc_wall (h : Checked D) (i : Fin n) (f : Face) :
    ⟪inward f,position D i⟫ - offset f = val (wallGap D.L (D.P i) f) / val D.L := by
  have hp := h.side_pos.ne'
  rw [inner_inward,offset,wallGap]
  split <;> simp only [position,PiLp.smul_apply,smul_eq_mul,val_minus,axis_eq] <;>
    field_simp <;> ring

lemma calc_edge_row (h : Checked D) (v : Velocity n) (i j : Fin n) :
    test D.P v (.edge i j) = val D.L * row (M D) v i j := by
  have hp := h.side_pos.ne'
  simp only [test,form,diff,val_minus,row,M,model,inner_plane,position,
    PiLp.smul_apply,smul_eq_mul,asPlane_zero,asPlane_one]
  field_simp
  ring

lemma calc_move (D : Table n) (u : Data n) (i j : Fin n) :
    test D.P (move u) (.edge i j) =
      val (dp (diff (D.P i) (D.P j)) (diff (u i) (u j))) := by
  simp only [test,form,move,asPlane_zero,asPlane_one,dp,diff,val_minus,val_plus,val_times]
  ring

lemma Checked.pair_gap (h : Checked D) {i j : Fin n} (hne : i ≠ j) :
    nn (gap (D.P i) (D.P j)) := by
  have he := contacts h.contact i j
  simp only [contactCheck,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at he
  exact (he.resolve_left hne).1

lemma Checked.side_gap (h : Checked D) (i : Fin n) (f : Face) :
    nn (wallGap D.L (D.P i) f) := by
  have he := sides h.wall i f
  simp only [sideCheck,Bool.and_eq_true] at he
  exact he.1

lemma Checked.feasible (h : Checked D) : RealFeas inward offset (level D) (position D) 0 := by
  constructor
  · intro i j hne
    rw [add_zero,← sub_nonneg,calc_pair]
    exact div_nonneg (nn_sound (h.pair_gap hne)) (sq_nonneg _)
  intro i f
  rw [← sub_nonneg,calc_wall h]
  exact div_nonneg (nn_sound (h.side_gap i f)) h.side_pos.le

lemma Checked.inside (h : Checked D) (i : Fin n) (a : Fin 2) :
    0 ≤ position D i a ∧ position D i a ≤ 1 := by
  have hl := h.feasible.2 i (a,false)
  have hu := h.feasible.2 i (a,true)
  rw [inner_inward] at hl hu
  simpa [offset] using And.intro hl hu

lemma Checked.edge_iff (h : Checked D) (i j : Fin n) :
    (start D).graph.Adj i j ↔ raw D.P D.L (.edge i j) := by
  change i ≠ j ∧ ‖position D i-position D j‖^2 = level D ↔ _
  simp only [raw,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  apply and_congr_right
  intro hne
  rw [← sub_eq_zero,calc_pair,div_eq_zero_iff]
  simp only [ne_of_gt (sq_pos_of_pos h.side_pos),or_false]
  exact eq_zero_iff (h.pair_gap hne)

lemma Checked.wall_iff (h : Checked D) (i : Fin n) (f : Face) :
    (start D).walls i f ↔ raw D.P D.L (.side i f) := by
  change ⟪inward f,position D i⟫ = offset f ↔ _
  simp only [raw,beq_iff_eq]
  rw [← sub_eq_zero,calc_wall h,div_eq_zero_iff]
  simp only [h.side_pos.ne',or_false]
  exact eq_zero_iff (h.side_gap i f)

def Present (S : State (Fin n) Face) : Test n → Prop
  | .edge i j => S.graph.Adj i j
  | .side i f => S.walls i f

lemma Checked.present (h : Checked D) {e : Test n} (he : raw D.P D.L e) : Present (start D) e := by
  cases e with
  | edge i j => exact (h.edge_iff i j).mpr he
  | side i f => exact (h.wall_iff i f).mpr he

lemma Checked.eval_nonneg (h : Checked D) {S : State (Fin n) Face} {v : Velocity n}
    (hv : Admissible (M D) S v) {e : Test n} (he : Present S e) : 0 ≤ test D.P v e := by
  cases e with
  | edge i j =>
    rw [calc_edge_row h]
    exact mul_nonneg h.side_pos.le (hv.1 i j he)
  | side i f => exact hv.2 i f he

lemma Checked.vanish0 (h : Checked D) {v : Velocity n} (hv : Admissible (M D) (start D) v) :
    Vanish D.P v D.first := by
  have hs := h.support
  simp only [sourceCheck,Bool.and_eq_true] at hs
  apply stress_sound h.stress0
  intro q hq
  exact h.eval_nonneg hv (h.present (List.all_eq_true.mp hs.1.1.1.1.2 q hq))

lemma Checked.remains (h : Checked D) {q : Q × Test n} (hq : q ∈ D.second) :
    Present (nextState D) q.2 := by
  have hs := h.support
  simp only [sourceCheck,Bool.and_eq_true] at hs
  obtain ⟨he,hm⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hs.1.1.1.2 q hq)
  have h0 := h.present he
  cases eq : q.2 with
  | edge i j =>
    rw [eq] at hm h0
    obtain ⟨hi,hj⟩ := Bool.and_eq_true_iff.mp hm
    refine ⟨h0,fun v hv => ?_⟩
    exact (h.fixed v (h.vanish0 hv) i hi).trans (h.fixed v (h.vanish0 hv) j hj).symm
  | side i f =>
    rw [eq] at hm h0
    refine ⟨h0,fun v hv => ?_⟩
    rw [h.fixed v (h.vanish0 hv) i hm,(M D).wall_zero]

lemma Checked.vanish1 (h : Checked D) {v : Velocity n} (hv : Admissible (M D) (nextState D) v) :
    Vanish D.P v D.second :=
  stress_sound h.stress1 (fun _ hq => h.eval_nonneg hv (h.remains hq))

lemma Checked.forced1 (h : Checked D) :
    (nextState D).graph.Adj D.stay.1 D.stay.2 ∧
      Forced (M D) (nextState D) D.stay.1 D.stay.2 := by
  have hs := h.support
  simp only [sourceCheck,Bool.and_eq_true] at hs
  obtain ⟨q,hq,he⟩ := List.any_eq_true.mp hs.2
  have e : q.2 = .edge D.stay.1 D.stay.2 := of_decide_eq_true he
  have he' := h.remains hq
  rw [e] at he'
  refine ⟨he',fun v hv => ?_⟩
  have ht := h.vanish1 hv q hq
  rw [e,calc_edge_row h] at ht
  exact (mul_eq_zero.mp ht).resolve_left h.side_pos.ne'

end Separation.Fourth
end
