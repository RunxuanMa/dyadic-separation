import Separation.Fourth16JetData
import Separation.Fourth16JetForm

/-! # An attaining jet. Every terminal residual contact is tight. -/
noncomputable section
namespace Separation.Fourth.Example16
open Deletion Geometry
open scoped RealInnerProductSpace
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

abbrev ell := val data.L
def qOpt : ℝ := Real.sqrt ((3 + Real.sqrt 3)/320)
def tOpt : ℝ := Real.sqrt (12*qOpt/ell)
def terminal : Motion := (ell/120) • move W
lemma ell_pos : 0 < ell := checked.side_pos
lemma q_pos : 0 < qOpt := by unfold qOpt; positivity
lemma q_sq : qOpt^2 = (3 + Real.sqrt 3)/320 := Real.sq_sqrt (by positivity)
lemma t_pos : 0 < tOpt := Real.sqrt_pos.mpr (div_pos (mul_pos (by norm_num) q_pos) ell_pos)
lemma t_sq : tOpt^2 = 12*qOpt/ell := Real.sq_sqrt (div_pos (mul_pos (by norm_num) q_pos) ell_pos).le

def edgeValue (u : Data 16) (i j : V) :=
  dp (diff (data.P i) (data.P j)) (diff (u i) (u j))
def relSq (u : Data 16) (i j : V) :=
  dp (diff (u i) (u j)) (diff (u i) (u j))

lemma lowcheck : ∀ i j : V, raw data.P data.L (.edge i j) →
    nn (plus (edgeValue Z i j) (12,0)) := by decide +kernel
lemma exactcheck : ∀ i j : V, raw data.P data.L (.edge i j) → i ≠ 5 → j ≠ 5 →
    nn (edgeValue Z i j) ∧
    plus (times (16,0) (edgeValue W i j)) (times (9,3) (relSq Z i j)) = (960,0) := by
  decide +kernel
lemma facecheck : ∀ i : V, ∀ a : Fin 2, ∀ b : Bool, raw data.P data.L (.side i (a,b)) →
    wallDir (Z i) (a,b) = (0,0) ∧ wallDir (W i) (a,b) = (0,0) := by decide +kernel

lemma rawTest (u : Data 16) (i j : V) :
    val (edgeValue u i j) = test data.P (move u) (.edge i j) :=
  (calc_move data u i j).symm

lemma rawNorm (u : Data 16) (i j : V) :
    val (relSq u i j) = ‖move u i - move u j‖^2 := by
  unfold move relSq
  rw [← asPlane_diff]
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs,dp]
  ring

lemma wall_zero {i : V} {f : Face} (hw : S0.walls i f) :
    (M data).wall f (move Z i) = 0 ∧ (M data).wall f (move W i) = 0 := by
  rcases f with ⟨a,b⟩
  obtain ⟨hz,hw'⟩ := facecheck i a b ((checked.wall_iff _ _).mp hw)
  change ⟪inward (a,b),asPlane (Z i)⟫ = 0 ∧ ⟪inward (a,b),asPlane (W i)⟫ = 0
  rw [← val_wallDir,← val_wallDir,hz,hw',val_zero]
  exact ⟨rfl,rfl⟩

lemma Z_ok : Admissible (M data) S1 (move Z) := by
  constructor
  · intro i j he
    obtain ⟨hi,hj⟩ := (retained_at_zero he.1).mp he.2
    have h := nn_sound (exactcheck i j ((checked.edge_iff i j).mp he.1) hi hj).1
    rw [rawTest,calc_edge_row checked] at h
    exact nonneg_of_mul_nonneg_right h checked.side_pos
  exact fun _ _ h => (wall_zero h.1).1.ge

lemma scale_adm {S : St} {v : Motion} (h : Admissible (M data) S v) {c : ℝ} (hc : 0 ≤ c) :
    Admissible (M data) S (c • v) := by
  have hu := (cone_iff X inward S _).mpr h
  apply (cone_iff X inward S _).mp
  constructor
  · intro e he
    rw [map_smul,smul_eq_mul]
    exact mul_nonneg hc (hu.1 _ he)
  intro e he
  rw [map_smul,smul_eq_mul]
  exact mul_nonneg hc (hu.2 _ he)

lemma terminal_ok : Admissible (M data) S2 terminal := by
  apply scale_adm (c := ell/120) _ (div_nonneg ell_pos.le (by norm_num))
  exact ⟨fun i j he => (checked.empty_after_two i j he).elim,
    fun _ _ he => (wall_zero he.1.1).2.ge⟩

lemma exact_last {i j : V} (he : S1.graph.Adj i j) :
    A X (i,j) terminal + qOpt^2 * ‖move Z i - move Z j‖^2 = 1 := by
  obtain ⟨hi,hj⟩ := (retained_at_zero he.1).mp he.2
  have e := congrArg val (exactcheck i j ((checked.edge_iff i j).mp he.1) hi hj).2
  rw [val_plus,val_times,val_times,rawTest,rawNorm,
    show val (16,0) = 16 by norm_num [val],show val (9,3) = 9+3*Real.sqrt 3 by norm_num [val],
    show val (960,0) = 960 by norm_num [val]] at e
  have hh : A X (i,j) terminal = test data.P (move W) (.edge i j) / 60 := by
    rw [terminal,map_smul,smul_eq_mul,A_as_test]
    change ell / 120 * (2 / ell * _) = _
    have h := ell_pos.ne'
    field_simp
    ring
  rw [hh,q_sq]
  linarith only [e]

lemma U_sq : ‖move data.u 5‖^2 = 2 := by
  change ‖asPlane ((1,0),(1,0))‖^2 = 2
  norm_num [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs,val]

lemma flex_sq {i j : V} (he : S0.graph.Adj i j) (hn : ¬ Retained (M data) S0 i j) (t : ℝ) :
    ‖(t • move data.u) i - (t • move data.u) j‖^2 = 2*t^2 := by
  rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  rw [retained_at_zero he] at hn
  by_cases hi : i = 5
  · subst i
    rw [fixed checked.first_motion (Ne.symm he.1),sub_zero,U_sq,mul_comm]
  have hj : j = 5 := by_contra fun hj => hn ⟨hi,hj⟩
  rw [fixed checked.first_motion hi,hj,zero_sub,norm_neg,U_sq,mul_comm]

lemma trial : Form (tOpt • move data.u) (qOpt • move Z) terminal := by
  refine ⟨scale_adm checked.first_motion t_pos.le,scale_adm Z_ok q_pos.le,terminal_ok,?_,?_⟩
  · intro i j he hn _
    have h := nn_sound (lowcheck i j ((checked.edge_iff _ _).mp he))
    rw [val_plus,rawTest,show val (12,0) = 12 by norm_num [val]] at h
    rw [flex_sq he hn,map_smul,smul_eq_mul,A_as_test,t_sq]
    have hp := mul_nonneg (div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) q_pos.le)
      checked.side_pos.le) h
    unfold ell
    simp only [div_eq_mul_inv]
    simp only [div_eq_mul_inv] at hp
    linarith only [hp]
  intro i j he _ _
  rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  exact (exact_last he).ge

end Separation.Fourth.Example16
end
