import Separation.Fourth19Square
import Separation.Maxima

/-! # Realization of the normalized nineteen-point test in the Euclidean model -/
noncomputable section
namespace Separation.Fourth19
open Separation.Fourth Separation.Deletion
open scoped RealInnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

abbrev Physical := Site → Plane
def physical (w : Vel ℝ) : Physical :=
  fun i => WithLp.toLp 2 ![(w i).1,Real.sqrt 3 * (w i).2]

@[simp] lemma physical_x (w : Vel ℝ) (i : Site) : physical w i 0 = (w i).1 := rfl
@[simp] lemma physical_y (w : Vel ℝ) (i : Site) :
    physical w i 1 = Real.sqrt 3 * (w i).2 := rfl

lemma same (w : Vel ℝ) (i j : Site) :
    physical w i = physical w j ↔ w i = w j := by
  constructor
  · intro h
    exact Prod.ext (congrArg (fun x : Plane => x 0) h) ((mul_right_inj' c_pos.ne').mp
      (show Real.sqrt 3 * (w i).2 = Real.sqrt 3 * (w j).2 from
        congrArg (fun x : Plane => x 1) h))
  · intro h
    simp [physical,h]

lemma physical_onto (v : Physical) : ∃ w, v = physical w := by
  refine ⟨fun i => (v i 0, v i 1 / Real.sqrt 3),?_⟩
  funext i
  ext j
  fin_cases j
  · exact rfl
  · exact (mul_div_cancel₀ _ c_pos.ne').symm

def factor : Kind → ℝ
  | .x => 2
  | .y => 2 * Real.sqrt 3
  | .up | .down | .bottom | .top => Real.sqrt 3
  | _ => 1

lemma factor_pos (k : Kind) : 0 < factor k := by
  cases k <;> simp [factor]

lemma pair_value {e : Row} (he : initial e) (hne : e.i ≠ e.j) (w : Vel ℝ) :
    row model (physical w) e.i e.j = (val side)⁻¹ * factor e.kind * e.eval w := by
  have hx := (pair_facts he hne).2.2
  have hk := (pair_facts he hne).1
  have eq : row model (physical w) e.i e.j =
      (val side)⁻¹ * (val (diff (points e.j) (points e.i)).1 *
        ((w e.j).1 - (w e.i).1) + val (diff (points e.j) (points e.i)).2 *
        (Real.sqrt 3 * ((w e.j).2 - (w e.i).2))) := by
    simp only [row,model,Geometry.model,inner_plane,X,PiLp.smul_apply,smul_eq_mul,
      asPlane_zero,asPlane_one,physical_x,physical_y,diff,val_minus]
    ring
  rw [eq,hx]
  cases h : e.kind <;>
    simp [h,pairKind] at hk
  all_goals norm_num [Row.eval,h,shape,factor,val]
  all_goals ring_nf
  all_goals rw [c_sq]
  all_goals ring_nf
  all_goals simp

lemma wall_value {e : Row} (he : initial e) (heq : e.i = e.j) (w : Vel ℝ) :
    model.wall (face e.kind) (physical w e.i) = factor e.kind * e.eval w := by
  have hk := (face_facts he heq).1
  change ⟪inward (face e.kind),physical w e.i⟫ = _
  rw [inner_inward]
  cases h : e.kind <;> simp [h,pairKind] at hk
  all_goals simp [face,Row.eval,h,factor]

lemma linked_value {e : Row} {i j : Site} (he : initial e) (hne : i ≠ j)
    (h : linked e i j) (w : Vel ℝ) :
    row model (physical w) i j = (val side)⁻¹ * factor e.kind * e.eval w := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact pair_value he hne w
  · rw [row_symm]
    exact pair_value he hne.symm w

lemma linked_ne {e : Row} {i j : Site} (h : linked e i j) (hne : i ≠ j) :
    e.i ≠ e.j := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hne
  · exact hne.symm

def subrows (A : Row → Prop) := ∀ e, A e → initial e

variable {A : Row → Prop}

lemma cone_iff (hA : subrows A) (w : Vel ℝ) :
    Admissible model (state A) (physical w) ↔ admissible A w := by
  constructor
  · intro h e he
    by_cases hs : e.i = e.j
    · have ht := h.2 e.i (face e.kind) ⟨e,he,rfl,hs.symm,rfl⟩
      rw [wall_value (hA e he) hs] at ht
      exact nonneg_of_mul_nonneg_right ht (factor_pos _)
    · have ht := h.1 e.i e.j ⟨hs,e,he,.inl ⟨rfl,rfl⟩⟩
      rw [pair_value (hA e he) hs] at ht
      exact nonneg_of_mul_nonneg_right ht (mul_pos (inv_pos.mpr side_pos) (factor_pos _))
  · intro h
    constructor
    · rintro i j ⟨hne,e,he,hij⟩
      rw [linked_value (hA e he) hne hij]
      exact mul_nonneg (mul_pos (inv_pos.mpr side_pos) (factor_pos _)).le (h e he)
    · rintro i f ⟨e,he,rfl,hj,rfl⟩
      rw [wall_value (hA e he) hj.symm]
      exact mul_nonneg (factor_pos _).le (h e he)

lemma retain_pair (hA : subrows A) {e : Row} {i j : Site}
    (h : linked e i j) (hne : i ≠ j) :
    Retained model (state A) i j ↔ ∀ w : Vel ℝ, admissible A w → e.retain w := by
  simp only [Row.retain, if_neg (linked_ne h hne)]
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · constructor
    · exact fun a w hw => (same w _ _).mp (a _ ((cone_iff hA w).mpr hw))
    · intro a v hv
      obtain ⟨w,rfl⟩ := physical_onto v
      exact (same w _ _).mpr (a _ ((cone_iff hA w).mp hv))
  · constructor
    · exact fun a w hw => (same w _ _).mp (a _ ((cone_iff hA w).mpr hw)).symm
    · intro a v hv
      obtain ⟨w,rfl⟩ := physical_onto v
      exact ((same w _ _).mpr (a _ ((cone_iff hA w).mp hv))).symm

lemma retain_side (hA : subrows A) {e : Row} {i : Site} {f : Face}
    (he : A e) (h : onSide e i f) :
    (∀ v, Admissible model (state A) v → model.wall f (v i) = 0) ↔
    ∀ w : Vel ℝ, admissible A w → e.retain w := by
  rcases h with ⟨rfl,hj,rfl⟩
  simp only [Row.retain, if_pos hj.symm]
  constructor
  · intro a w hw
    have ht := a _ ((cone_iff hA w).mpr hw)
    rw [wall_value (hA _ he) hj.symm] at ht
    exact (mul_eq_zero.mp ht).resolve_left (factor_pos _).ne'
  · intro a v hv
    obtain ⟨w,rfl⟩ := physical_onto v
    rw [wall_value (hA _ he) hj.symm,a _ ((cone_iff hA w).mp hv), mul_zero]

lemma state_ext {S T : State Site Face}
    (g : ∀ i j, S.graph.Adj i j ↔ T.graph.Adj i j)
    (w : ∀ i f, S.walls i f ↔ T.walls i f) : S = T := by
  have he : S.graph = T.graph := SimpleGraph.ext (funext fun i => funext fun j => propext (g i j))
  have hw : S.walls = T.walls := funext fun i => funext fun f => propext (w i f)
  cases S; cases T
  simp_all

lemma state_step (hA : subrows A) :
    step model (state A) = state (advance ℝ A) := by
  apply state_ext
  · intro i j
    constructor
    · rintro ⟨⟨hne,e,he,hij⟩,hr⟩
      exact ⟨hne,e,⟨he,(retain_pair hA hij hne).mp hr⟩,hij⟩
    · rintro ⟨hne,e,⟨he,hr⟩,hij⟩
      exact ⟨⟨hne,e,he,hij⟩,(retain_pair hA hij hne).mpr hr⟩
  · intro i f
    constructor
    · rintro ⟨⟨e,he,hs⟩,hr⟩
      exact ⟨e,⟨he,(retain_side hA he hs).mp hr⟩,hs⟩
    · rintro ⟨e,⟨he,hr⟩,hs⟩
      exact ⟨⟨e,he,hs⟩,(retain_side hA he hs).mpr hr⟩

lemma not_terminal (hA : subrows A) (hp : progress ℝ A) : ¬ Terminal model (state A) := by
  obtain ⟨e,he,hne,hf,w,hw,hv⟩ := hp
  have ha : (state A).graph.Adj e.i e.j := ⟨hne,e,he,.inl ⟨rfl,rfl⟩⟩
  rintro (ho|hl)
  · apply ho _ _ ha
    intro v h
    obtain ⟨u,rfl⟩ := physical_onto v
    rw [pair_value (hA _ he) hne, hf u ((cone_iff hA u).mp h), mul_zero]
  exact hv ((retain_pair hA (.inl ⟨rfl,rfl⟩) hne).mp (hl _ _ ha) w hw)

lemma opens_stop (hA : subrows A) (hp : opens ℝ A) : OpenStop model (state A) := by
  obtain ⟨w,hw,hp⟩ := hp
  rintro i j ⟨hne,e,he,hij⟩ hf
  have ht := hf _ ((cone_iff hA w).mpr hw)
  rw [linked_value (hA _ he) hne hij] at ht
  exact (mul_pos (mul_pos (inv_pos.mpr side_pos) (factor_pos _))
    (hp e he (linked_ne hij hne))).ne ht.symm


lemma spacing_pos : 0 < spacing := by
  rw [spacing_eq]
  exact mul_pos (inv_pos.mpr side_pos) (by norm_num)

theorem feasible : Geometry.RealFeas inward offset (spacing^2) X 0 := by
  constructor
  · intro i j h
    rw [add_zero]
    exact pow_le_pow_left₀ spacing_pos.le (pair_classification i j h).1 2
  exact fun i f => (wall_classification i f).1

theorem inside (i : Site) (k : Fin 2) : 0 ≤ X i k ∧ X i k ≤ 1 := by
  have hl := feasible.2 i (k,false)
  have hu := feasible.2 i (k,true)
  rw [inner_inward] at hl hu
  simpa [offset] using And.intro hl hu

abbrev start := Geometry.active X inward offset (spacing^2)

theorem start_eq : start = state initial := by
  apply state_ext
  · intro i j
    change i ≠ j ∧ ‖X i-X j‖^2 = spacing^2 ↔ _
    constructor
    · rintro ⟨h,he⟩
      apply (pair_classification i j h).2.mp
      nlinarith [norm_nonneg (X i-X j), spacing_pos]
    · intro h
      exact ⟨h.1,congrArg (· ^ 2) ((pair_classification i j h.1).2.mpr h)⟩
  exact fun i f => (wall_classification i f).2

theorem has_contact : (Geometry.pairs start).Nonempty := by
  refine ⟨(0,3),(Geometry.mem_pairs _ _).mpr ?_⟩
  rw [start_eq]
  exact ⟨by decide,⟨0,3,.up⟩,by unfold initial; decide,.inl ⟨rfl,rfl⟩⟩

lemma iter_one : iterate model start 1 = state residual := by
  rw [iterate_succ,iterate_zero,start_eq,state_step (fun _ h => h),first_step]

lemma residual_sub : subrows residual := by
  intro e he
  rw [← first_step (R := ℝ)] at he
  exact he.1

lemma iter_two : iterate model start 2 = state (advance ℝ residual) := by
  rw [iterate_succ,iter_one,state_step residual_sub]

theorem stop_two : OpenStop model (iterate model start 2) := by
  rw [iter_two]
  exact opens_stop (fun e h => residual_sub e h.1) stage_two

theorem exact_depth : depth model start = 2 := by
  have h0 : ¬Terminal model (iterate model start 0) := by
    rw [iterate_zero,start_eq]
    exact not_terminal (fun _ h => h) stage_zero
  have h1 : ¬Terminal model (iterate model start 1) := by
    rw [iter_one]
    exact not_terminal residual_sub stage_one
  have hl : depth model start ≤ 2 :=
    le_of_not_gt (fun hh => before_depth model start hh (.inl stop_two))
  have h := terminal_depth model start
  interval_cases hh : depth model start
  · exact (h0 h).elim
  · exact (h1 h).elim
  · rfl

theorem exact_rounds : Geometry.rounds inward offset (spacing^2) X = 2 := exact_depth

theorem on_trace : X ∈ Geometry.Trace inward offset (spacing^2) := by
  refine (Geometry.mem_trace_iff X inward offset _).mpr ⟨feasible,?_⟩
  apply (openStop_iff_core_empty model start).mp
  rw [exact_depth]
  exact stop_two

end Separation.Fourth19
