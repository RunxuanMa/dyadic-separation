import Separation.Fourth19
import Separation.Fourth16Arithmetic
import Separation.Geometry

/-!
# Physical square, all 171 pair comparisons and 76 wall comparisons

Coordinates before division by the side length are in ℤ[√3].
The row list is checked in both directions against the exact contacts.
-/
namespace Separation.Fourth19
open Separation.Fourth Separation.Deletion
open scoped RealInnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def side : Q := (4,2)
def points (i : Site) : Point :=
  match i.val with
  | 0 => ((0, 0), (1, 0))
  | 1 => ((0, 0), (1, 2))
  | 2 => ((0, 0), (3, 2))
  | 3 => ((0, 1), (0, 0))
  | 4 => ((0, 1), (2, 2))
  | 5 => ((0, 1), (4, 2))
  | 6 => ((1, 0), (1, 1))
  | 7 => ((1, 1), (0, 1))
  | 8 => ((1, 1), (2, 1))
  | 9 => ((2, 1), (4, 2))
  | 10 => ((3, 1), (0, 1))
  | 11 => ((3, 1), (2, 1))
  | 12 => ((3, 2), (1, 1))
  | 13 => ((4, 1), (0, 0))
  | 14 => ((4, 1), (2, 2))
  | 15 => ((4, 1), (4, 2))
  | 16 => ((4, 2), (1, 0))
  | 17 => ((4, 2), (1, 2))
  | _ => ((4, 2), (3, 2))

def face : Kind → Face
  | .left => (0,false)
  | .right => (0,true)
  | .bottom => (1,false)
  | _ => (1,true)

def linked (e : Row) (i j : Site) : Prop :=
  (e.i = i ∧ e.j = j) ∨ (e.i = j ∧ e.j = i)
instance (e : Row) (i j : Site) : Decidable (linked e i j) := by unfold linked; infer_instance

def onSide (e : Row) (i : Site) (f : Face) : Prop :=
  e.i = i ∧ e.j = i ∧ face e.kind = f
instance (e : Row) (i : Site) (f : Face) : Decidable (onSide e i f) := by
  unfold onSide; infer_instance

def sqGap (i j : Site) : Q :=
  let d := diff (points j) (points i)
  minus (dp d d) (4,0)

def pairOK (i j : Site) : Bool :=
  decide (i = j) || pos (sqGap i j) ||
    ((sqGap i j == (0,0)) && allRows.any (fun e => decide (linked e i j)))

def sideOK (i : Site) (f : Face) : Bool :=
  let g := wallGap side (points i) f
  pos g || ((g == (0,0)) && allRows.any (fun e => decide (onSide e i f)))

def shape (k : Kind) : Point :=
  match k with
  | .x => ((2,0),(0,0))
  | .y => ((0,0),(2,0))
  | .up => ((0,1),(-1,0))
  | .down => ((0,1),(1,0))
  | .rise => ((1,0),(0,-1))
  | .fall => ((1,0),(0,1))
  | _ => ((0,0),(0,0))

def pairKind : Kind → Bool
  | .left | .right | .bottom | .top => false
  | _ => true

def rowOK (e : Row) : Bool :=
  if e.i = e.j then
    !(pairKind e.kind) && (wallGap side (points e.i) (face e.kind) == (0,0))
  else pairKind e.kind && (sqGap e.i e.j == (0,0)) &&
    (diff (points e.j) (points e.i) == shape e.kind)

theorem checked_pairs : ∀ i j, pairOK i j := by decide +kernel
theorem checked_faces : ∀ i f, sideOK i f := by decide +kernel
theorem checked_rows : allRows.all rowOK := by decide +kernel

def state (A : Row → Prop) : State Site Face where
  graph := {
    Adj := fun i j => i ≠ j ∧ ∃ e, A e ∧ linked e i j
    symm := by
      rintro i j ⟨h,e,he,hij⟩
      exact ⟨h.symm,e,he,Or.symm hij⟩
    loopless := fun _ h => h.1 rfl }
  walls := fun i f => ∃ e, A e ∧ onSide e i f

lemma pair_facts {e : Row} (he : initial e) (hne : e.i ≠ e.j) :
    pairKind e.kind ∧ sqGap e.i e.j = (0,0) ∧
    diff (points e.j) (points e.i) = shape e.kind := by
  have h := List.all_eq_true.mp checked_rows e he
  simpa [rowOK,hne,and_assoc] using h

lemma face_facts {e : Row} (he : initial e) (heq : e.i = e.j) :
    pairKind e.kind = false ∧ wallGap side (points e.i) (face e.kind) = (0,0) := by
  have h := List.all_eq_true.mp checked_rows e he
  simpa [rowOK,heq] using h

noncomputable section

def X (i : Site) : Plane := (val side)⁻¹ • asPlane (points i)
def spacing : ℝ := 2 - Real.sqrt 3
abbrev model := Geometry.model X inward

lemma side_pos : 0 < val side := pos_sound (by decide)
lemma c_pos : 0 < Real.sqrt 3 := by positivity
lemma c_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
lemma spacing_eq : spacing = (val side)⁻¹ * 2 := by
  rw [inv_mul_eq_div, eq_div_iff side_pos.ne']
  norm_num [spacing,side,val]
  nlinarith [c_sq]

theorem wall_classification (i : Site) (f : Face) :
    offset f ≤ ⟪inward f, X i⟫ ∧
    (⟪inward f, X i⟫ = offset f ↔ (state initial).walls i f) := by
  have eq : val (wallGap side (points i) f) =
      val side * (⟪inward f, X i⟫ - offset f) := by
    rw [inner_inward, wallGap, offset, X]
    split <;> simp [val_minus, axis_eq, PiLp.smul_apply, smul_eq_mul]
    all_goals field_simp [side_pos.ne'] <;> ring
  have h := checked_faces i f
  simp only [sideOK,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    List.any_eq_true,decide_eq_true_eq] at h
  have hf : (state initial).walls i f → wallGap side (points i) f = (0,0) := by
    rintro ⟨e,he,hi,hj,rfl⟩
    subst i
    exact (face_facts he hj.symm).2
  rcases h with h|⟨h,hi⟩
  · have hw := pos_sound h
    rw [eq] at hw
    have hp := sub_pos.mp (pos_of_mul_pos_right hw side_pos.le)
    refine ⟨hp.le,iff_of_false hp.ne' ?_⟩
    intro he
    have hz := pos_sound h
    rw [hf he,val_zero] at hz
    exact lt_irrefl _ hz
  · rw [h,val_zero] at eq
    have hz := sub_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_left side_pos.ne')
    exact ⟨hz.ge,iff_of_true hz hi⟩

lemma gap_value (i j : Site) :
    val (sqGap i j) = ‖asPlane (points j) - asPlane (points i)‖ ^ 2 - 4 := by
  rw [← real_inner_self_eq_norm_sq,inner_plane]
  simp [sqGap,dp,diff,val_minus]
  norm_num [val]

theorem pair_classification (i j : Site) (hne : i ≠ j) :
    spacing ≤ ‖X i - X j‖ ∧
    (‖X i - X j‖ = spacing ↔ (state initial).graph.Adj i j) := by
  have hd := checked_pairs i j
  simp only [pairOK,hne,decide_false,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,
    beq_iff_eq,List.any_eq_true,decide_eq_true_eq] at hd
  have hf : (state initial).graph.Adj i j → val (sqGap i j) = 0 := by
    rintro ⟨_,e,he,⟨hi,hj⟩|⟨hi,hj⟩⟩
    · subst i j
      rw [(pair_facts he hne).2.1,val_zero]
    · subst i j
      have hh := gap_value e.i e.j
      rw [(pair_facts he hne.symm).2.1,val_zero] at hh
      rw [gap_value,norm_sub_rev]; exact hh.symm
  rw [norm_sub_rev, X, X, ← smul_sub, norm_smul_of_nonneg (inv_nonneg.mpr side_pos.le),
      spacing_eq]
  have hpos := inv_pos.mpr side_pos
  rw [mul_le_mul_iff_right₀ hpos, mul_right_inj' hpos.ne']
  rcases hd with h|⟨h,hi⟩
  · have hw := pos_sound h
    rw [gap_value] at hw
    have hl : 2 < ‖asPlane (points j) - asPlane (points i)‖ := by
      nlinarith [norm_nonneg (asPlane (points j) - asPlane (points i))]
    exact ⟨hl.le,iff_of_false hl.ne' (fun he => (pos_sound h).ne' (hf he))⟩
  · have hh := gap_value i j
    rw [h,val_zero] at hh
    have ht : ‖asPlane (points j) - asPlane (points i)‖ = 2 := by
      nlinarith [norm_nonneg (asPlane (points j) - asPlane (points i))]
    exact ⟨ht.ge,iff_of_true ht ⟨hne,hi⟩⟩

end
end Separation.Fourth19
