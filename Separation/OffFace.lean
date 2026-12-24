import Separation.Terminal

/-! # Arbitrary competitors, including motion off the designated edges -/
noncomputable section
namespace Separation.Path
open Filter Topology Finset Family Family.Collapse
open scoped RealInnerProductSpace
variable {d i j : ℕ}

def disp (x : Tuple d) (i : ℕ) := if hi : i ≤ d then x ⟨i,Nat.lt_succ_of_le hi⟩ - vertex d i else 0
def coord (x : Tuple d) (i : ℕ) : ℝ := if i = 0 then 0 else ⟪dir d i,disp x i⟫
def remVec (x : Tuple d) (i : ℕ) := disp x i - coord x i • dir d i

def defect (x : Tuple d) : ℕ → ℝ
  | 0 => 0
  | i+1 => ⟪-edge d i,disp x (i+1)⟫ + if i = 0 then ⟪edge d 0,disp x 0⟫ else 0

def axis (x : Tuple d) (i : ℕ) :=
  (-coord x i) • edge d i + coord x (i+1) • dir d (i+1)

lemma disp_eq (x : Tuple d) (hi : i ≤ d) : disp x i = x ⟨i,Nat.lt_succ_of_le hi⟩ - vertex d i := dif_pos hi

lemma disp_lim {α : Type*} {l : Filter α} {x : α → Tuple d}
    (hx : Tendsto x l (𝓝 (base d))) (hi : i ≤ d) :
    Tendsto (fun a => disp (x a) i) l (𝓝 0) := by
  simp only [disp_eq _ hi]
  simpa [base] using (tendsto_pi_nhds.mp hx ⟨i,Nat.lt_succ_of_le hi⟩).sub_const (vertex d i)

lemma coord_lim {α : Type*} {l : Filter α} {x : α → Tuple d}
    (hx : Tendsto x l (𝓝 (base d))) (hi : i ≤ d) :
    Tendsto (fun a => coord (x a) i) l (𝓝 0) := by
  unfold coord
  by_cases he : i = 0
  · simp only [if_pos he];exact tendsto_const_nhds
  simp only [if_neg he]
  simpa using (tendsto_const_nhds (x := dir d i)).inner (disp_lim hx hi)

structure Bounds (d : ℕ) (C : ℝ) : Prop where
  pos : 0 < C
  along : ∀ x : Tuple d, InPoly x → ∀ i ≤ d, 0 ≤ coord x i
  nonneg : ∀ x : Tuple d, InPoly x → ∀ i ≤ d, 0 ≤ defect x i
  first : ∀ x : Tuple d, InPoly x → ‖remVec x 0‖ ≤ C * defect x 1
  rest : ∀ x : Tuple d, InPoly x → ∀ i < d, ‖remVec x (i+1)‖ ≤ C * defect x (i+1)

lemma bound_exists (hd : 2 ≤ d) : ∃ C, Bounds d C := by
  obtain ⟨C,hC,hfirst,hrest⟩ := faces hd
  have h0 (x : Tuple d) (hx : InPoly x) :
      0 ≤ ⟪edge d 0,disp x 0⟫ ∧ ‖disp x 0‖ ≤ C * ⟪edge d 0,disp x 0⟫ := by
    rw [disp_eq _ (Nat.zero_le d)]
    exact hfirst _ (hx _)
  have ha (x : Tuple d) (hx : InPoly x) (i) (hi : i < d) :
      0 ≤ ⟪edge d i,disp x i⟫ := by
    rw [disp_eq _ hi.le]
    exact (hrest i hi _ (hx _)).1
  have hb (x : Tuple d) (hx : InPoly x) (i) (hi : i < d) :
      0 ≤ ⟪-edge d i,disp x (i+1)⟫ ∧
      ‖remVec x (i+1)‖ ≤ C * ⟪-edge d i,disp x (i+1)⟫ := by
    simp only [remVec,coord,Nat.succ_ne_zero,if_false,disp_eq _ hi]
    exact (hrest i hi _ (hx _)).2
  refine ⟨C,hC,?_,?_,?_,?_⟩
  · intro x hx i hi
    unfold coord dir
    split
    · exact le_rfl
    split
    next he =>
      subst i
      rw [disp_eq _ le_rfl,← sub_sub_sub_cancel_right _ _ (vertex d (d-2+1)),inner_sub_right]
      have he : vertex d d - vertex d (d-2+1) = edge d (d-2+1) := by
        unfold edge;rw [show d-2+1+1 = d by omega]
      rw [he,inner_neg_left (edge d (d-2)) (edge d (d-2+1)),gram (by omega) (by omega)]
      have hh := (hrest (d-2) (by omega) _ (hx ⟨d,Nat.lt_succ_self d⟩)).2.1
      split_ifs <;> first | omega | linarith
    exact ha x hx _ (by omega)
  · intro x hx i hi
    cases i with
    | zero => exact le_rfl
    | succ i =>
      rw [defect]
      exact add_nonneg (hb x hx _ hi).1 (by split;exact (h0 x hx).1;exact le_rfl)
  · intro x hx
    simp only [remVec,coord,if_true,zero_smul,sub_zero,defect]
    exact (h0 x hx).2.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (hb x hx 0 (by omega)).1) hC.le)
  intro x hx i hi
  rw [defect]
  exact (hb x hx _ hi).2.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (by split;exact (h0 x hx).1;exact le_rfl)) hC.le)

lemma axial (x : Tuple d) (hi : i < d) :
    ⟪edge d i,disp x (i+1) - disp x i⟫ = -coord x i - defect x (i+1) := by
  rw [inner_sub_right,defect,inner_neg_left,coord,dir,if_neg hi.ne]
  by_cases h : i = 0 <;> simp [h] <;> ring

lemma edge_error {C : ℝ} (hc : Bounds d C) {x : Tuple d} (hx : InPoly x) (hi : i < d) :
    ‖(disp x (i+1) - disp x i) - axis x i‖ ≤ 2*C * (defect x i + defect x (i+1)) := by
  have h : disp x (i+1) - disp x i - axis x i = remVec x (i+1) - remVec x i := by
    unfold remVec axis
    rw [show dir d i = edge d i by simp [dir,hi.ne],neg_smul]
    abel
  rw [h]
  apply (norm_sub_le _ _).trans
  have hn := mul_nonneg hc.pos.le (hc.nonneg x hx _ hi)
  have hp := mul_nonneg hc.pos.le (hc.nonneg x hx _ hi.le)
  have he := hc.rest x hx i hi
  cases i with
  | zero => linarith [hc.first x hx]
  | succ i => linarith [hc.rest x hx i (by omega)]

private lemma sq_bound {u v : Space d} {C σ r : ℝ} (hr : 0 ≤ r)
    (he : ‖u-v‖ ≤ 2*C*r) (hs : (‖u‖+‖v‖)*(2*C) < σ) : ‖u‖^2 ≤ ‖v‖^2 + σ*r := by
  have h := mul_le_mul_of_nonneg_left ((norm_sub_norm_le _ _).trans he)
    (add_nonneg (norm_nonneg u) (norm_nonneg v))
  linarith only [h,mul_le_mul_of_nonneg_right hs.le hr]

lemma length_bound (hd : 2 ≤ d) {C σ h : ℝ} (hc : Bounds d C)
    {x : Tuple d} (hx : Admissible (1+h) x) (hi : i < d)
    (hp : 0 < h) (hs : (‖disp x (i+1) - disp x i‖ + ‖axis x i‖)*(2*C) < σ) :
    (1+h)^2 ≤ (1-coord x i)^2 + coord x (i+1)^2 -
      2*(1-coord x i)*defect x (i+1) + σ*(defect x i + defect x (i+1)) := by
  have h1 := hx.2 ⟨i+1,Nat.succ_lt_succ hi⟩ ⟨i,Nat.lt_succ_of_le hi.le⟩ (by simp)
  have eq : x ⟨i+1,Nat.succ_lt_succ hi⟩ - x ⟨i,Nat.lt_succ_of_le hi.le⟩ = edge d i + (disp x (i+1) - disp x i) := by
    rw [disp_eq _ hi,disp_eq _ hi.le,edge];abel
  have h2 := pow_le_pow_left₀ (by linarith : 0 ≤ 1+h) h1 2
  rw [eq,norm_add_sq_real,edge_norm hi,axial x hi] at h2
  have hb := sq_bound (add_nonneg (hc.nonneg x hx.1 _ hi.le) (hc.nonneg x hx.1 _ hi))
    (edge_error hc hx.1 hi) hs
  unfold axis at hb
  rw [two_dirs hd hi,neg_sq] at hb
  linarith only [h2,hb,mul_nonneg (hc.along x hx.1 i hi.le) (hc.nonneg x hx.1 _ hi)]

end Separation.Path
