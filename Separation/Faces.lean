import Separation.Polytope

/-! # Supporting faces and uniform linear error bounds -/
noncomputable section
namespace Separation.Path
open Filter Topology Finset Family Family.Collapse
open scoped RealInnerProductSpace
variable {d i j : ℕ}

def dir (d i : ℕ) : Space d := if i = d then -edge d (d-2) else edge d i

lemma dir_norm (hd : 2 ≤ d) (hi : i ≤ d) : ‖dir d i‖ = 1 := by
  unfold dir
  split
  · rw [norm_neg,edge_norm (by omega)]
  exact edge_norm (by omega)

lemma orth (hd : 2 ≤ d) (hi : i < d) : ⟪edge d i,dir d (i+1)⟫ = 0 := by
  unfold dir
  split
  · rw [inner_neg_right,gram hi (by omega)]
    split_ifs <;> first | omega | norm_num
  rw [gram hi (by omega)]
  split_ifs <;> first | omega | rfl

lemma extra_face (hd : 2 ≤ d) (hi : i < d) :
    0 < ⟪edge d i,extra d - vertex d i⟫ ∧
    (⟪edge d i,extra d - vertex d i⟫ ≤ 1 ∧
      (⟪edge d i,extra d - vertex d i⟫ = 1 → i+1 = d)) := by
  obtain ⟨ha,_,hb⟩ := eps_props hd
  rw [extra,sub_right_comm,inner_sub_right,real_inner_smul_right,face hi le_rfl,
    gram hi (by omega)]
  split_ifs <;> try omega
  all_goals refine ⟨by linarith,by linarith,fun h => ?_⟩
  all_goals first | omega | linarith

lemma support_vertices (hd : 2 ≤ d) (hi : i < d) (v : Label d) :
    0 ≤ ⟪edge d i,point d v - vertex d i⟫ ∧
    0 ≤ ⟪-edge d i,point d v - vertex d (i+1)⟫ := by
  have h : ⟪-edge d i,point d v - vertex d (i+1)⟫ =
      1 - ⟪edge d i,point d v - vertex d i⟫ := by
    rw [inner_neg_left,← sub_sub_sub_cancel_right (point d v) (vertex d (i+1)) (vertex d i),
      inner_sub_right,← edge,real_inner_self_eq_norm_sq,edge_norm hi]
    ring
  rw [h]
  cases v with
  | none => exact ⟨(extra_face hd hi).1.le,sub_nonneg.mpr (extra_face hd hi).2.1⟩
  | some j =>
    change 0 ≤ ⟪edge d i,vertex d j - vertex d i⟫ ∧ 0 ≤ 1 - ⟪edge d i,vertex d j - vertex d i⟫
    rw [face hi (Nat.le_of_lt_succ j.isLt)]
    split_ifs <;> norm_num

lemma max_ray (hd : 2 ≤ d) (hi : i < d) (v : Label d)
    (hz : ⟪-edge d i,point d v - vertex d (i+1)⟫ = 0) :
    ∃ t : ℝ, point d v - vertex d (i+1) = t • dir d (i+1) := by
  rw [inner_neg_left,← sub_sub_sub_cancel_right (point d v) (vertex d (i+1)) (vertex d i),
    inner_sub_right,← edge,real_inner_self_eq_norm_sq,edge_norm hi] at hz
  have h : ⟪edge d i,point d v - vertex d i⟫ = 1 := by linarith
  cases v with
  | none =>
    have eq := (extra_face hd hi).2.2 h
    refine ⟨eps d,?_⟩
    change extra d - vertex d (i+1) = _
    rw [eq,extra,dir,if_pos rfl,smul_neg,sub_right_comm,sub_self,zero_sub]
  | some j =>
    change ⟪edge d i,vertex d j - vertex d i⟫ = 1 at h
    have hj := Nat.le_of_lt_succ j.isLt
    rw [face hi hj] at h
    have hp : j.val = i+1 ∨ j.val = i+2 := by split_ifs at h <;> first | omega | norm_num at h
    change ∃ t : ℝ, vertex d j - vertex d (i+1) = t • dir d (i+1)
    rcases hp with he|he
    · exact ⟨0,by rw [he,sub_self,zero_smul]⟩
    exact ⟨1,by rw [he,dir,if_neg (by omega),one_smul];rfl⟩

lemma min_fixed (hd : 2 ≤ d) (v : Label d)
    (hz : ⟪edge d 0,point d v - vertex d 0⟫ = 0) : point d v - vertex d 0 = 0 := by
  cases v with
  | none => exact ((extra_face hd (by omega : 0 < d)).1.ne' hz).elim
  | some j =>
    change ⟪edge d 0,vertex d j - vertex d 0⟫ = 0 at hz
    rw [face (by omega) (Nat.le_of_lt_succ j.isLt)] at hz
    have he : j.val = 0 := by
      by_contra hn
      simp [hn] at hz
      split at hz <;> norm_num at hz
    change vertex d j - vertex d 0 = 0
    rw [he,sub_self]

private lemma extend_bound {u p : Space d} (L : Space d →L[ℝ] Space d)
    (hs : ∀ v, 0 ≤ ⟪u,point d v - p⟫)
    (hz : ∀ v, ⟪u,point d v - p⟫ = 0 → L (point d v - p) = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ poly d,
      0 ≤ ⟪u,y-p⟫ ∧ ‖L (y-p)‖ ≤ C * ⟪u,y-p⟫ := by
  obtain ⟨C,hC,h⟩ := Contact.uniform_constant (univ : Finset (Label d))
    (fun v c => ‖L (point d v-p)‖ ≤ c * ⟪u,point d v-p⟫)
    (fun v _ _ _ h h' => h'.trans (mul_le_mul_of_nonneg_right h (hs v))) (by
      intro v _
      rcases (hs v).eq_or_lt with he|he
      · exact ⟨1,one_pos,by dsimp;rw [hz v he.symm,← he,norm_zero,mul_zero]⟩
      exact ⟨‖L (point d v-p)‖ / ⟪u,point d v-p⟫ + 1,by positivity,by
        dsimp;rw [add_mul,div_mul_cancel₀ _ he.ne',one_mul];linarith⟩)
  refine ⟨C,hC,?_⟩
  intro y hy
  obtain ⟨μ,hn,hm,he⟩ := decompose hy
  have heq : y-p = ∑ v, μ v • (point d v-p) := by
    simp_rw [smul_sub,sum_sub_distrib,he,← sum_smul,hm,one_smul]
  rw [heq,inner_sum,map_sum]
  simp_rw [real_inner_smul_right,map_smul]
  constructor
  · exact sum_nonneg fun v _ => mul_nonneg (hn v) (hs v)
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun v hv => ?_)
  rw [norm_smul,Real.norm_of_nonneg (hn v),mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h v hv) (hn v)

lemma faces (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      (∀ y ∈ poly d, 0 ≤ ⟪edge d 0,y-vertex d 0⟫ ∧
        ‖y-vertex d 0‖ ≤ C * ⟪edge d 0,y-vertex d 0⟫) ∧
      ∀ i < d, ∀ y ∈ poly d,
        0 ≤ ⟪edge d i,y-vertex d i⟫ ∧ 0 ≤ ⟪-edge d i,y-vertex d (i+1)⟫ ∧
        ‖(y-vertex d (i+1)) - ⟪dir d (i+1),y-vertex d (i+1)⟫ • dir d (i+1)‖ ≤
          C * ⟪-edge d i,y-vertex d (i+1)⟫ := by
  obtain ⟨c,hc,h₀⟩ := extend_bound (u := edge d 0) (p := vertex d 0)
    (ContinuousLinearMap.id ℝ _) (fun v => (support_vertices hd (by omega) v).1)
    (fun v h => min_fixed hd v h)
  let R := fun i => ContinuousLinearMap.id ℝ (Space d) -
    (innerSL ℝ (dir d (i+1))).smulRight (dir d (i+1))
  obtain ⟨M,hM,hm⟩ := Contact.uniform_constant (range d) (fun i c => ∀ y ∈ poly d,
    0 ≤ ⟪-edge d i,y-vertex d (i+1)⟫ ∧ ‖R i (y-vertex d (i+1))‖ ≤ c * ⟪-edge d i,y-vertex d (i+1)⟫)
    (fun _ _ _ _ h hb y hy => ⟨(hb y hy).1,(hb y hy).2.trans (mul_le_mul_of_nonneg_right h
      (hb y hy).1)⟩) (by
      intro i hi
      have hh := mem_range.mp hi
      apply extend_bound _ (fun v => (support_vertices hd hh v).2)
      intro v hv
      obtain ⟨t,he⟩ := max_ray hd hh v hv
      rw [he]
      change t • dir d (i+1) - ⟪dir d (i+1),t • dir d (i+1)⟫ • dir d (i+1) = 0
      rw [real_inner_smul_right,real_inner_self_eq_norm_sq,dir_norm hd hh,one_pow,mul_one,sub_self])
  refine ⟨max c M,lt_max_of_lt_left hc,fun y hy => ⟨(h₀ y hy).1,
    (h₀ y hy).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h₀ y hy).1)⟩,?_⟩
  intro i hi y hy
  have h := hm i (mem_range.mpr hi) y hy
  obtain ⟨_,_,hp⟩ := extend_bound (u := edge d i) (p := vertex d i)
    0 (fun v => (support_vertices hd hi v).1) (by simp)
  exact ⟨(hp y hy).1,h.1,h.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h.1)⟩

end Separation.Path
