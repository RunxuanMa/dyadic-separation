import Separation.GlobalFamily
import Mathlib.Analysis.Convex.Extreme

/-! # Intrinsic dimension and exact extreme-point count -/
noncomputable section
namespace Separation.Path
open Filter Topology Finset Family Family.Collapse
open scoped RealInnerProductSpace
variable {d i j : ℕ}

lemma span_poly (hd : 2 ≤ d) :
    Submodule.span ℝ (poly d) = Submodule.span ℝ (Set.range (fun i : Fin d => edge d i)) := by
  let M := Submodule.span ℝ (Set.range (fun i : Fin d => edge d i))
  have he (i) (hi : i < d) : edge d i ∈ M :=
    Submodule.subset_span (Set.mem_range.mpr ⟨⟨i,hi⟩,rfl⟩)
  have h (i) (hi : i ≤ d) : vertex d i ∈ M := by
    rw [vertex_sum]
    exact M.sum_mem fun k hk => he k ((mem_range.mp hk).trans_le hi)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    apply convexHull_min _ M.convex
    rintro _ ⟨v,rfl⟩
    cases v with
    | none => exact M.sub_mem (h d le_rfl) (M.smul_mem _ (he (d-2) (by omega)))
    | some i => exact h _ (Nat.le_of_lt_succ i.isLt)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.sub_mem _ (Submodule.subset_span (vertex_mem i.isLt))
    (Submodule.subset_span (vertex_mem i.isLt.le))

/-- The hull contains the origin, hence its linear span is its affine hull. -/
theorem dimension (hd : 2 ≤ d) :
    (0 : Space d) ∈ poly d ∧ Module.finrank ℝ (Submodule.span ℝ (poly d)) = d := by
  refine ⟨by simpa [vertex] using (vertex_mem (Nat.zero_le d)),?_⟩
  rw [span_poly hd,finrank_span_eq_card (independent d),Fintype.card_fin]

private lemma two_planes {u v p : Space d} (hp : p ∈ poly d)
    (ha : ∀ j, 0 ≤ ⟪u,point d j-p⟫)
    (hb : ∀ j, ⟪u,point d j-p⟫ = 0 →
      0 ≤ ⟪v,point d j-p⟫ ∧ (⟪v,point d j-p⟫ = 0 → point d j = p)) :
    p ∈ Set.extremePoints ℝ (poly d) := by
  have hs (x : Space d) (hx : x ∈ poly d) : 0 ≤ ⟪u,x-p⟫ ∧
      (⟪u,x-p⟫ = 0 → 0 ≤ ⟪v,x-p⟫ ∧ (⟪v,x-p⟫ = 0 → x = p)) := by
    obtain ⟨μ,hn,hm,he⟩ := decompose hx
    have eq : x-p = ∑ j, μ j • (point d j-p) := by
      simp_rw [smul_sub,sum_sub_distrib,he,← sum_smul,hm,one_smul]
    have nonneg (j) (_ : j ∈ univ) := mul_nonneg (hn j) (ha j)
    rw [eq,inner_sum,inner_sum]
    simp_rw [real_inner_smul_right]
    refine ⟨sum_nonneg nonneg,?_⟩
    intro h0
    have hz := (sum_eq_zero_iff_of_nonneg nonneg).mp h0
    have hv (j) (_ : j ∈ univ) : 0 ≤ μ j * ⟪v,point d j-p⟫ := by
      rcases mul_eq_zero.mp (hz j (mem_univ _)) with h|h
      · simp [h]
      exact mul_nonneg (hn j) (hb j h).1
    refine ⟨sum_nonneg hv,?_⟩
    intro h
    rw [← sub_eq_zero,eq]
    apply sum_eq_zero
    intro j hj
    by_cases hh : μ j = 0
    · rw [hh,zero_smul]
    have hu := (mul_eq_zero.mp (hz j hj)).resolve_left hh
    have hv' := (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hv).mp h j hj)).resolve_left hh
    rw [(hb j hu).2 hv',sub_self,smul_zero]
  refine mem_extremePoints_iff_left.mpr ⟨hp,?_⟩
  rintro x hx y hy ⟨a,b,h₁,h₂,hsum,he⟩
  have vanish (w : Space d) (hx : 0 ≤ ⟪w,x-p⟫) (hy : 0 ≤ ⟪w,y-p⟫) :
      ⟪w,x-p⟫ = 0 ∧ ⟪w,y-p⟫ = 0 := by
    have vec : a • (x-p) + b • (y-p) = 0 := by
      rw [smul_sub,smul_sub,sub_add_sub_comm,he,← add_smul,hsum,one_smul,sub_self]
    have h := congrArg (fun z => ⟪w,z⟫) vec
    simp only [inner_add_right,real_inner_smul_right,inner_zero_right] at h
    constructor <;> nlinarith
  obtain ⟨h1,h2⟩ := vanish u (hs x hx).1 (hs y hy).1
  exact ((hs x hx).2 h1).2 (vanish v ((hs x hx).2 h1).1 ((hs y hy).2 h2).1).1

private lemma max_face_pair (hd : 2 ≤ d) (hi : i < d) (j : Label d)
    (hz : ⟪-edge d i,point d j-vertex d (i+1)⟫ = 0) :
    point d j = vertex d (i+1) ∨
      (i+1 < d ∧ point d j = vertex d (i+2)) ∨ (i+1 = d ∧ point d j = extra d) := by
  rw [inner_neg_left,← sub_sub_sub_cancel_right (point d j) (vertex d (i+1)) (vertex d i),
    inner_sub_right,← edge,real_inner_self_eq_norm_sq,edge_norm hi] at hz
  have h : ⟪edge d i,point d j - vertex d i⟫ = 1 := by linarith
  cases j with
  | none => exact .inr (.inr ⟨(extra_face hd hi).2.2 h,rfl⟩)
  | some j =>
    change ⟪edge d i,vertex d j - vertex d i⟫ = 1 at h
    have hj := Nat.le_of_lt_succ j.isLt
    rw [face hi hj] at h
    have hp : j.val = i+1 ∨ j.val = i+2 := by split_ifs at h <;> first | omega | norm_num at h
    rcases hp with he|he
    · exact .inl (congrArg (vertex d) he)
    exact .inr (.inl ⟨by omega,congrArg (vertex d) he⟩)

lemma old_extreme (hd : 2 ≤ d) (hi : i ≤ d) :
    vertex d i ∈ Set.extremePoints ℝ (poly d) := by
  cases i with
  | zero =>
    apply two_planes (u := edge d 0) (v := 0) (vertex_mem hi)
      (fun j => (support_vertices hd (by omega) j).1)
    exact fun j h => ⟨by simp,fun _ => sub_eq_zero.mp (min_fixed hd j h)⟩
  | succ i =>
    apply two_planes (u := -edge d i) (v := dir d (i+1)) (vertex_mem hi)
      (fun j => (support_vertices hd hi j).2)
    intro j hz
    rcases max_face_pair hd hi j hz with he|⟨hl,he⟩|⟨hl,he⟩
    · simp [he]
    · rw [he,dir,if_neg hl.ne,← edge,real_inner_self_eq_norm_sq,edge_norm hl]
      norm_num
    rw [he,hl,dir,if_pos rfl,extra,sub_right_comm,sub_self,zero_sub,
      inner_neg_left,inner_neg_right,neg_neg,real_inner_smul_right,real_inner_self_eq_norm_sq,
      edge_norm (by omega),one_pow,mul_one]
    exact ⟨(eps_props hd).1.le,fun h => ((eps_props hd).1.ne' h).elim⟩

lemma extra_extreme (hd : 2 ≤ d) : extra d ∈ Set.extremePoints ℝ (poly d) := by
  have hi : d-1 < d := by omega
  have ht : d-1+1 = d := by omega
  have heq (j : Label d) : ⟪-edge d (d-1),point d j-extra d⟫ =
      ⟪-edge d (d-1),point d j-vertex d (d-1+1)⟫ := by
    rw [ht,extra,sub_sub_eq_add_sub,add_sub_right_comm,inner_add_right,real_inner_smul_right,
      inner_neg_left (edge d (d-1)) (edge d (d-2)),gram hi (by omega)]
    split_ifs <;> first | omega | ring
  apply two_planes (u := -edge d (d-1)) (v := edge d (d-2)) (extra_mem d)
    (fun j => by rw [heq];exact (support_vertices hd hi j).2)
  intro j hz
  rw [heq] at hz
  rcases max_face_pair hd hi j hz with he|⟨hl,_⟩|⟨_,he⟩
  · rw [he,ht,extra,sub_sub_cancel,real_inner_smul_right,real_inner_self_eq_norm_sq,
      edge_norm (by omega),one_pow,mul_one]
    exact ⟨(eps_props hd).1.le,fun h => ((eps_props hd).1.ne' h).elim⟩
  · omega
  simp [he]

lemma point_injective (hd : 2 ≤ d) : Function.Injective (point d) := by
  have hx (j : Site d) : extra d ≠ vertex d j := by
    intro he
    have hp := (eps_props hd).1
    have hl := (eps_props hd).2.2
    have e : ⟪edge d (d-2),vertex d j - vertex d (d-2)⟫ = 1 - eps d := by
      rw [← he,extra,sub_right_comm,inner_sub_right,real_inner_smul_right,
        real_inner_self_eq_norm_sq,edge_norm (by omega),face (by omega) le_rfl]
      split_ifs <;> first | omega | ring
    rw [face (by omega) (Nat.le_of_lt_succ j.isLt)] at e
    split_ifs at e <;> linarith
  rintro (_|i) (_|j) he
  · rfl
  · exact (hx j he).elim
  · exact (hx i he.symm).elim
  have h (i j : Site d) (hl : i < j) : vertex d i ≠ vertex d j := by
    intro he
    have hr := interval_norm (show i.val < j.val from hl) (Nat.le_of_lt_succ j.isLt)
    rw [he,sub_self,norm_zero] at hr
    split at hr <;> norm_num at hr
  rcases lt_trichotomy i j with ht|rfl|ht
  · exact (h i j ht he).elim
  · rfl
  exact (h j i ht he.symm).elim

theorem vertex_count (hd : 2 ≤ d) : (Set.extremePoints ℝ (poly d)).ncard = d+2 := by
  have h : Set.extremePoints ℝ (poly d) = Set.range (point d) := by
    refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
    rintro _ ⟨j,rfl⟩
    cases j with
    | none => exact extra_extreme hd
    | some i => exact old_extreme hd (Nat.le_of_lt_succ i.isLt)
  rw [h,Set.ncard_range_of_injective (point_injective hd)]
  simp [Nat.card_eq_fintype_card,Label,Site]

end Separation.Path
