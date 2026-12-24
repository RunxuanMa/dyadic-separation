import Separation.Path
import Separation.Family
import Separation.Coefficient
import Mathlib.Analysis.Convex.Topology

/-! # The concrete path polytope and the unconstrained comparison -/
noncomputable section
namespace Separation.Path
open Filter Topology Finset Family Family.Collapse
open scoped RealInnerProductSpace
variable {d i j : ℕ}

abbrev Site (d : ℕ) := Fin (d+1)
abbrev Label (d : ℕ) := Option (Site d)
abbrev Tuple (d : ℕ) := Site d → Space d

def eps (d : ℕ) : ℝ := 1 / (4 * d)
def extra (d : ℕ) := vertex d d - eps d • edge d (d-2)
def point (d : ℕ) : Label d → Space d := fun v => Option.elim v (extra d) (fun j => vertex d j)
def poly (d : ℕ) := convexHull ℝ (Set.range (point d))
def base (d : ℕ) : Tuple d := fun i => vertex d i
def total (x : Tuple d) := pairScore (fun i j => ‖x i - x j‖)
def InPoly (x : Tuple d) := ∀ i, x i ∈ poly d
def Admissible (s : ℝ) (x : Tuple d) :=
  InPoly x ∧ ∀ i j, i ≠ j → s ≤ ‖x i - x j‖
def Orbit (x y : Tuple d) := ∃ e : Equiv.Perm (Site d), x = y ∘ e

def collapse (d : ℕ) : Collapse (Label d) d where
  W := none
  index := fun j => Option.elim j d Fin.val
  last := rfl
  bounded := by rintro (_|j);exact le_rfl;exact Nat.le_of_lt_succ j.isLt
  old_injective := by
    rintro (_|i) (_|j) hi hj h <;> try contradiction
    exact congrArg some (Fin.ext h)

lemma eps_props (hd : 2 ≤ d) : 0 < eps d ∧ (d:ℝ) * eps d = 1/4 ∧ eps d < 1/2 := by
  have hp : (2:ℝ) ≤ d := by exact_mod_cast hd
  unfold eps
  have h : 0 < (d:ℝ) := by linarith
  refine ⟨by positivity,by field_simp,?_⟩
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

lemma edge_norm (hi : i < d) : ‖edge d i‖ = 1 := by
  have h := gram hi hi
  rw [real_inner_self_eq_norm_sq,if_pos rfl] at h
  nlinarith [norm_nonneg (edge d i)]

lemma vertex_mem (hi : i ≤ d) : vertex d i ∈ poly d :=
  subset_convexHull ℝ _ (Set.mem_range.mpr ⟨some ⟨i,by omega⟩,rfl⟩)

lemma extra_mem (d : ℕ) : extra d ∈ poly d :=
  subset_convexHull ℝ _ (Set.mem_range.mpr ⟨none,rfl⟩)

lemma compactPoly (d : ℕ) : IsCompact (poly d) :=
  (Set.finite_range (point d)).isCompact_convexHull

lemma decompose {x : Space d} (hx : x ∈ poly d) :
    ∃ μ : Label d → ℝ, (∀ v, 0 ≤ μ v) ∧ ∑ v, μ v = 1 ∧
      ∑ v, μ v • point d v = x := by
  unfold poly at hx
  rw [convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨S,w,hn,hs,he⟩ := hx
  rw [affineCombination_eq_linear_combination _ _ _ hs] at he
  refine ⟨fun v => if v ∈ S then w v else 0,fun v => by dsimp;split;exact hn v ‹_›;exact le_rfl,?_,?_⟩
  · simpa [← sum_filter] using hs
  simp only [ite_smul,zero_smul,← sum_filter]
  simpa using he

lemma reindex (x : Tuple d) (e : Equiv.Perm (Site d)) : total (x ∘ e) = total x := by
  unfold total pairScore
  simp only [Function.comp_apply]
  have hr (i : Site d) : ∑ j, ‖x (e i) - x (e j)‖ = ∑ j, ‖x (e i) - x j‖ :=
    Equiv.sum_comp e (fun j => ‖x (e i) - x j‖)
  simp_rw [hr]
  exact congrArg (· / 2) (Equiv.sum_comp e (fun i => ∑ j, ‖x i - x j‖))

lemma total_continuous (d : ℕ) : Continuous (total (d := d)) := by
  unfold total pairScore
  exact (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
    ((continuous_apply i).sub (continuous_apply j)).norm).div_const _

private lemma marginal {μ : Site d → Label d → ℝ} (mass : ∀ i, ∑ v, μ i v = 1)
    (i : Site d) (L : Label d → ℝ) :
    ∑ f, weight μ f * L (f i) = ∑ v, μ i v * L v := by
  let q := fun j v => μ j v * if j = i then L v else 1
  have h1 (f : Site d → Label d) : weight μ f * L (f i) = ∏ j, q j (f j) := by
    unfold q weight
    rw [prod_mul_distrib,prod_ite_eq']
    simp
  simp_rw [h1]
  rw [← Fintype.prod_sum,prod_eq_single i]
  · simp [q]
  · intro j _ h
    simp [q,h,mass]
  simp

lemma jensen {x : Tuple d} {μ : Site d → Label d → ℝ} (nonneg : ∀ i v, 0 ≤ μ i v)
    (mass : ∀ i, ∑ v, μ i v = 1) (avg : ∀ i, ∑ v, μ i v • point d v = x i) :
    total x ≤ ∑ f, weight μ f * total (point d ∘ f) := by
  have mean (i : Site d) : ∑ f, weight μ f • point d (f i) = x i := by
    apply ext_inner_left ℝ
    intro w
    rw [inner_sum,← avg i,inner_sum]
    simp_rw [real_inner_smul_right]
    exact marginal mass i (fun j => ⟪w,point d j⟫)
  have bound (i j : Site d) :
      ‖x i - x j‖ ≤ ∑ f, weight μ f * ‖point d (f i) - point d (f j)‖ := by
    rw [← mean i,← mean j,← sum_sub_distrib]
    simp_rw [← smul_sub]
    refine (norm_sum_le _ _).trans (sum_le_sum fun f _ => ?_)
    rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ weight μ f from prod_nonneg fun _ _ => nonneg _ _)]
  unfold total pairScore
  simp only [Function.comp_apply,← mul_div_assoc,← sum_div,mul_sum]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [sum_comm (γ := Site d → Label d)]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm (γ := Site d → Label d)]
  exact sum_le_sum fun j _ => bound i j

lemma chord_eq (hi : i ≤ d) (hj : j ≤ d) :
    ‖vertex d i - vertex d j‖ = chord i j := by
  rw [← Real.sqrt_sq (norm_nonneg _)]
  unfold chord
  rcases lt_trichotomy i j with h|rfl|h
  · rw [norm_sub_rev,interval_norm h hj]
    split_ifs <;> first | omega | norm_num
  · simp
  rw [interval_norm h hi]
  split_ifs <;> first | omega | norm_num

lemma old_data (hd : 2 ≤ d) (hi : i < d) :
    ‖vertex d d - vertex d i‖ = oldLength (d-1-i) ∧
    ⟪edge d (d-2),vertex d d - vertex d i⟫ = projection (d-1-i) := by
  constructor
  · rw [← Real.sqrt_sq (norm_nonneg _),interval_norm hi le_rfl,oldLength]
    split_ifs <;> first | omega | norm_num
  rw [← sub_sub_sub_cancel_right (vertex d d) (vertex d i) (vertex d (d-2)),inner_sub_right,
    face (by omega) le_rfl,face (by omega) hi.le,projection]
  split_ifs <;> first | omega | norm_num

lemma replacement (hd : 2 ≤ d) (hi : i < d) :
    ‖extra d - vertex d i‖ =
      Real.sqrt (oldLength (d-1-i)^2 - 2 * eps d * projection (d-1-i) + eps d^2) := by
  rw [← Real.sqrt_sq (norm_nonneg _),extra,sub_right_comm,norm_sub_sq_real,
    real_inner_smul_right,real_inner_comm,(old_data hd hi).1,(old_data hd hi).2,norm_smul,
    edge_norm (by omega),Real.norm_of_nonneg (eps_props hd).1.le]
  congr 1
  ring


/-- Cancellation when two tuples differ only at their final site. -/
lemma terminal_change {x y : Tuple d} (he : ∀ i : Fin d, x i.castSucc = y i.castSucc) :
    total x - total y =
      ∑ i : Fin d, (‖x (Fin.last d) - x i.castSucc‖ - ‖y (Fin.last d) - y i.castSucc‖) := by
  have split (z : Tuple d) : total z = ((∑ i : Fin d, ∑ j : Fin d,
      ‖z i.castSucc - z j.castSucc‖) + 2 * ∑ i : Fin d, ‖z (Fin.last d) - z i.castSucc‖) / 2 := by
    unfold total pairScore
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.sum_univ_castSucc (n := d) (M := ℝ)]
    simp only [sub_self,norm_zero,add_zero,sum_add_distrib]
    have h (i : Fin d) : ‖z i.castSucc - z (Fin.last d)‖ =
        ‖z (Fin.last d) - z i.castSucc‖ := norm_sub_rev _ _
    simp_rw [h]
    ring
  rw [split,split,sum_sub_distrib]
  simp_rw [he]
  ring

def replaced (d : ℕ) : Tuple d := fun j => if j.val = d then extra d else vertex d j

lemma replacement_total (hd : 2 ≤ d) :
    total (base d) - total (replaced d) =
      ∑ j ∈ range d, (oldLength j -
        Real.sqrt (oldLength j ^ 2 - 2 * eps d * projection j + eps d ^ 2)) := by
  have h (i : Fin d) : replaced d i.castSucc = vertex d i := if_neg (ne_of_lt i.isLt)
  rw [terminal_change (fun i => (h i).symm),← sum_range_reflect,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [h,show replaced d (Fin.last d) = extra d from if_pos rfl]
  exact congrArg₂ (· - ·) (old_data hd i.isLt).1 (replacement hd i.isLt)

lemma fullIndex (f : Site d → Label d) (hh : holes ((collapse d).counts f) d = 0) :
    ∃ e : Equiv.Perm (Site d), ∀ i, (e i).val = (collapse d).index (f i) := by
  let g : Site d → Site d := fun i => ⟨(collapse d).index (f i),
    Nat.lt_succ_of_le ((collapse d).bounded _)⟩
  have surj : Function.Surjective g := by
    intro j
    have hc := full_path ((collapse d).total f (by simp [Site])) hh (Nat.le_of_lt_succ j.isLt)
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (collapse d).counts f j by omega)
    exact ⟨i,Fin.ext (mem_filter.mp hi).2⟩
  exact ⟨Equiv.ofBijective g ⟨Finite.injective_iff_surjective.mpr surj,surj⟩,fun _ => rfl⟩

lemma single_replaced (f : Site d → Label d) (hh : holes ((collapse d).counts f) d = 0)
    (hc : (collapse d).copies f = 1) :
    total (point d ∘ f) = total (replaced d) := by
  obtain ⟨e,he⟩ := fullIndex f hh
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (collapse d).copies f by omega)
  have hw : f j = none := (mem_filter.mp hj).2
  have hd : (e j).val = d := by rw [he,hw];rfl
  suffices point d ∘ f = replaced d ∘ e by rw [this,reindex]
  funext i
  by_cases h : i = j
  · subst i
    simp [hw,replaced,hd,point]
  have hn : (e i).val ≠ d := fun eq => h (e.injective (Fin.ext (eq.trans hd.symm)))
  simp only [Function.comp_apply,replaced,if_neg hn]
  rw [he]
  cases hf : f i with
  | none => exact (hn (by rw [he,hf];rfl)).elim
  | some _ => rfl

lemma base_benchmark (d : ℕ) : total (base d) = benchmark d := by
  let f : Site d → Label d := some
  have h (i : ℕ) (hi : i ≤ d) : (collapse d).counts f i = 1 := by
    apply card_eq_one.mpr
    refine ⟨⟨i,by omega⟩,?_⟩
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
  have hn : neighbours ((collapse d).counts f) d = d := by
    unfold neighbours
    calc
      _ = ∑ _ ∈ range d, 1 := sum_congr rfl fun i hi => by
        rw [h i (mem_range.mp hi).le,h _ (mem_range.mp hi),one_mul]
      _ = _ := by simp
  have hc : collisions ((collapse d).counts f) d = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [h i (Nat.le_of_lt_succ (mem_range.mp hi)),Nat.sub_self,mul_zero]
  have id := (collapse d).collapsed_identity f (by simp [Site])
  simp only [pathLoss,hc,hn,Nat.cast_zero,mul_zero,zero_div,sub_self,add_zero,sub_zero] at id
  rw [id]
  exact congrArg (· / 2) (sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    chord_eq (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt))

lemma gain (hd : 2 ≤ d) (f : Site d → Label d) :
    pathLoss ((collapse d).counts f) d - (collapse d).copies f / 4 ≤
      total (base d) - total (point d ∘ f) := by
  let y := fun i => vertex d ((collapse d).index (f i))
  have h (i) : ‖point d (f i) - y i‖ = if f i = (collapse d).W then eps d else 0 := by
    unfold y
    cases f i with
    | none =>
      change ‖vertex d d - eps d • edge d (d-2) - vertex d d‖ = if none = (none : Label d) then _ else _
      rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,edge_norm (by omega),
        Real.norm_of_nonneg (eps_props hd).1.le,if_pos rfl,mul_one]
    | some i => simp [point,collapse]
  apply (collapse d).gain_from_distances f _ (fun i j => ‖y i - y j‖) (by simp [Site])
    (eps_props hd).2.1
  · rw [base_benchmark,(collapse d).collapsed_identity f (by simp [Site])]
    exact congrArg (· / 2) (sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      (chord_eq ((collapse d).bounded (f i)) ((collapse d).bounded (f j))).symm)
  · intro i; simp
  intro i j _
  rw [← h,← h]
  exact (norm_sub_norm_le _ _).trans (by
    rw [sub_sub_sub_comm];exact norm_sub_le _ _)

/-- No prior restriction to configurations on the vertices or the path. -/
theorem plateau (hd : 2 ≤ d) {x : Tuple d} (hx : InPoly x) :
    total x ≤ total (base d) ∧ (total (base d) ≤ total x → Orbit x (base d)) := by
  choose μ hn hm he using fun i => decompose (hx i)
  obtain ⟨bound,eq⟩ := (collapse d).global_optimality hd (by simp [Site])
    (eps_props hd).1 (eps_props hd).2.1 (gain hd)
    (fun f hh hc => by rw [single_replaced f hh hc];exact replacement_total hd)
    hn hm (jensen hn hm he)
  refine ⟨bound,?_⟩
  intro h
  obtain ⟨f,hf,hR,hs⟩ := eq h
  have pos (i) : f i ≠ none := show f i ≠ (collapse d).W from
    (show f i ∈ {v | v ≠ (collapse d).W} by rw [← hR];exact Set.mem_range_self i)
  have old (i) : ∃ j : Site d, f i = some j := Option.ne_none_iff_exists'.mp (pos i)
  choose g hg using old
  have inj : Function.Injective g := fun i j h => hf (by rw [hg,hg,h])
  refine ⟨Equiv.ofBijective g ⟨inj,Finite.surjective_of_injective inj⟩,?_⟩
  funext i
  have zero (v : Label d) (_ : v ∈ univ) (h : v ≠ f i) : μ i v = 0 :=
    le_antisymm (not_lt.mp fun hh => h ((hs i v).mp hh)) (hn i v)
  have one := hm i
  rw [sum_eq_single (f i) zero (by simp)] at one
  rw [← he i,sum_eq_single (f i) (fun v hv hn => by rw [zero v hv hn,zero_smul]) (by simp),
    one,one_smul,hg]
  rfl

end Separation.Path
