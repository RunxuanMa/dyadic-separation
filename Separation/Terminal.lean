import Separation.Branch

/-! Exact secant formula for the last slot and evaluation of the leading constant. -/
noncomputable section
namespace Separation.Path
open Filter Topology Finset Family Family.Collapse
open scoped RealInnerProductSpace
variable {d i j : ℕ}

def gap (x : Tuple d) (i : Fin d) := x (Fin.last d) - x i.castSucc

def slope (x y : Tuple d) : ℝ :=
  ∑ i : Fin d, (⟪edge d (d-2),gap x i⟫ + ⟪edge d (d-2),gap y i⟫) /
    (‖gap x i‖ + ‖gap y i‖)

lemma slope_base (hd : 2 ≤ d) : slope (base d) (base d) = gradient d := by
  rw [← gradient_sum hd,← sum_range_reflect,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  have h1 : ‖gap (base d) i‖ = oldLength (d-1-i.val) := (old_data hd i.isLt).1
  have h2 : ⟪edge d (d-2),gap (base d) i⟫ = projection (d-1-i.val) := (old_data hd i.isLt).2
  rw [h1,h2,← two_mul,← two_mul,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

lemma slope_limit (hd : 2 ≤ d) {α : Type*} {l : Filter α} {x y : α → Tuple d}
    (hx : Tendsto x l (𝓝 (base d))) (hy : Tendsto y l (𝓝 (base d))) :
    Tendsto (fun a => slope (x a) (y a)) l (𝓝 (gradient d)) := by
  rw [← slope_base hd]
  apply tendsto_finset_sum
  intro i _
  have h (x : α → Tuple d) (hh : Tendsto x l (𝓝 (base d))) :
      Tendsto (fun a => gap (x a) i) l (𝓝 (gap (base d) i)) :=
    (tendsto_pi_nhds.mp hh _).sub (tendsto_pi_nhds.mp hh _)
  have hh : 1 ≤ ‖gap (base d) i‖ := (base_admissible d (le_refl 1)).2 _ _
    (by intro he; exact i.isLt.ne (congrArg Fin.val he.symm))
  exact ((tendsto_const_nhds.inner (h x hx)).add (tendsto_const_nhds.inner (h y hy))).div
    ((h x hx).norm.add (h y hy).norm) (by linarith)

/-- The two length differences are divided by their sum. In the
zero-denominator case both lengths vanish. -/
lemma secant {x y : Tuple d} {a : ℝ} (he : ∀ i : Fin d, x i.castSucc = y i.castSucc)
    (hl : x (Fin.last d) - y (Fin.last d) = a • dir d d) :
    total x - total y = -(slope x y * a) := by
  rw [terminal_change he,slope,sum_mul,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  let u := gap x i
  let v := gap y i
  change ‖u‖ - ‖v‖ = -((⟪edge d (d-2),u⟫ + ⟪edge d (d-2),v⟫) / (‖u‖+‖v‖) * a)
  have h : u-v = -(a • edge d (d-2)) := by
    unfold u v gap
    rw [he,sub_sub_sub_cancel_right,hl,dir,if_pos rfl,smul_neg]
  have hm : ⟪u-v,u+v⟫ = ‖u‖^2-‖v‖^2 := by
    rw [inner_sub_left,inner_add_right,inner_add_right,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq,real_inner_comm v u]
    ring
  rw [h,inner_neg_left,real_inner_smul_left,inner_add_right] at hm
  by_cases hn : ‖u‖ + ‖v‖ = 0
  · rw [hn,div_zero,zero_mul,neg_zero];linarith [norm_nonneg u,norm_nonneg v]
  field_simp
  linarith

lemma change_eq (x : Tuple d) {a b : ℝ}
    (hx : x (Fin.last d) = vertex d d + a • dir d d) :
    total (changeLast x b) - total x = -(slope (changeLast x b) x * (b-a)) := by
  apply secant
  · intro i;exact if_neg i.isLt.ne
  rw [hx,show changeLast x b (Fin.last d) = vertex d d + b • dir d d from if_pos rfl,
    add_sub_add_left_eq_sub,sub_smul]

lemma candidate_close (hd : 2 ≤ d) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i,
      ‖candidate d h i - changeLast (base d) (radical d h) i‖ ≤ (radical d h)^2 := by
  filter_upwards [earlier_scales d] with h he i
  have hi := Nat.le_of_lt_succ i.isLt
  by_cases hit : i.val = d
  · simp [changeLast,hit,candidate,trial,sq_nonneg]
  simp only [changeLast,if_neg hit,candidate,trial,base,add_sub_cancel_left,norm_smul,dir_norm hd hi,
    Real.norm_of_nonneg (radical_nonneg _ _),mul_one]
  exact he _ (lt_of_le_of_ne hi hit)

/-- Loss of the actual feasible branch, with no assumed Taylor bound. -/
theorem branch_coefficient (hd : 2 ≤ d) :
    Tendsto (fun h => (total (base d) - total (candidate d h)) / h ^ ((1/2 : ℝ)^d))
      (𝓝[>] 0) (𝓝 (gradient d * (2 : ℝ) ^ (1 - (1/2 : ℝ)^d))) := by
  let x := fun h => changeLast (base d) (radical d h)
  obtain ⟨L,_,hL⟩ := total_lip d
  have hh : Tendsto (fun h => slope (x h) (base d)) (𝓝[>] 0) (𝓝 (gradient d)) :=
    slope_limit hd (change_limit tendsto_const_nhds (radical_zero d)) tendsto_const_nhds
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < radical d h := by
    filter_upwards [simultaneous_contacts d] with h he
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ d)] using (he (d-1) (by omega)).1
  have approx : Tendsto (fun h => (total (base d) - total (candidate d h)) / radical d h)
      (𝓝[>] 0) (𝓝 (gradient d)) := by
    have he := (radical_zero d).const_mul L
    rw [mul_zero] at he
    have bounds : ∀ᶠ h : ℝ in 𝓝[>] 0,
        slope (x h) (base d) - L * radical d h ≤
          (total (base d)-total (candidate d h)) / radical d h ∧
        (total (base d)-total (candidate d h)) / radical d h ≤
          slope (x h) (base d) + L * radical d h := by
      filter_upwards [hp,candidate_close hd] with h hr he
      have eq : total (x h) - total (base d) = -(slope (x h) (base d) * radical d h) := by
        simpa only [sub_zero] using change_eq (base d) (a := 0) (b := radical d h)
          (by simp [base])
      have h1 := hL (candidate d h) (x h) _ he
      have h2 := hL (x h) (candidate d h) ((radical d h)^2) (fun i => by
        rw [norm_sub_rev]; exact he i)
      rw [le_div_iff₀ hr,div_le_iff₀ hr]
      constructor <;> linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hh.sub he)
      (by simpa using hh.add he) (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2)
  refine (approx.mul (dyadic_limit (by omega : 0 < d))).congr' ?_
  filter_upwards [hp] with h hr
  exact div_mul_div_cancel₀ hr.ne'

end Separation.Path
