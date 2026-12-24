import Separation.Faces

/-! # The exact radical branch in the path polytope -/
noncomputable section
namespace Separation.Path
open Filter Topology Finset Family Family.Collapse
open scoped RealInnerProductSpace
variable {d i j : ℕ}

def trial (d : ℕ) (a : ℕ → ℝ) : Tuple d :=
  fun i => vertex d i + a i • dir d i

def candidate (d : ℕ) (h : ℝ) := trial d (fun i => radical i h)
def changeLast (x : Tuple d) (t : ℝ) : Tuple d :=
  fun i => if i.val = d then vertex d d + t • dir d d else x i

lemma candidate_limit (d : ℕ) : Tendsto (candidate d) (𝓝[>] 0) (𝓝 (base d)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  simpa [candidate,trial,base] using
    ((radical_zero i).smul (tendsto_const_nhds (x := dir d i))).const_add (vertex d i)

lemma change_limit {α : Type*} {l : Filter α} {x : α → Tuple d} {t : α → ℝ}
    (hx : Tendsto x l (𝓝 (base d))) (ht : Tendsto t l (𝓝 0)) :
    Tendsto (fun a => changeLast (x a) (t a)) l (𝓝 (base d)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  by_cases hi : i.val = d
  · simpa [base,changeLast,hi] using
      (ht.smul (tendsto_const_nhds (x := dir d d))).const_add (vertex d d)
  simpa [changeLast,hi] using tendsto_pi_nhds.mp hx i

lemma two_dirs (hd : 2 ≤ d) (hi : i < d) (a b : ℝ) :
    ‖a • edge d i + b • dir d (i+1)‖^2 = a^2+b^2 := by
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,orth hd hi,norm_smul,norm_smul,
    edge_norm hi,dir_norm hd hi,Real.norm_eq_abs,Real.norm_eq_abs,mul_one,mul_one,
    sq_abs,sq_abs]
  ring

lemma trial_contact (hd : 2 ≤ d) (hi : i < d) (a : ℕ → ℝ) :
    ‖(vertex d (i+1) + a (i+1) • dir d (i+1)) - (vertex d i + a i • dir d i)‖^2 =
      (1 - a i)^2 + a (i+1)^2 := by
  rw [← two_dirs hd hi,sub_smul,one_smul,show dir d i = edge d i by simp [dir,hi.ne],edge]
  congr 2
  abel

lemma face_segment (hd : 2 ≤ d) (hi : i ≤ d) {t : ℝ} (ht : 0 ≤ t) (he : t ≤ eps d) :
    vertex d i + t • dir d i ∈ poly d := by
  have h : Convex ℝ (poly d) := convex_convexHull _ _
  obtain ⟨hp,_,hl⟩ := eps_props hd
  unfold dir
  split
  next eq =>
    subst i
    have hm := h.add_smul_sub_mem (vertex_mem le_rfl) (extra_mem d)
      (show t / eps d ∈ Set.Icc (0:ℝ) 1 from ⟨div_nonneg ht hp.le,(div_le_one hp).mpr he⟩)
    rw [extra,sub_right_comm,sub_self,zero_sub,smul_neg,smul_smul,div_mul_cancel₀ _ hp.ne'] at hm
    rwa [smul_neg]
  next hn =>
    exact h.add_smul_sub_mem (vertex_mem hi) (vertex_mem (by omega : i+1 ≤ d))
      ⟨ht,by linarith⟩

lemma base_admissible (d : ℕ) {s : ℝ} (hs : s ≤ 1) : Admissible s (base d) := by
  refine ⟨fun i => vertex_mem (Nat.le_of_lt_succ i.isLt),?_⟩
  have half (i j : Site d) (h : i < j) : 1 ≤ ‖base d j - base d i‖ := by
    have e := interval_norm (show i.val < j.val from h) (Nat.le_of_lt_succ j.isLt)
    unfold base
    split at e <;> nlinarith [norm_nonneg (vertex d j - vertex d i)]
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · rw [norm_sub_rev]; exact hs.trans (half i j h)
  exact hs.trans (half j i h)

lemma candidate_feasible (hd : 2 ≤ d) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Admissible (1+h) (candidate d h) := by
  have inside : ∀ᶠ h : ℝ in 𝓝[>] 0, InPoly (candidate d h) := by
    apply eventually_all.mpr
    intro i
    exact ((radical_zero i).eventually_lt_const (eps_props hd).1).mono fun h hh =>
      face_segment hd (Nat.le_of_lt_succ i.isLt) (radical_nonneg i h) hh.le
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ordered (i j : Site d) (hij : i < j) :
      ∀ᶠ h : ℝ in 𝓝[>] 0, 1+h ≤ ‖candidate d h j - candidate d h i‖ := by
    have hi : i.val < j.val := hij
    have hj := Nat.le_of_lt_succ j.isLt
    by_cases e : i.val+1 = j.val
    · filter_upwards [simultaneous_contacts d] with h hh
      have he : ‖candidate d h j - candidate d h i‖^2 = (1+h)^2 := by
        unfold candidate trial
        rw [← e,trial_contact hd (by omega) (fun i => radical i h)]
        exact (hh _ (by omega : i.val < d)).2
      nlinarith [norm_nonneg (candidate d h j - candidate d h i)]
    have hh : 1+ (0:ℝ) < ‖base d j - base d i‖ := by
      have hp := interval_norm hi hj
      rw [if_neg e] at hp
      unfold base
      nlinarith [norm_nonneg (vertex d j - vertex d i)]
    have hy := tendsto_pi_nhds.mp (candidate_limit d)
    exact ((ht.const_add 1).eventually_lt ((hy j).sub (hy i)).norm hh).mono fun _ h => h.le
  refine inside.and (eventually_all.mpr fun i => eventually_all.mpr fun j => ?_)
  rcases lt_trichotomy i j with h|rfl|h
  · exact (ordered i j h).mono fun _ hh _ => by rw [norm_sub_rev];exact hh
  · exact Eventually.of_forall fun _ he => (he rfl).elim
  exact (ordered j i h).mono fun _ hh _ => hh

/-- A uniform Lipschitz estimate, including tuples with repeated entries. -/
lemma total_lip (d : ℕ) : ∃ L : ℝ, 0 < L ∧ ∀ (x y : Tuple d) (r : ℝ),
    (∀ i, ‖x i - y i‖ ≤ r) → total x - total y ≤ L*r := by
  refine ⟨(↑(Fintype.card (Site d)) : ℝ)^2,by positivity,?_⟩
  intro x y r hr
  have h (i j : Site d) : ‖x i-x j‖ - ‖y i-y j‖ ≤ 2*r := by
    apply (norm_sub_norm_le _ _).trans
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (by linarith [hr i,hr j])
  unfold total pairScore
  rw [← sub_div,← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  calc
    _ ≤ (∑ _ : Site d, ∑ _ : Site d, 2*r) / 2 := by
      exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => sum_le_sum fun j _ => h i j)
        (by norm_num)
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul];ring

end Separation.Path
