import Separation.Fourth16Fixed
import Separation.Fourth16Depth
import Separation.FourthLocal

/-!
# Strict first variation for sixteen sites

The stress certificate fixes all velocities except at site 5, and two
individual contacts identify the remaining ray. For its score derivative,
each directional cosine is bounded separately by a signed rational.
-/
noncomputable section
namespace Separation.Fourth.Example16
open Deletion Geometry Distance Finset
open scoped RealInnerProductSpace
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

abbrev V := Fin 16
abbrev X := position data

/-- A single orientation of each unordered pair. Edges incident to 5 start at 5. -/
def T : Finset (V × V) :=
  ((univ.erase (5 : V)).image (fun j => (5,j))) ∪
    (univ.filter fun e : V × V => e.1 ≠ 5 ∧ e.2 ≠ 5 ∧ e.1 < e.2)

lemma in_T (i j : V) :
    (i,j) ∈ T ↔ (i = 5 ∧ j ≠ 5) ∨ (i ≠ 5 ∧ j ≠ 5 ∧ i < j) := by
  simp [T,eq_comm,and_comm]

theorem listed : PairList T := by
  refine ⟨⟨(5,0), (in_T _ _).mpr (Or.inl ⟨rfl,by decide⟩)⟩,?_,?_⟩
  · rintro ⟨i,j⟩ he
    rw [in_T] at he
    change i ≠ j
    rcases he with ⟨rfl,h⟩ | ⟨_,_,h⟩
    · exact Ne.symm h
    exact h.ne
  intro i j hij
  rw [in_T,in_T]
  by_cases hi : i = 5
  · exact Or.inl (Or.inl ⟨hi,fun e => hij (hi.trans e.symm)⟩)
  by_cases hj : j = 5
  · exact Or.inr (Or.inl ⟨hj,hi⟩)
  rcases lt_or_gt_of_ne hij with h|h
  · exact Or.inl (Or.inr ⟨hi,hj,h⟩)
  exact Or.inr (Or.inr ⟨hj,hi,h⟩)

lemma fixed {v : Velocity 16} (hv : Admissible (M data) (start data) v)
    {i : V} (hi : i ≠ 5) : v i = 0 :=
  checked.fixed v (checked.vanish0 hv) i (decide_eq_true hi)

lemma ray {v : Velocity 16} (hv : Admissible (M data) (start data) v) (hne : v ≠ 0) :
    v 5 1 = v 5 0 ∧ 0 < v 5 0 := by
  have hf : ((3,1),Test.edge 3 5) ∈ data.first := by decide +kernel
  have he : test data.P v (.edge 3 5) = 0 := checked.vanish0 hv _ hf
  have hp : 0 ≤ test data.P v (.edge 1 5) :=
    checked.eval_nonneg hv (checked.present (by decide +kernel))
  have e1 : diff (data.P 3) (data.P 5) = ((-2,0),(2,0)) := by decide +kernel
  have e2 : diff (data.P 1) (data.P 5) = ((-1,-1),(1,-1)) := by decide +kernel
  rw [test,e1,fixed hv (i := 3) (by decide)] at he
  rw [test,e2,fixed hv (i := 1) (by decide)] at hp
  norm_num [form,val] at he hp
  have eq : v 5 1 = v 5 0 := by linarith
  refine ⟨eq,?_⟩
  rw [eq] at hp
  have hnn : 0 ≤ v 5 0 := by
    apply nonneg_of_mul_nonneg_right _ (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3))
    linarith
  apply lt_of_le_of_ne hnn
  intro hz
  apply hne
  funext i
  by_cases e : i = 5
  · subst i
    exact plane_zero hz.symm (eq.trans hz.symm)
  exact fixed hv e

/-- An upper bound in tenths, including the unused diagonal entry. -/
def upper : V → ℤ := ![14,13,-3,1,13,0,-9,8,1,-13,1,-9,-13,-2,-11,-13]

def upperCheck (d : Point) (k : ℤ) : Bool :=
  let a := plus d.1 d.2
  let x := times (100,0) (times a a)
  let y := times (k*k,0) (dp d d)
  if 0 ≤ k then nn (minus y x)
  else nn (minus (0,0) a) && nn (minus x y)

lemma verified : ∀ j : V, upperCheck (diff (data.P 5) (data.P j)) (upper j) := by
  decide +kernel

lemma upper_sound (d : Point) (k : ℤ) (h : upperCheck d k) :
    10 * (val d.1 + val d.2) ≤ (k:ℝ) * ‖asPlane d‖ := by
  have hn : ‖asPlane d‖ ^ 2 = val (dp d d) := by
    simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs,dp]
    ring
  have hx : val (times (100,0) (times (plus d.1 d.2) (plus d.1 d.2))) =
      (10 * (val d.1 + val d.2))^2 := by
    simp only [val_times,val_plus,show val (100,0) = 100 by norm_num [val]]
    ring
  have hy : val (times (k*k,0) (dp d d)) = ((k:ℝ)*‖asPlane d‖)^2 := by
    rw [val_times,mul_pow,hn]
    simp [val,sq]
  unfold upperCheck at h
  split at h
  · rename_i hk
    have he := nn_sound h
    rw [val_minus,hy,hx] at he
    have hp : 0 ≤ (k:ℝ)*‖asPlane d‖ := mul_nonneg (by exact_mod_cast hk) (norm_nonneg _)
    exact le_of_sq_le_sq (by linarith) hp
  rename_i hk
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  have he := nn_sound hb
  rw [val_minus,hx,hy] at he
  have hz := nn_sound ha
  rw [val_minus,val_zero,val_plus] at hz
  have hh := le_of_sq_le_sq
    (show (-((k:ℝ)*‖asPlane d‖))^2 ≤ (-(10 * (val d.1 + val d.2)))^2 by linarith)
    (by linarith)
  exact neg_le_neg_iff.mp hh

lemma asPlane_diff (a b : Point) : asPlane (diff a b) = asPlane a - asPlane b := by
  ext j
  fin_cases j <;> simp [diff]

def term (v : Velocity 16) (i j : V) : ℝ :=
  ⟪X i-X j,v i-v j⟫ / ‖X i-X j‖

lemma term_upper {v : Velocity 16} (hv : Admissible (M data) (start data) v)
    (hne : v ≠ 0) (j : V) (hj : j ≠ 5) :
    term v 5 j ≤ (upper j : ℝ) * v 5 0 / 10 := by
  obtain ⟨eq,hp⟩ := ray hv hne
  have hl := checked.side_pos
  have hs : 0 < level data := div_pos (by norm_num) (sq_pos_of_pos hl)
  have hd : 0 < ‖X 5-X j‖ := by
    have hg := checked.feasible.1 5 j (Ne.symm hj)
    apply norm_pos_iff.mpr
    intro h
    change X 5-X j = 0 at h
    change level data + 0 ≤ ‖X 5-X j‖^2 at hg
    rw [h,norm_zero] at hg
    linarith
  have h := upper_sound _ _ (verified j)
  let d := diff (data.P 5) (data.P j)
  have he : X 5 - X j = (val data.L)⁻¹ • asPlane d := by
    rw [show asPlane d = _ from asPlane_diff _ _,smul_sub]
    rfl
  unfold term
  apply (div_le_iff₀ hd).mpr
  rw [he,fixed hv hj,sub_zero,real_inner_smul_left,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hl),inner_plane,asPlane_zero,asPlane_one,eq]
  have ht : 10 * (val d.1 + val d.2) ≤ (upper j:ℝ)*‖asPlane d‖ := h
  linarith only [mul_le_mul_of_nonneg_left ht (mul_nonneg (inv_pos.mpr hl).le hp.le)]

lemma bound_sum : ∑ j ∈ univ.erase (5:V), (upper j : ℝ) = -22 := by
  have h5 : upper 5 = 0 := by decide +kernel
  have hsum : ∑ j, upper j = -22 := by decide +kernel
  have he := sum_erase_add _ upper (mem_univ (5:V))
  rw [h5,add_zero,hsum] at he
  exact_mod_cast he

lemma gradient_formula {v : Velocity 16} (hv : Admissible (M data) (start data) v) :
    gradient T X v = ∑ j ∈ univ.erase (5:V), term v 5 j := by
  rw [gradient_apply,T]
  have hd : Disjoint ((univ.erase (5 : V)).image (fun j => (5,j)))
      (univ.filter fun e : V × V => e.1 ≠ 5 ∧ e.2 ≠ 5 ∧ e.1 < e.2) := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    obtain ⟨j,_,rfl⟩ := mem_image.mp h1
    exact (mem_filter.mp h2).2.1 rfl
  rw [sum_union hd, sum_image (by intro a _ b _ he; exact congrArg Prod.snd he)]
  refine add_eq_left.mpr (sum_eq_zero ?_)
  intro e he
  obtain ⟨_,hi,hj,_⟩ := mem_filter.mp he
  simp [fixed hv hi,fixed hv hj]

theorem descent : Geometry.Fourth.Descent T inward offset (level data) X := by
  intro v hv hn
  have ha := (cone_iff X inward (start data) v).mp hv
  rw [gradient_formula ha]
  apply lt_of_le_of_lt (sum_le_sum (fun j hj => term_upper ha hn j (mem_erase.mp hj).1))
  rw [← sum_div,← sum_mul,bound_sum]
  have hp := (ray ha hn).2
  linarith

end Separation.Fourth.Example16
end
