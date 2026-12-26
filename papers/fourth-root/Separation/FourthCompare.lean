import Separation.Fourth16Arithmetic
import Separation.Main

/-! Exact strict comparison of two square configurations. Both certificates use
integer squared inequalities. There is no rounding operation in the proof. -/
noncomputable section
namespace Separation.Fourth.Compare
open Geometry Distance Finset
open scoped RealInnerProductSpace
variable {n : ℕ}

def locate (L : Q) (p : Point) := (val L)⁻¹ • asPlane p

def rawSq (p q : Point) := dp (diff p q) (diff p q)

lemma exactSq (L : Q) (p q : Point) :
    ‖locate L p - locate L q‖^2 = val (rawSq p q)/(val L)^2 := by
  have hp (x y : Plane) : ‖x-y‖^2 = (x 0-y 0)^2 + (x 1-y 1)^2 := by
    simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs]
  rw [hp]
  simp only [locate,PiLp.smul_apply,smul_eq_mul,asPlane_zero,asPlane_one,rawSq,dp,diff,
    val_minus,val_plus,val_times,div_eq_mul_inv,← inv_pow]
  ring

def major (L : Q) (p q : Point) (k : ℤ) : Bool :=
  decide (0 ≤ k) && nn (minus (times (k*k,0) (times L L)) (times (1000000,0) (rawSq p q)))
def minor (L : Q) (p q : Point) (k : ℤ) : Bool :=
  nn (minus (times (1000000,0) (rawSq p q)) (times (k*k,0) (times L L)))

lemma squareDiff (L : Q) (p q : Point) (k : ℤ) (h : 0 < val L) :
    val (times (1000000,0) (rawSq p q)) - val (times (k*k,0) (times L L)) =
      ((1000*‖locate L p - locate L q‖)^2 - (k:ℝ)^2)*(val L)^2 := by
  rw [mul_pow,exactSq,val_times,val_times,val_times]
  rw [show val (1000000,0) = 1000000 by norm_num [val],
    show val (k*k,0) = (k:ℝ)*k by simp [val]]
  field_simp
  ring

lemma major_sound {L : Q} {p q : Point} {k : ℤ} (h : 0 < val L) (h1 : major L p q k) :
    1000 * ‖locate L p - locate L q‖ ≤ (k:ℝ) := by
  obtain ⟨hn,hp⟩ := Bool.and_eq_true_iff.mp h1
  have hh := nn_sound hp
  rw [val_minus] at hh
  have hz : (0:ℝ) ≤ k := by exact_mod_cast (of_decide_eq_true hn : 0 ≤ k)
  have hu := nonpos_of_mul_nonpos_left ((squareDiff L p q k h).symm.trans_le
    (by linarith only [hh])) (sq_pos_of_pos h)
  nlinarith

lemma minor_sound {L : Q} {p q : Point} {k : ℤ} (h : 0 < val L) (h1 : minor L p q k) :
    (k:ℝ) ≤ 1000 * ‖locate L p - locate L q‖ := by
  have hh := nn_sound h1
  rw [val_minus,squareDiff _ _ _ _ h] at hh
  have hu := nonneg_of_mul_nonneg_left hh (sq_pos_of_pos h)
  nlinarith [norm_nonneg (locate L p - locate L q)]

def Once (T : Finset (Fin n × Fin n)) :=
  PairList T ∧ ∀ i j, (i,j) ∈ T → (j,i) ∉ T

lemma double_score {T : Finset (Fin n × Fin n)} (ht : Once T) (X : Fin n → Plane) :
    2 * score T X = ∑ i, ∑ j, ‖X i-X j‖ := by
  let f := fun e : Fin n × Fin n => ‖X e.1-X e.2‖
  let g := fun e => if e ∈ T then f e else 0
  have hg : score T X = ∑ e, g e := by
    simp [score,g,f,Finset.sum_ite_mem]
  rw [two_mul,hg]
  conv => lhs; rhs; rw [← Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n)) g]
  rw [← sum_add_distrib,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change g (i,j) + g (j,i) = _
  by_cases he : i = j
  · subst j
    simp [g,f]
  rcases ht.1.covers i j he with h|h
  · simp [g,f,h,ht.2 _ _ h]
  simp [g,f,h,ht.2 _ _ h,norm_sub_rev (X j) (X i)]

def total (k : Fin n → Fin n → ℤ) :=
  (List.ofFn fun i => (List.ofFn (k i)).sum).sum

lemma tot (k : Fin n → Fin n → ℤ) :
    (total k : ℝ) = ∑ i, ∑ j, (k i j : ℝ) := by
  simp only [total,List.sum_ofFn,Int.cast_sum]

theorem beats {T : Finset (Fin n × Fin n)} (ht : Once T)
    {L R : Q} {X Y : Fin n → Point} {u l : Fin n → Fin n → ℤ}
    (hL : 0 < val L) (hR : 0 < val R)
    (hu : ∀ i j, major L (X i) (X j) (u i j)) (hl : ∀ i j, minor R (Y i) (Y j) (l i j))
    (hs : total u < total l) :
    score T (fun i => locate L (X i)) < score T (fun i => locate R (Y i)) := by
  apply lt_of_mul_lt_mul_left _ (by norm_num : (0:ℝ) ≤ 2)
  rw [double_score ht,double_score ht]
  apply lt_of_mul_lt_mul_left _ (by norm_num : (0:ℝ) ≤ 1000)
  have h : (total u : ℝ) < total l := by exact_mod_cast hs
  apply lt_of_le_of_lt _ (h.trans_le _)
  · rw [tot,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    exact sum_le_sum fun j _ => major_sound hL (hu i j)
  rw [tot,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun j _ => minor_sound hR (hl i j)

theorem feasible {R d : Q} {Y : Fin n → Point} {s : ℝ}
    (hr : 0 < val R) (hs : s < val d / (val R)^2)
    (hw : ∀ i f, nn (wallGap R (Y i) f))
    (hd : ∀ i j, i ≠ j → nn (minus (rawSq (Y i) (Y j)) d)) :
    (fun i => locate R (Y i)) ∈ Trace inward offset s := by
  apply mem_trace_of_positive _ _ _ _ (sub_pos.mpr hs)
  constructor
  · intro i j he
    rw [add_sub_cancel,exactSq]
    exact div_le_div_of_nonneg_right (sub_nonneg.mp
      (by simpa only [val_minus] using nn_sound (hd i j he))) (by positivity)
  intro i f
  have hh := nn_sound (hw i f)
  rw [inner_inward,offset]
  cases f with
  | mk a b =>
    cases b
    · simp only [wallGap,Bool.false_eq_true,if_false,axis_eq] at hh
      simp only [locate,Bool.false_eq_true,if_false,PiLp.smul_apply,smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hr.le) hh
    simp only [wallGap,if_true,val_minus,axis_eq] at hh
    simp only [locate,if_true,PiLp.smul_apply,smul_eq_mul,neg_le_neg_iff]
    rw [inv_mul_le_iff₀ hr,mul_one]
    exact sub_nonneg.mp hh

theorem compact (s : ℝ) : IsCompact (Level (V := Fin n) inward offset s 0) := by
  refine (isCompact_closedBall (0:Fin n → Plane) 2).of_isClosed_subset
    (isClosed_level inward offset s 0) ?_
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr
  intro i
  have h (a : Fin 2) : 0 ≤ x i a ∧ x i a ≤ 1 := by
    have h1 := hx.2 i (a,false)
    have h2 := hx.2 i (a,true)
    simp only [inner_inward,offset,if_true,Bool.false_eq_true,if_false,neg_le_neg_iff] at h1 h2
    exact ⟨h1,h2⟩
  have h1 := pow_le_pow_left₀ (h 0).1 (h 0).2 2
  have h2 := pow_le_pow_left₀ (h 1).1 (h 1).2 2
  have hm : ‖x i‖^2 ≤ 2 := by
    simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs]
    linarith
  nlinarith [norm_nonneg (x i)]

theorem excluded {T : Finset (Fin n × Fin n)} {s : ℝ} {X Y : Fin n → Plane}
    (hy : Y ∈ Trace inward offset s) (hl : score T X < score T Y) :
    X ∉ Winners T inward offset s := by
  intro he
  have h := (attained T (isCompact_trace inward offset s (compact s)) ⟨Y,hy⟩).2 Y hy
  exact hl.not_ge (he.2.symm ▸ h : score T Y ≤ score T X)

end Separation.Fourth.Compare
