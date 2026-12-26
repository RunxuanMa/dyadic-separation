import Separation.FourthRank
import Separation.Fourth10Exclusion

/-! Specialization to the ordinary unit-square question with unordered pairs.
The right limit is proved here, not assumed equal to the old optimum. -/
noncomputable section
namespace Separation.Fourth.Unit
open Geometry Geometry.Fourth Distance Filter Topology
open scoped RealInnerProductSpace

def edges (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun e => e.1 < e.2)

variable {m : ℕ} {s : ℝ}

lemma once (hm : 2 ≤ m) : Compare.Once (edges m) := by
  refine ⟨⟨⟨(⟨0,by omega⟩,⟨1,by omega⟩), Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,show (0:ℕ) < 1 by decide⟩⟩,?_,?_⟩,?_⟩
  · exact fun _ he => ne_of_lt (Finset.mem_filter.mp he).2
  · intro i j h
    simpa [edges] using lt_or_gt_of_ne h
  exact fun i j h h' => lt_asymm (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp h').2

lemma interior : StrictRoom inward offset := by
  let p : Plane := WithLp.toLp 2 ![(1:ℝ)/2,(1:ℝ)/2]
  refine ⟨p,?_⟩
  rintro ⟨i,a⟩
  rw [inner_inward,offset]
  have he : p i = 1/2 := by fin_cases i <;> rfl
  rw [he]
  cases a <;> norm_num

def F (m : ℕ) (s : ℝ) := best (edges m) inward offset s

def rightValue (m : ℕ) (s : ℝ) :=
  maximumScore (edges m) (Trace inward offset (s^2))

def room (m : ℕ) (s : ℝ) :=
  ∃ t : ℝ, s < t ∧ (levelAt (V := Fin m) inward offset t).Nonempty

lemma strict_feasible (hs : 0 < s) (hr : room m s) :
    ∃ x : Fin m → Plane, ∃ u, 0 < u ∧ RealFeas inward offset (s^2) x u := by
  obtain ⟨t,ht,x,hx⟩ := hr
  change RealFeas inward offset (t^2) x 0 at hx
  refine ⟨x,t^2-s^2,sub_pos.mpr (pow_lt_pow_left₀ ht hs.le (by decide)),?_,hx.2⟩
  intro i j h
  simpa only [add_sub_cancel,add_zero] using hx.1 i j h

lemma difference (m : ℕ) (s h : ℝ) :
    rightValue m s - F m (s+h) = rightLoss (edges m) inward offset s h := by
  rw [← right_identity,jump,sub_sub_sub_cancel_left]
  rfl

theorem right_limit (hm : 2 ≤ m) (hs : 0 < s) (hr : room m s) :
    Tendsto (fun h => F m (s+h)) (𝓝[>] 0) (𝓝 (rightValue m s)) := by
  have hz : Tendsto (fun h => rightValue m s - F m (s+h)) (𝓝[>] 0) (𝓝 0) := by
    simp_rw [difference,← right_identity]
    rcases right_expansion (once hm).1 Example10.square_wide hs
        (Compare.compact _) (strict_feasible hs hr) with h|⟨a,_,_,_,h⟩
    · exact tendsto_const_nhds.congr' (h.mono fun _ he => (sub_eq_zero.mpr he).symm)
    have hv := h.mul (pow_tends_zero (exp_pos (bestDepth (edges m) inward offset (s^2))))
    rw [mul_zero] at hv
    refine hv.congr' ?_
    filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin] with t ht
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht _).ne'
  simpa using hz.const_sub (rightValue m s)

def HasFourth (m : ℕ) (s : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ Tendsto (fun h => (rightValue m s - F m (s+h)) / h ^ (1/4 : ℝ))
    (𝓝[>] 0) (𝓝 c)

lemma equivalent (m : ℕ) (s : ℝ) :
    HasFourth m s ↔ FourthRoot (edges m) inward offset s := by
  simp only [HasFourth,FourthRoot,difference]

theorem criterion (hm : 2 ≤ m) (hs : 0 < s) (hr : room m s) :
    HasFourth m s ↔
      (∀ x ∈ Winners (edges m) inward offset (s^2), carries x inward offset (s^2) 1) ∧
      ∃ x ∈ Winners (edges m) inward offset (s^2), ¬ carries x inward offset (s^2) 2 :=
  (equivalent m s).trans (fourth_root_test (once hm).1 Example10.square_wide interior hs
    (Compare.compact _) (strict_feasible hs hr))

theorem obstruction (hm : 2 ≤ m) (hs : 0 < s) (hr : room m s)
    {x : Fin m → Plane} (hx : x ∈ Winners (edges m) inward offset (s^2))
    (hl : loadRank x inward offset (s^2) 0 ≤ 1) : ¬ HasFourth m s := by
  intro h
  have he := fourth_needs_two (once hm).1 Example10.square_wide hs
    (Compare.compact _) (strict_feasible hs hr) hx ((equivalent m s).mp h)
  omega

end Separation.Fourth.Unit
