import Clusters

/-! Restoring only boundary normals can only increase the first variation. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Geometry
open scoped RealInnerProductSpace

def resetAxis (x y : ℝ) := if x=0 ∨ x=1 then x else y

def restore {j : ℕ} (y : Config (population j)) (i : Idx j) : Plane :=
  WithLp.toLp 2 (fun a => resetAxis (ref j i a) (y i a))

variable {j : ℕ}

lemma ref_inside (hj : 3 ≤ j) (i : Idx j) : Inside (ref j i) := by
  have hw : (0:ℝ) < W j := by linarith [(sizes hj).1]
  have hv : (0:ℝ) < V j := by linarith [(sizes hj).2.1]
  have hx : (0:ℝ) ≤ ix i ∧ (ix i:ℝ) ≤ W j := by
    exact_mod_cast (show 0 ≤ ix i ∧ ix i ≤ W j from col_range (number j i))
  have hy : (0:ℝ) ≤ iy i ∧ (iy i:ℝ) ≤ V j := by
    exact_mod_cast (show 0 ≤ iy i ∧ iy i ≤ V j from row_range (number j i))
  rw [← ref_x hj i] at hx
  rw [← ref_y hj i] at hy
  intro a
  fin_cases a
  · change 0 ≤ ref j i 0 ∧ ref j i 0 ≤ 1
    exact ⟨nonneg_of_mul_nonneg_right hx.1 hw,
      le_of_mul_le_mul_left (by simpa using hx.2) hw⟩
  · change 0 ≤ ref j i 1 ∧ ref j i 1 ≤ 1
    exact ⟨nonneg_of_mul_nonneg_right hy.1 hv,
      le_of_mul_le_mul_left (by simpa using hy.2) hv⟩

lemma reset_le {x u y : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    (x-u)*(y-resetAxis x y) ≤ 0 := by
  unfold resetAxis
  split
  next h =>
    rcases h with rfl|rfl
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  simp

theorem work_restore (hj : 3 ≤ j) {y : Config (population j)} (hy : ∀ i, Inside (y i)) :
    work (ref j) y ≤ work (ref j) (restore (j := j) y) := by
  unfold work force
  apply sum_le_sum
  intro i _
  rw [sum_inner,sum_inner]
  apply sum_le_sum
  intro l _
  rw [← sub_nonpos,← inner_sub_right,sub_sub_sub_cancel_right,direction,real_inner_smul_left]
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  simp only [RCLike.inner_apply,conj_trivial,PiLp.sub_apply]
  rw [mul_comm,mul_comm (y i 1-restore (j := j) y i 1)]
  exact add_nonpos (reset_le (ref_inside hj l 0) (hy i 0))
    (reset_le (ref_inside hj l 1) (hy i 1))

def Realizes (p : Params j) (y : Config (population j)) (f : ℤ → ℝ) : Prop :=
  Cyclic (P j) f ∧ (∀ z, f (-z) = -f z) ∧ pack j p.t f = restore (j := j) y

lemma CheapPair.first (hj : 3 ≤ j) {p : Params j} {f : ℤ → ℝ} (h : CheapPair p f)
    {A : ℝ} {y y' : Config (population j)} (hy : ∀ i, Inside (y' i))
    (ht : total y' = total y) (hc : Close j A y') (hr : Realizes p y' f) :
    FirstPair p y A := by
  obtain ⟨m,e,he,h₁,h₂,h₃,h₄,hs⟩ := h
  obtain ⟨hf,ho,hp⟩ := hr
  refine ⟨y',ht,hc,m,e,he,h₁,h₂,h₃,h₄,?_⟩
  rw [expense_eq hj p hf ho,hp] at hs
  have hw := mul_le_mul_of_nonneg_left (work_restore hj hy) (k_pos hj).le
  have ha : 0 < 2*p.A := by linarith [p.amp.1]
  apply le_of_mul_le_mul_left _ ha
  unfold aboveMin cost at hs
  linarith [mul_le_mul_of_nonneg_left hw ha.le,p.amp.1]

open Filter Jump

/-- A sequence-free formulation of the two remaining geometric steps.
The outer quantification of C lets the cost cutoff be fixed first. -/
def MatchedLocalization : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ A : ℝ, ∃ B : ℕ, ∀ᶠ j in atTop, ∃ p : Params j,
    ∀ y : Config (population j), Above (spacing j p.u) y →
      ∃ y' : Config (population j), total y' = total y ∧ Close j A y' ∧
        (∀ i, Inside (y' i)) ∧ ∃ f : ℤ → ℝ, Realizes p y' f ∧
          (expense p f ≤ C → Localized p B f)

theorem infinite_of_matched (h : MatchedLocalization) : {n : ℕ | 0 < J n}.Infinite := by
  obtain ⟨C,hc,ha⟩ := above_threshold
  obtain ⟨A,B,hb⟩ := h C hc
  apply infinite_of_first_variations A
  filter_upwards [large_eventually,ha,hb,localized_pair C B] with j hj h₁ h₂ h₃
  obtain ⟨p,hp⟩ := h₂
  refine ⟨p,firstCurvature hj p,?_⟩
  intro y hy
  obtain ⟨y',he,hl,hi,f,hr,hh⟩ := hp y hy
  have hd : CheapPair p f := by
    rcases le_total C (expense p f) with h|h
    · exact h₁ p f h
    exact h₃ p f h (hh h)
  exact hd.first hj.1 hi he hl hr

end Separation.Square.InfiniteJumps.Grid
