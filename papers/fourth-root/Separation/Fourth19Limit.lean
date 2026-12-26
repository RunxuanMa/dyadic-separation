import Separation.Fourth19Bridge
import Separation.FourthLocal

/-!
# A sharp nineteen-site local maximizer with a fourth-root score loss

The objective sums one copy of each unordered distance. No hypothesis about
global right-trace optimality is made.
-/
noncomputable section
namespace Separation.Fourth19
open Separation.Fourth Separation.Deletion Filter Topology
open scoped RealInnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def objective : Finset (Site × Site) :=
  Finset.univ.filter (fun e => e.1 < e.2)

theorem pair_list : Geometry.PairList objective where
  existsPair := ⟨(0,9),by simp [objective]⟩
  proper := by
    intro e he
    exact ne_of_lt (Finset.mem_filter.mp he).2
  covers := by
    intro i j h
    simpa [objective] using lt_or_gt_of_ne h

lemma top_y : X 9 1 = 1 := by
  change (val side)⁻¹ * val side = 1
  exact inv_mul_cancel₀ side_pos.ne'

lemma bottom_y : X 3 1 = 0 := by
  change (val side)⁻¹ * val (0,0) = 0
  simp

lemma kernel_components {w : Vel ℝ} (h : Kernel0 w) :
    (∀ i, (w i).1 = 0) ∧ (∀ i, i ≠ 9 → (w i).2 = 0) ∧ (w 9).2 ≤ 0 := by
  unfold Kernel0 at h
  refine ⟨?_,?_,?_⟩
  · intro i
    fin_cases i <;> simp <;> grind
  · intro i
    fin_cases i <;> simp <;> grind
  · grind

lemma first_motion {v : Physical} (hv : Admissible model start v) (hn : v ≠ 0) :
    (∀ i, v i 0 = 0) ∧ (∀ i, i ≠ 9 → v i 1 = 0) ∧ v 9 1 < 0 := by
  rw [start_eq] at hv
  obtain ⟨w,rfl⟩ := physical_onto v
  have hw : admissible initial w := (cone_iff (fun _ h => h) w).mp hv
  obtain ⟨hx,hy,ht⟩ := kernel_components (frozen0 w hw)
  have hu : ∀ i, physical w i 0 = 0 := hx
  have hv' : ∀ i, i ≠ 9 → physical w i 1 = 0 := by
    intro i hi
    rw [physical_y,hy _ hi,mul_zero]
  refine ⟨hu,hv',lt_of_le_of_ne (mul_nonpos_of_nonneg_of_nonpos c_pos.le ht) ?_⟩
  intro h
  apply hn
  funext i
  ext k
  fin_cases k
  · exact hu i
  by_cases hi : i = 9
  · subst i; exact h
  exact hv' i hi

theorem strict_descent :
    Geometry.Fourth.Descent objective inward offset (spacing^2) X := by
  intro v hv hn
  obtain ⟨hx,hy,ht⟩ := first_motion ((Geometry.cone_iff X inward start v).mp hv) hn
  rw [Distance.gradient_apply]
  apply Finset.sum_neg'
  · rintro ⟨i,j⟩ _
    apply div_nonpos_of_nonpos_of_nonneg _ (norm_nonneg _)
    simp only [inner_plane,PiLp.sub_apply,hx,sub_self,mul_zero,zero_add]
    by_cases hi : i = 9
    · subst i
      by_cases hj : j = 9
      · subst j; simp
      rw [top_y,hy j hj,sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (inside _ _).2) ht.le
    rw [hy i hi]
    by_cases hj : j = 9
    · subst j
      rw [top_y,zero_sub]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (inside _ _).2)
        (neg_nonneg.mpr ht.le)
    rw [hy j hj,sub_self,mul_zero]
  · refine ⟨(3,9),by simp [objective],?_⟩
    apply div_neg_of_neg_of_pos _ (lt_of_lt_of_le spacing_pos
      (pair_classification 3 9 (by decide)).1)
    simp only [inner_plane,PiLp.sub_apply,hx,hy 3 (by decide),bottom_y,top_y]
    linarith

/-- In every sufficiently small fixed ball in the unit square, the
nineteen-site sum of distances has a positive fourth-root coefficient in
ordinary separation at 2 - √3. The squared-spacing jet minimum is attained. -/
theorem local_fourth_root :
    ∀ᶠ R : ℝ in 𝓝[>] 0, ∃ a, 0 < a ∧
      IsLeast {q | ∃ v, Geometry.jetAt inward offset (spacing^2) X v ∧
        -Distance.gradient objective X v = q} a ∧
      Tendsto (fun h => Geometry.Fourth.nearLoss objective inward offset (spacing^2)
        X R (2*spacing*h+h^2) / h ^ (1/4 : ℝ)) (𝓝[>] 0)
        (𝓝 (a * (2*spacing) ^ (1/4 : ℝ))) :=
  Geometry.Fourth.sharpFourth pair_list spacing_pos on_trace strict_descent
    has_contact exact_rounds

end Separation.Fourth19
