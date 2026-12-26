import PhaseCover

/-! The trial cost has sublinear oscillation on the full period. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter

variable {j : ℕ}

lemma cost_exists_min (p : Params j) : ∃ m, ∀ t, cost p m ≤ cost p t := by
  obtain ⟨m,_,h⟩ := exists_min_image _ (cost p) (show (residues (P j)).Nonempty from
    ⟨0,mem_res.mpr ⟨le_rfl,p_pos j⟩⟩)
  exact ⟨m,fun t => (h _ (res_emod (p_pos j) t)).trans_eq ((cost_cyclic p).mod t)⟩

def lowest (p : Params j) := Classical.choose (cost_exists_min p)
def bottom (p : Params j) := cost p (lowest p)
def aboveMin (p : Params j) (m : ℤ) := cost p m - bottom p

lemma aboveMin_lowest (p : Params j) : aboveMin p (lowest p) = 0 := sub_self _
lemma bottom_le (p : Params j) (m : ℤ) : bottom p ≤ cost p m :=
  Classical.choose_spec (cost_exists_min p) m
lemma aboveMin_nn (p : Params j) (m : ℤ) : 0 ≤ aboveMin p m := sub_nonneg.mpr (bottom_le p m)

lemma bottom_nonpos (hj : 3 ≤ j) (p : Params j) : bottom p ≤ 0 := by
  have h := sum_le_sum (s := residues (P j)) (fun i _ => bottom_le p i)
  rw [cost_mean hj,sum_const,nsmul_eq_mul,res_card (p_pos j)] at h
  exact nonpos_of_mul_nonpos_right h (by exact_mod_cast p_pos j : (0:ℝ) < P j)

lemma aboveMin_pair (hj : 3 ≤ j) (p : Params j) (m : ℤ) :
    aboveMin p (m+X j) + aboveMin p (m-X j) ≤ 2*aboveMin p m+100000 := by
  unfold aboveMin; linarith [(abs_le.mp (cost_second_abs hj p m)).2]

theorem aboveMin_shift (hj : 3 ≤ j) (p : Params j) (m : ℤ) {B : ℕ} {d : ℤ} (hd : |d| ≤ B) :
    aboveMin p (m+d*X j) + 100000 ≤ 2^B * (aboveMin p m + 100000) := by
  induction B generalizing d with
  | zero =>
    have : d = 0 := by rw [abs_le] at hd; omega
    simp [this]
  | succ B ih =>
    rw [abs_le] at hd
    rw [pow_succ]
    by_cases hz : d = 0
    · have hh := ih (d := d) (by rw [hz]; simp)
      linarith [aboveMin_nn p (m+d*X j)]
    rcases le_total 0 d with h|h
    · have hh := ih (d := d-1) (by rw [abs_le]; omega)
      have he := aboveMin_pair hj p (m+(d-1)*X j)
      rw [show m+(d-1)*X j+X j = m+d*X j by ring] at he
      linarith [aboveMin_nn p (m+(d-1)*X j-X j)]
    · have hh := ih (d := d+1) (by rw [abs_le]; omega)
      have he := aboveMin_pair hj p (m+(d+1)*X j)
      rw [show m+(d+1)*X j-X j = m+d*X j by ring] at he
      linarith [aboveMin_nn p (m+(d+1)*X j+X j)]

theorem aboveMin_small {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (p : Params j) (m : ℤ), aboveMin p m ≤ ε*P j := by
  obtain ⟨B,hB⟩ := phase_cover (show 0 < ε/6400 by positivity)
  filter_upwards [eventually_ge_atTop 3,hB,
    absorb_period (2^B*100000) (show 0 < ε/2 by positivity)] with j hj hcover hC
  intro p m
  obtain ⟨d,w,u,heq,hd,hu,hu'⟩ := hcover (lowest p) m
  have h₁ := aboveMin_shift hj p (lowest p) hd
  rw [aboveMin_lowest,zero_add] at h₁
  have h₂ := cost_dist hj p (lowest p+d*X j+P j*w) u
  rw [← heq,cost_cyclic p _ (lowest p+d*X j)
      (show P j ∣ lowest p+d*X j+P j*w-(lowest p+d*X j) from ⟨w,by ring⟩),
    abs_of_nonneg (by exact_mod_cast hu : (0:ℝ) ≤ u)] at h₂
  unfold aboveMin at h₁ ⊢; linarith [(abs_le.mp h₂).2]

lemma aboveMin_period (p : Params j) (m a : ℤ) :
    aboveMin p (m+P j*a) = aboveMin p m := by
  unfold aboveMin
  rw [cost_cyclic p _ m (show P j ∣ m+P j*a-m from ⟨a,by ring⟩)]

/-- There is a pair in the comparison arc with bounded cost above the global minimum. -/
theorem near_pair : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ p : Params j,
    ∃ m : ℤ, P j-3*X j ≤ 2*m ∧ 2*m ≤ X j ∧
      aboveMin p m + aboveMin p (m+X j) ≤ C := by
  obtain ⟨B,hB⟩ := phase_cover (by norm_num : (0:ℝ) < 1/100)
  refine ⟨3*(2^B*100000),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 3,hB] with j hj h
  intro p
  obtain ⟨d,w,u,he,hd,hu,hu'⟩ := h (lowest p) (P j/8)
  have hr : 27518078*P j < 100000000*X j ∧ 100000000*X j < 27518080*P j :=
    ratio_bounds hj
  have hp := (geom_bounds hj).2.2
  have hu'' : 100*u ≤ P j := by exact_mod_cast (show 100*(u:ℝ) ≤ P j by linarith)
  let m := lowest p+d*X j+P j*w
  have hs : P j/8 = m+u := he
  refine ⟨m,by omega,by omega,?_⟩
  have h₁ := aboveMin_shift hj p (lowest p) hd
  rw [aboveMin_lowest,zero_add,← aboveMin_period p (lowest p+d*X j) w] at h₁
  change aboveMin p m+100000 ≤ _ at h₁
  linarith [aboveMin_pair hj p m,aboveMin_nn p (m-X j)]

end Separation.Square.InfiniteJumps.Grid
