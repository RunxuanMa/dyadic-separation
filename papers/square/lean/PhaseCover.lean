import Uniform
import Atoms

/-! Uniform coverage by bounded horizontal shifts and a short diagonal remainder. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Filter

theorem grid_grows (B : ℝ) : ∀ᶠ j in atTop,
    B ≤ (W j:ℝ) ∧ B ≤ (V j:ℝ) ∧ B ≤ (P j:ℝ) := by
  obtain ⟨a,ha⟩ := exists_nat_gt B
  filter_upwards [eventually_ge_atTop a] with j hj
  have ht := lower j
  have hu : M j ≤ period j := by
    unfold period
    nlinarith [Nat.mul_le_mul_left (M j) (show 1 ≤ k j by omega)]
  unfold W V P
  exact ⟨ha.le.trans (by exact_mod_cast (show a ≤ M j by omega)),
    ha.le.trans (by exact_mod_cast (show a ≤ k j by omega)),
    ha.le.trans (by exact_mod_cast (show a ≤ period j by omega))⟩

theorem grid_grows_int (B : ℤ) : ∀ᶠ j in atTop, B ≤ W j ∧ B ≤ V j ∧ B ≤ P j := by
  filter_upwards [grid_grows B] with j h
  exact_mod_cast h

theorem absorb_period (A : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, A ≤ ε * (P j:ℝ) := by
  filter_upwards [grid_grows (A/ε)] with j h
  rw [mul_comm]
  exact (div_le_iff₀ he).mp h.2.2

lemma hor_err {j : ℕ} (hj : 3 ≤ j) :
    |(X j:ℝ)-Peaks.z*P j| ≤ 2 := by
  have hl : 39*(L j:ℝ) = 3*(V j:ℝ)+9*W j := by
    unfold W V; exact_mod_cast (dual_formula j).1
  have hx : (X j:ℝ) = 2*(L j:ℝ)*V j := by exact_mod_cast hor_step j
  have hp : (P j:ℝ) = 2*(W j:ℝ)*V j := by exact_mod_cast area j
  have he : ((X j:ℝ)-Peaks.z*P j)*(3*V j + Peaks.s*W j) = 6*V j := by
    rw [hx,hp,Peaks.z,show (L j:ℝ) = (3*(V j:ℝ)+9*W j)/39 by linarith]
    have hs := congrArg (fun x => x*(W j:ℝ)^2*V j) Peaks.sq
    have hq := congrArg (fun x => x*(V j:ℝ)) (square_defect j)
    dsimp at hs hq
    linarith
  have hn : 0 < (V j:ℝ) := by linarith [(sizes hj).2.1]
  have hw : 0 ≤ Peaks.s*(W j:ℝ) := mul_nonneg (by linarith [Peaks.s_range.1])
    (by linarith [(sizes hj).1])
  apply le_of_mul_le_mul_right _ (show 0 < 3*(V j:ℝ)+Peaks.s*W j by linarith)
  rw [← abs_of_pos (show 0 < 3*(V j:ℝ)+Peaks.s*W j by linarith),← abs_mul,he,abs_of_pos
    (show 0 < 6*(V j:ℝ) by linarith),abs_of_pos (by linarith)]
  linarith

lemma ideal_step {ε : ℝ} (he : 0 < ε) :
    ∃ q p : ℤ, ε/3 < q*Peaks.z+(p:ℝ) ∧ q*Peaks.z+(p:ℝ) < 2*ε/3 := by
  have hd : Dense (AddSubgroup.closure {Peaks.z, (1:ℝ)} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by rw [div_one]; exact Peaks.irrational_z)
  obtain ⟨x,hx,h₁,h₂⟩ := hd.exists_between (show ε/3 < 2*ε/3 by linarith)
  have hx' : ∃ q p : ℤ, x = q*Peaks.z+(p:ℝ) := by
    change x ∈ AddSubgroup.closure {Peaks.z, (1:ℝ)} at hx
    clear h₁ h₂
    induction hx using AddSubgroup.closure_induction with
    | mem x h =>
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
      rcases h with rfl|rfl
      · exact ⟨1,0,by simp⟩
      exact ⟨0,1,by simp⟩
    | zero => exact ⟨0,0,by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨q,p,rfl⟩ := hx
      obtain ⟨r,s,rfl⟩ := hy
      exact ⟨q+r,p+s,by push_cast; ring⟩
    | neg x _ hx =>
      obtain ⟨q,p,rfl⟩ := hx
      exact ⟨-q,-p,by push_cast; ring⟩
  obtain ⟨q,p,rfl⟩ := hx'
  exact ⟨q,p,h₁,h₂⟩

theorem small_step {ε : ℝ} (he : 0 < ε) :
    ∃ q p : ℤ, ∀ᶠ j in atTop, ε/4*(P j:ℝ) ≤ ((q*X j+p*P j:ℤ):ℝ) ∧
      ((q*X j+p*P j:ℤ):ℝ) ≤ ε*P j := by
  obtain ⟨q,p,h₁,h₂⟩ := ideal_step he
  refine ⟨q,p,?_⟩
  filter_upwards [eventually_ge_atTop 3,
    absorb_period (2*|(q:ℝ)|) (show 0 < ε/12 by positivity)] with j hj hh
  have hp : 0 ≤ (P j:ℝ) := by exact_mod_cast (p_pos j).le
  have hd : |(q:ℝ)*((X j:ℝ)-Peaks.z*P j)| ≤ 2*|(q:ℝ)| := by
    rw [abs_mul,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (hor_err hj) (abs_nonneg _)
  rw [abs_le] at hd
  simp only [Int.cast_add,Int.cast_mul]
  constructor <;> linarith [mul_le_mul_of_nonneg_right h₁.le hp,
    mul_le_mul_of_nonneg_right h₂.le hp]

def Cover (j : ℕ) (B : ℕ) (ε : ℝ) := ∀ m t : ℤ,
  ∃ d w u : ℤ, t = m + d*X j + P j*w + u ∧ |d| ≤ B ∧ 0 ≤ u ∧ (u:ℝ) ≤ ε*P j

theorem phase_cover {ε : ℝ} (he : 0 < ε) : ∃ B : ℕ, ∀ᶠ j in atTop, Cover j B ε := by
  obtain ⟨q,p,h⟩ := small_step he
  obtain ⟨B,hB⟩ := exists_nat_gt (4/ε*|(q:ℝ)|)
  refine ⟨B,?_⟩
  filter_upwards [h] with j hh
  intro m t
  let r := q*X j+p*P j
  let x := (t-m)%P j
  have hp : (0:ℝ) < P j := by exact_mod_cast p_pos j
  have hr : 0 < r := by
    exact_mod_cast lt_of_lt_of_le (by positivity : 0 < ε/4*(P j:ℝ)) hh.1
  have hx : 0 ≤ x := Int.emod_nonneg _ (p_pos j).ne'
  have hx' : x < P j := Int.emod_lt_of_pos _ (p_pos j)
  have hu := Int.emod_nonneg x hr.ne'
  have hu' := Int.emod_lt_of_pos x hr
  have hd := Int.ediv_nonneg hx hr.le
  have ha := Int.emod_add_mul_ediv x r
  have hb : x + P j*((t-m)/P j) = t-m := Int.emod_add_mul_ediv _ _
  refine ⟨x/r*q,(t-m)/P j+x/r*p,x%r,?_,?_,hu,
    le_trans (by exact_mod_cast hu'.le : ((x%r:ℤ):ℝ) ≤ r) hh.2⟩
  · have ht := congrArg (fun s => x/r*s) (show r = q*X j+p*P j from rfl)
    dsimp at ht; linarith
  · have hb' : (r:ℝ)*((x/r:ℤ):ℝ) ≤ P j := by
      exact_mod_cast (show r*(x/r) ≤ P j by linarith)
    have hd' : (0:ℝ) ≤ ((x/r:ℤ):ℝ) := by exact_mod_cast hd
    have hd'' : ((x/r:ℤ):ℝ) ≤ 4/ε := by
      rw [le_div_iff₀ he]
      apply le_of_mul_le_mul_right _ hp
      linarith [mul_le_mul_of_nonneg_right hh.1 hd']
    have hg := (mul_le_mul_of_nonneg_right hd'' (abs_nonneg (q:ℝ))).trans hB.le
    rw [abs_mul,abs_of_nonneg hd]
    exact_mod_cast hg

end Separation.Square.InfiniteJumps.Grid
