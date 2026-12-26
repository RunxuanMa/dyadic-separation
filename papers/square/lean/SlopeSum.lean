import WallJump

/-! Slope averages with a fixed allowance for at most two wall indices. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter

variable {j n : ℕ} {p : Params j} {δ : ℝ}

lemma one_wall {w : ℤ} (hw : (n:ℤ) ≤ w) (m : ℤ) :
    ∑ i ∈ range n, (if w ∣ m+(i:ℤ)+1 then (1:ℝ) else 0) ≤ 1 := by
  rw [sum_boole]
  suffices h : ((range n).filter fun i : ℕ => w ∣ m+(i:ℤ)+1).card ≤ 1 by exact_mod_cast h
  refine card_le_one.mpr ?_
  intro a ha b hb
  simp only [mem_filter,mem_range] at ha hb
  have he : w ∣ (a:ℤ)-b := by
    rw [show (a:ℤ)-b = m+a+1-(m+b+1) by ring]
    exact dvd_sub ha.2 hb.2
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs he (by omega)
  omega

lemma slope_sum_error (hj : 3 ≤ j) (p : Params j)
    (hw : (n:ℤ) ≤ W j) (hv : (n:ℤ) ≤ V j) (m : ℤ) :
    |(cost p (m+n) - cost p m) - ∑ i ∈ range n, trialSlope p (m+i+1)| ≤ 8000 := by
  have he : cost p (m+n) - cost p m = ∑ i ∈ range n,
      (cost p (m+i+1) - cost p (m+i)) := by
    simpa [add_assoc] using (sum_range_sub (fun i => cost p (m+i)) n).symm
  rw [he,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  let g (w : ℤ) (i : ℕ) : ℝ := if w ∣ m+(i:ℤ)+1 then 1 else 0
  have hh : ∑ i ∈ range n, (4000*(g (W j) i+g (V j) i)) ≤ 8000 := by
    rw [← mul_sum,sum_add_distrib]
    unfold g; linarith [one_wall hw m,one_wall hv m]
  refine (sum_le_sum ?_).trans hh
  intro i _
  have h₁ := cost_step_bound hj p (m+i+1)
  rw [add_sub_cancel_right] at h₁
  have h₂ := trialSlope_bound hj p (m+i+1)
  have h₃ := (abs_sub _ _).trans (add_le_add h₁ h₂)
  unfold g
  split_ifs with h h' h'
  · linarith
  · linarith
  · linarith
  · have hi := cost_interior hj p (show InteriorIndex j (m+i+1) from ⟨h,h'⟩)
    rw [add_sub_cancel_right] at hi
    rw [hi,trialSlope]; simp

lemma Controlled.forward (h : Controlled p δ) (m : ℤ) (n : ℕ) :
    trialSlope p (m+n) ≤ trialSlope p m + n*δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,Nat.cast_succ,← add_assoc]
    linarith [(h (m+n)).1]

lemma Controlled.averages (h : Controlled p δ) (hd : 0 ≤ δ) (m : ℤ) (n : ℕ) :
    (n:ℝ)*(trialSlope p (m+n)-n*δ) ≤ ∑ i ∈ range n, trialSlope p (m+i+1) ∧
    ∑ i ∈ range n, trialSlope p (m+i+1) ≤ (n:ℝ)*(trialSlope p m+n*δ) := by
  constructor
  · rw [← nsmul_eq_mul,← card_range n,← sum_const,card_range]
    apply sum_le_sum
    intro i hi
    rw [mem_range] at hi
    have hh := h.forward (m+i+1) (n-(i+1))
    rw [show m+i+1+((n-(i+1):ℕ):ℤ) = m+n by omega] at hh
    have he : ((n-(i+1):ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le _ _
    linarith [mul_le_mul_of_nonneg_right he hd]
  · rw [← nsmul_eq_mul,← card_range n,← sum_const,card_range]
    apply sum_le_sum
    intro i hi
    rw [mem_range] at hi
    have hh := h.forward m (i+1)
    rw [Nat.cast_add,Nat.cast_one,← add_assoc] at hh
    have he : ((i+1:ℕ):ℝ) ≤ n := by exact_mod_cast (show i+1 ≤ n by omega)
    linarith [mul_le_mul_of_nonneg_right he hd]

lemma Controlled.slope (h : Controlled p δ) (hd : 0 ≤ δ) (hj : 3 ≤ j)
    (hw : (n:ℤ) ≤ W j) (hv : (n:ℤ) ≤ V j) (m : ℤ) :
    (n:ℝ)*|trialSlope p m| ≤ aboveMin p m + 8000 + n^2*δ := by
  have h₁ := (h.averages hd m n).2
  have h₂ := (h.averages hd (m-n) n).1
  have h₃ := abs_le.mp (slope_sum_error hj p hw hv m)
  have h₄ := abs_le.mp (slope_sum_error hj p hw hv (m-n))
  rw [sub_add_cancel] at h₂ h₄
  unfold aboveMin
  rw [← abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),← abs_mul,abs_le]
  simp only [abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  constructor <;> linarith [bottom_le p (m+n),bottom_le p (m-n)]

theorem small_slope (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (p : Params j) (m : ℤ), aboveMin p m ≤ C → |trialSlope p m| ≤ ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 ((C+8000)*2/ε))
  have hn' := lt_of_le_of_lt (le_max_left _ _) hn
  have hs := (div_lt_iff₀ he).mp (lt_of_le_of_lt (le_max_right _ _) hn)
  let δ := ε / (2*(n:ℝ))
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [eventually_ge_atTop 3,controlled_eventually hd,grid_grows_int n] with j hj h hg
  intro p m hm
  have hh := (h p).slope hd.le hj hg.1 hg.2.1 m
  have he' : (n:ℝ)^2*δ = n*ε/2 := by unfold δ; field_simp
  apply le_of_mul_le_mul_left _ hn'
  linarith

end Separation.Square.InfiniteJumps.Grid
