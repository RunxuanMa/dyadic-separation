import ProfileBounds

/-! Uniform total variation and the one-index difference of the windows. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {B : ℝ}

def deficit (u : ℝ) := max (-u) 0

lemma deficit_le (u : ℝ) : deficit u ≤ |u| := max_le (neg_le_abs _) (abs_nonneg _)
lemma deficit_nn (u : ℝ) : 0 ≤ deficit u := le_max_right _ _
lemma minus_deficit (u : ℝ) : -u ≤ deficit u := le_max_left _ _
lemma deficit_diff (u v : ℝ) : |deficit u - deficit v| ≤ |u-v| := by
  unfold deficit
  rw [abs_le]
  have h := abs_le.mp (le_refl |u-v|)
  rcases le_total (-u) 0 with a|a <;> rcases le_total (-v) 0 with b|b
  · rw [max_eq_right a,max_eq_right b]; constructor <;> linarith
  · rw [max_eq_right a,max_eq_left b]; constructor <;> linarith
  · rw [max_eq_left a,max_eq_right b]; constructor <;> linarith
  rw [max_eq_left a,max_eq_left b]; constructor <;> linarith

def shortFall (p : Params j) (f : ℤ → ℝ) (m : ℤ) := deficit (win p f m)
def longFall (p : Params j) (f : ℤ → ℝ) (m : ℤ) := deficit (longWin p f m)

lemma Cyclic.longWin (hf : Cyclic (P j) f) (p : Params j) : Cyclic (P j) (Grid.longWin p f) := by
  intro i l hi
  unfold Grid.longWin inc; rw [hf _ _ hi,hf (i+X j) (l+X j) (by rwa [add_sub_add_right_eq_sub])]

lemma Cyclic.shortFall (hf : Cyclic (P j) f) (p : Params j) :
    Cyclic (P j) (Grid.shortFall p f) := by
  intro i l hi; unfold Grid.shortFall; rw [hf.win p _ _ hi]

lemma Cyclic.longFall (hf : Cyclic (P j) f) (p : Params j) :
    Cyclic (P j) (Grid.longFall p f) := by
  intro i l hi; unfold Grid.longFall; rw [hf.longWin p _ _ hi]

lemma Cyclic.absD (hf : Cyclic (P j) f) (p : Params j) :
    Cyclic (P j) (fun i => |density p f i|) := by
  intro i l hi; dsimp; rw [hf.dens p _ _ hi]

lemma window_extra (p : Params j) (f : ℤ → ℝ) (m : ℤ) :
    longWin p f m = win p f m + density p f (m+Y j) := by
  unfold longWin win inc density low; rw [← diag_step,Int.cast_add,Int.cast_one,
    ← add_assoc]; ring

namespace Challenger
variable (h : Challenger p B f)
include h

lemma variation (r : ℤ) (c : ℝ) :
    phaseTV j (fun m => inc f m r - c) ≤ 2000*B^2 := by
  have hh (i : ℤ) : |inc f (i+1) r - c - (inc f i r - c)| ≤
      |density p f (i+r)|+|density p f i| := by
    rw [show inc f (i+1) r - c - (inc f i r - c) =
        density p f (i+r) - density p f i by
      unfold inc density; rw [show i+1+r=i+r+1 by ring]; ring]
    exact abs_sub _ _
  unfold phaseTV
  apply (sum_le_sum (fun i _ => hh i)).trans
  rw [sum_add_distrib,sum_shift (p_pos j) (h.per.absD p)]
  linarith [h.d_total]

lemma long_variation : phaseTV j (longFall p f) ≤ 2000*B^2 :=
  (sum_le_sum (fun _ _ => deficit_diff _ _)).trans (h.variation (X j) (low j p.A (X j)))

lemma fall_compare :
    phaseMass j (shortFall p f) ≤ phaseMass j (longFall p f) + 1000*B^2 := by
  have hh (i : ℤ) : shortFall p f i ≤ longFall p f i + |density p f (i+Y j)| := by
    have ha := deficit_diff (win p f i) (longWin p f i)
    rw [window_extra,sub_add_cancel_left,abs_neg] at ha
    unfold shortFall longFall; rw [window_extra]; linarith [(abs_le.mp ha).2]
  apply (sum_le_sum (s := residues (P j)) (fun i _ => hh i)).trans
  rw [sum_add_distrib,sum_shift (p_pos j) (h.per.absD p)]
  exact add_le_add le_rfl h.d_total

lemma g_variation : phaseTV j (losses p f) ≤ 100000*B^3 := by
  have ht : |theta p| ≤ 6 := by rw [abs_le]; constructor <;> linarith [theta_range h.size p]
  have he (m : ℤ) :
      |losses p f (m+1)-losses p f m| ≤ (6*(7*B))*|win p f (m+1)-win p f m| := by
    have h₁ := abs_le.mp (h.w_bound m)
    have h₂ := abs_le.mp (h.w_bound (m+1))
    have hk : |p.A-win p f m-win p f (m+1)| ≤ 7*B := by
      rw [abs_le]; constructor <;> linarith [h.large,p.amp]
    rw [show losses p f (m+1)-losses p f m = theta p*(p.A-win p f m-win p f (m+1))*
        (win p f (m+1)-win p f m) by unfold losses penalty; ring,abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul ht hk (abs_nonneg _) (by norm_num))
      (abs_nonneg _)
  apply (sum_le_sum (s := residues (P j)) (fun i _ => he i)).trans
  rw [← mul_sum]
  have hv : phaseTV j (win p f) ≤ 2000*B^2 := h.variation _ _
  have hb := h.posB
  exact (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 6*(7*B))).trans
    (by linarith [pow_pos hb 3])

end Challenger

end Separation.Square.InfiniteJumps.Grid
