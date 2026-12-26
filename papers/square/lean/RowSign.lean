import LowDiff

/-! Two nonpositive long windows violate a clean horizontal constraint. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {s : Stairs j} {B b D ε : ℝ}

lemma square_pair {x y v : ℝ} (hx : |x| ≤ 3*B) (hy : |y| ≤ 3*B) (hv : |v| ≤ 1) :
    (x+y)^2 + v^2*(x-y)^2 ≤ 6*B*(|x|+|y|) := by
  have hh := sq_le_sq.mpr (by simpa using hv : |v| ≤ |(1:ℝ)|)
  have h₁ := mul_le_mul_of_nonneg_left hx (abs_nonneg x)
  have h₂ := mul_le_mul_of_nonneg_left hy (abs_nonneg y)
  rw [← sq,sq_abs] at h₁ h₂
  nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (x-y))]

lemma row_sign_aux {x y R c a v : ℝ} (hb : 100 ≤ B) (hr : 200*B ≤ R)
    (hx : |x| ≤ 3*B) (hy : |y| ≤ 3*B) (hv : |v| ≤ 1)
    (hc : 0 ≤ c ∧ c ≤ 5) (ha : -2 ≤ a ∧ a ≤ 0)
    (hh : 0 < (R+4*c*a)*(x+y) + c*((x+y)^2+v^2*(x-y)^2)) :
    0 < x+y+(|x|+|y|)/2 := by
  by_contra! h
  have h₁ : 100*B ≤ R+4*c*a := by nlinarith
  have h₂ := mul_le_mul_of_nonneg_left (square_pair hx hy hv) hc.1
  have h₃ := add_nonneg (abs_nonneg x) (abs_nonneg y)
  have h₄ := mul_le_mul_of_nonneg_right hc.2 (mul_nonneg (show 0 ≤ 6*B by linarith) h₃)
  linarith [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ R+4*c*a),
    mul_le_mul_of_nonneg_right h₁ h₃,mul_nonneg (by linarith : 0 ≤ B) h₃]

namespace Scale
variable {M : ℝ} (h : Scale p B f b s D)
include h

lemma row_sign (i : ℤ) (hi : CleanRow j i) :
    0 < longWin p f i + longWin p f (Y j*i) +
      (|longWin p f i|+|longWin p f (Y j*i)|)/2 := by
  have hj := h.chall.size
  exact row_sign_aux h.chall.large h.big (h.chall.long_bound i) (h.chall.long_bound _)
    (p.bRange hj).2.2 (by constructor <;> linarith [C_range hj])
    (by constructor <;> linarith [low_range hj p.amp.1 p.amp.2]) (h.chall.horizontal i hi)

lemma row_lower (i : ℤ) (hi : CleanRow j i) (hu : longWin p f (Y j*i) ≤ 2*D) :
    -6*D ≤ longWin p f i := by
  have hh := h.row_sign i hi
  by_contra! hx
  rw [abs_of_neg (by linarith [h.nn] : longWin p f i < 0)] at hh
  rcases le_total 0 (longWin p f (Y j*i)) with hy|hy
  · rw [abs_of_nonneg hy] at hh; linarith
  rw [abs_of_nonpos hy] at hh; linarith [h.nn]

lemma limited (hm : D ≤ M) : Limited j (truncRem p f b s M) M :=
  ⟨h.trunc_per M,fun _ => clip_le (h.nn.trans hm) _,h.trunc_variation hm⟩

omit h in
lemma long_neg (M : ℝ) (i : ℤ)
    (hi : lowNeg s (truncRem p f b s M) (X j) i ≠ 0) : longWin p f i < 0 := by
  have h₁ : lowDiff s (truncRem p f b s M) (X j) i < 0 := by
    by_contra! ht
    exact hi (max_eq_right (neg_nonpos.mpr ht))
  unfold lowDiff inc truncRem at h₁
  split at h₁
  · next hq =>
      have hw : remMass p f b s (i+X j) < remMass p f b s i :=
        lt_of_not_ge fun hh => (sub_nonneg.mpr (clip_mono M hh)).not_gt h₁
      have hq' : (s.q (i+X j):ℝ) ≤ s.q i+1 := by exact_mod_cast hq
      have he : longWin p f i = remMass p f b s (i+X j)-remMass p f b s i +
          ((s.q (i+X j):ℝ)-s.q i-1)*p.A := by
        unfold longWin inc remMass primitive low; rw [Int.cast_add]; ring
      linarith [mul_le_mul_of_nonneg_right hq' (amp_pos p).le]
  exact False.elim (lt_irrefl _ h₁)

lemma neg_product (hm : D ≤ M) (i : ℤ) :
    let g := lowNeg s (truncRem p f b s M) (X j)
    g i * g (Y j*i) ≤ 4*M^2*(wallMask (W j) 1 i + wallMask (V j) 0 i) := by
  intro g
  have hn := h.nn.trans hm
  by_cases hi : CleanRow j i
  · have hh : g i = 0 ∨ g (Y j*i) = 0 := by
      by_contra! ha
      have h₁ := long_neg M _ ha.1
      have h₂ := long_neg M _ ha.2
      have hx := h.row_sign i hi
      rw [abs_of_neg h₁,abs_of_neg h₂] at hx
      linarith
    rw [mul_eq_zero.mpr hh]
    exact mul_nonneg (by positivity) (add_nonneg (wallMask_nonneg _ _ _) (wallMask_nonneg _ _ _))
  have he : 1 ≤ wallMask (W j) 1 i + wallMask (V j) 0 i := by
    unfold CleanRow at hi
    unfold wallMask
    rw [add_zero]; split_ifs <;> norm_num
    tauto
  have hc (l : ℤ) : g l ≤ 2*M := (deficit_le _).trans ((h.limited hm).ld_cap _ _ _)
  linarith [mul_le_mul (hc i) (hc (Y j*i)) (deficit_nn _) (by positivity),
    mul_le_mul_of_nonneg_left he (sq_nonneg M)]

end Scale

end Separation.Square.InfiniteJumps.Grid
