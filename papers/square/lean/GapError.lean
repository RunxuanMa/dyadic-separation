import ClipError

/-! Pointwise comparison with the negative excursions of the actual short window. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {s : Stairs j} {B b D ε : ℝ}
variable {i l : ℤ}

def toll (p : Params j) (f : ℤ → ℝ) (b : ℝ) (s : Stairs j) (D K : ℝ) (i : ℤ) :=
  tailMass p f b s D i/K + D*bandMass s 4 i

def charge (p : Params j) (f : ℤ → ℝ) (b : ℝ) (s : Stairs j) (D K : ℝ) (i : ℤ) :=
  toll p f b s D K i + K*D*|remMass p f b s i|

namespace Scale
variable {K : ℝ} (h : Scale p B f b s D)
include h

lemma toll_nn (hk : 1 ≤ K) (i : ℤ) : 0 ≤ toll p f b s D K i :=
  add_nonneg (div_nonneg (h.tail_nn _) (by linarith)) (mul_nonneg h.nn (band_nn s (by decide) i))

lemma pay_toll (hk : 1 ≤ K)
    (hs : K*D < |remMass p f b s i|+|remMass p f b s (i+Y j)|) :
    D ≤ toll p f b s D K i + toll p f b s D K (i+Y j) := by
  have hh (a : ℤ) : D ≤ toll p f b s D K a ∨ |remMass p f b s a| ≤ K*toll p f b s D K a := by
    have hp : 0 < K := by linarith
    unfold toll
    by_cases hi : Interior s 4 a
    · right
      rw [mul_add,mul_div_cancel₀ _ hp.ne']
      exact (h.tail_bound hi).trans (le_add_of_nonneg_right
        (mul_nonneg hp.le (mul_nonneg h.nn (band_nn s (by decide) a))))
    left
    exact le_add_of_nonneg_of_le (div_nonneg (h.tail_nn _) hp.le)
      (le_mul_of_one_le_right h.nn (band_one (by decide) hi))
  rcases hh i with ha|ha
  · exact le_add_of_le_of_nonneg ha (h.toll_nn hk _)
  rcases hh (i+Y j) with hb|hb
  · exact le_add_of_nonneg_of_le (h.toll_nn hk _) hb
  apply le_of_mul_le_mul_left _ (by linarith : 0 < K)
  linarith

lemma gap_bound (hk : 1 ≤ K) (hm : K*D ≤ 1) (i : ℤ) :
    gapLoss p f s (truncRem p f b s (K*D)) i ≤ 24*(K*D)^2 +
      2000*(charge p f b s D K i + charge p f b s D K (i+Y j) + spike p f D i) := by
  have hd := h.nn
  have ht := h.toll_nn hk i
  have hu := h.toll_nn hk (i+Y j)
  have hz := spike_nn p f D i
  have hm' : D ≤ K*D := le_mul_of_one_le_left hd hk
  have hM := hd.trans hm'
  have ha := mul_nonneg hM (abs_nonneg (remMass p f b s i))
  have hb := mul_nonneg hM (abs_nonneg (remMass p f b s (i+Y j)))
  unfold charge gapLoss deficit
  rw [max_le_iff]
  constructor
  · have hl := (abs_le.mp ((h.limited hm').linear_cap h.chall.size p s i)).2
    have hf := h.spike_floor i
    by_cases hs : |remMass p f b s i|+|remMass p f b s (i+Y j)| ≤ 3
    · by_cases hq : s.q i = s.q (i+Y j)
      · have hw := remMass_window p f b s i
        rw [hq] at hw
        have he : 3 ≤ spike p f D i := by
          have hh : -(win p f i+6*D) ≤ spike p f D i := minus_deficit _
          linarith [h.small,p.amp.1,neg_le_abs (remMass p f b s i),
            le_abs_self (remMass p f b s (i+Y j))]
        linarith [sq_nonneg (K*D)]
      linarith [h.gap_mid hm' hs (fun hh => h.pay_toll hk hh) (add_nonneg ht hu) hq]
    linarith [mul_le_mul_of_nonneg_left (le_of_not_ge hs) hM,sq_nonneg (K*D)]
  linarith [sq_nonneg (K*D)]

end Scale

end Separation.Square.InfiniteJumps.Grid
