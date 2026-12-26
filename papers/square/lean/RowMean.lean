import Mask

/-! Negative parts of both windows have vanishing mean. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Filter Finset
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {B ε : ℝ}

lemma Challenger.row_product (h : Challenger p B f) (m : ℤ) :
    longFall p f m * longFall p f (Y j*m) ≤
      1500*B^3*rate j + 9*B^2*(wallMask (W j) 1 m + wallMask (V j) 0 m) := by
  have hb := h.posB
  have hk := (rate_range h.size).1
  have hw := wallMask_nonneg (W j) 1 m
  have hv := wallMask_nonneg (V j) 0 m
  have hh (i : ℤ) : longFall p f i ≤ 3*B := (deficit_le _).trans (h.long_bound i)
  by_cases hm : CleanRow j m
  · apply le_add_of_le_of_nonneg _ (by positivity)
    by_cases hx : 0 ≤ longWin p f m
    · rw [longFall,deficit,max_eq_right (by linarith : -longWin p f m ≤ 0),zero_mul]
      positivity
    by_cases hy : 0 ≤ longWin p f (Y j*m)
    · rw [mul_comm,longFall,deficit,max_eq_right (by linarith : -longWin p f (Y j*m) ≤ 0),
        zero_mul]
      positivity
    have he : longFall p f m ≤ 500*B^2*rate j := by
      rw [longFall,deficit,max_eq_left (by linarith : 0 ≤ -longWin p f m)]
      have hp : (0:ℝ) < P j := by exact_mod_cast p_pos j
      apply le_of_mul_le_mul_left _ hp
      linarith [h.row_floor m hm,mul_nonpos_of_nonneg_of_nonpos hp.le (le_of_not_ge hy),
        congrArg (fun c => 500*B^2*c) (mul_rate h.size)]
    exact (mul_le_mul he (hh _) (deficit_nn _) (by positivity)).trans (by linarith)
  · have he : 1 ≤ wallMask (W j) 1 m + wallMask (V j) 0 m := by
      unfold CleanRow at hm
      unfold wallMask
      rw [add_zero]
      split_ifs <;> norm_num
      tauto
    have ht := mul_le_mul (hh m) (hh (Y j*m)) (deficit_nn _) (by positivity)
    linarith [mul_le_mul_of_nonneg_left he (sq_nonneg B),show 0 ≤ 1500*B^3*rate j by positivity]

lemma Challenger.product_total (h : Challenger p B f) :
    ∑ m ∈ residues (P j), longFall p f m * longFall p f (Y j*m) ≤
      1500*B^3 + 9*B^2*wallCount j := by
  apply (sum_le_sum (fun m _ => h.row_product m)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,res_card (p_pos j),← mul_sum,sum_add_distrib]
  unfold wallCount phaseMass
  linarith [congrArg (fun c => 1500*B^3*c) (mul_rate h.size)]

theorem falls_mix (hb : 100 ≤ B) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (p : Params j) (f : ℤ → ℝ), Challenger p B f →
    MixedAt j (longFall p f) (3*B*P j) ε := by
  obtain ⟨η,hη,h⟩ := mix_eventually he
  filter_upwards [h,absorb_period (2000*B^2) (show 0 < η*(3*B) by positivity)] with j hh hd
  intro p f hc
  apply hh 1 (Y j) _ _ (.inl ⟨rfl,rfl⟩) (fun _ => deficit_nn _) (hc.per.longFall p)
  · apply (sum_le_card_nsmul _ _ (3*B) (fun i _ => (deficit_le _).trans (hc.long_bound i))).trans
    rw [nsmul_eq_mul,res_card (p_pos j),mul_comm]
  · rw [← mul_assoc]; exact hc.long_variation.trans hd

theorem product_small (hb : 100 ≤ B) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (p : Params j) (f : ℤ → ℝ), Challenger p B f →
    ∑ m ∈ residues (P j), longFall p f m * longFall p f (Y j*m) ≤ ε*P j := by
  have hB : 0 < B := by linarith
  filter_upwards [absorb_period (1500*B^3) (show 0 < ε/2 by positivity),
    walls_small (show 0 < ε/(18*B^2) by positivity)] with j ha hw
  intro p f h
  apply h.product_total.trans
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hw
  linarith

theorem long_fall_small (hb : 100 ≤ B) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (p : Params j) (f : ℤ → ℝ), Challenger p B f →
      phaseMass j (longFall p f) ≤ ε*P j := by
  have hB : 0 < B := by linarith
  let η := ε^2/(12000*B^3)
  have hη : 0 < η := by unfold η; positivity
  have ht : 12000*B^3*η = ε^2 := by unfold η; field_simp
  filter_upwards [product_small hb (show 0 < ε^2/2 by positivity),
    falls_mix hb hη] with j h hh
  intro p f hc
  have hp : (0:ℝ) < P j := by exact_mod_cast p_pos j
  have hs := (abs_le.mp (hh p f hc _ (hc.per.longFall p))).1
  have h₁ := mul_le_mul_of_nonneg_left (h p f hc) hp.le
  have h₂ := mul_le_mul_of_nonneg_right hc.long_variation
    (show 0 ≤ η*(P j:ℝ)*(3*B*P j) by positivity)
  have h₃ := congrArg (fun c => c*(P j:ℝ)^2) ht
  dsimp at h₃
  have hn : 0 ≤ phaseMass j (longFall p f) := sum_nonneg fun _ _ => deficit_nn _
  rw [← sq_le_sq₀ hn (by positivity)]
  linarith

theorem short_fall_small (hb : 100 ≤ B) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (p : Params j) (f : ℤ → ℝ), Challenger p B f →
      phaseMass j (shortFall p f) ≤ ε*P j := by
  filter_upwards [long_fall_small hb (show 0 < ε/2 by positivity),
    absorb_period (1000*B^2) (show 0 < ε/2 by positivity)] with j h hh
  intro p f hc
  linarith [h p f hc,hc.fall_compare]

end Separation.Square.InfiniteJumps.Grid
