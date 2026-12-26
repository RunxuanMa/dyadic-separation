import Contraction

/-! The density is asymptotically nonnegative. Low expense forces binary windows in mean. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Filter Finset
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {B ε : ℝ}

lemma sum_conjugate (hf : Cyclic (P j) f) :
    ∑ i ∈ residues (P j), f (Y j*i) = phaseMass j f := by
  have h (i : ℤ) (hi : i ∈ residues (P j)) : Y j*((Y j*i)%P j)%P j = i := by
    rw [mem_res] at hi
    have he : Y j*((Y j*i)%P j) = i+P j*(2*(L j:ℤ)*H j*i-Y j*((Y j*i)/P j)) := by
      linarith [congrArg (fun c => c*i) (involution j),
        congrArg (fun c => Y j*c) (Int.emod_add_mul_ediv (Y j*i) (P j))]
    rw [he,Int.add_mul_emod_self_left,Int.emod_eq_of_lt hi.1 hi.2]
  exact sum_bij' (fun i _ => (Y j*i)%P j) (fun i _ => (Y j*i)%P j)
    (fun _ _ => res_emod (p_pos j) _) (fun _ _ => res_emod (p_pos j) _) h h
    (fun i _ => (hf.mod _).symm)

lemma abs_deficit (u : ℝ) : |u| = u+2*deficit u := by
  unfold deficit
  rcases le_total 0 u with hu|hu
  · rw [max_eq_right (by linarith : -u ≤ 0),abs_of_nonneg hu]; ring
  rw [max_eq_left (by linarith : 0 ≤ -u),abs_of_nonpos hu]; ring

def dFall (p : Params j) (f : ℤ → ℝ) (i : ℤ) := deficit (density p f i)

lemma Challenger.neg_density (h : Challenger p B f) :
    (P j:ℝ)*phaseMass j (dFall p f) ≤ phaseMass j (lossFall p f) + 100000*B^3 := by
  have hb := h.posB
  have hp := real_period j
  have hh (i : ℤ) : (P j:ℝ)*dFall p f i ≤ lossFall p f (Y j*i) + 100*B*|density p f i| := by
    rw [dFall,deficit,mul_max_of_nonneg _ _ hp.le,mul_zero,mul_neg,lossFall]
    apply max_le
    · linarith [h.scaled_slant i,minus_deficit (losses p f (Y j*i))]
    exact add_nonneg (deficit_nn _) (by positivity)
  have hs : Cyclic (P j) (lossFall p f) := by
    intro i l hi; unfold lossFall; rw [h.per.losses p _ _ hi]
  have ha := sum_le_sum (s := residues (P j)) (fun i _ => hh i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_conjugate hs] at ha
  apply ha.trans
  exact add_le_add le_rfl (by linarith [mul_le_mul_of_nonneg_left h.d_total hb.le])

theorem negative_small (hb : 100 ≤ B) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (p : Params j) (f : ℤ → ℝ), Challenger p B f →
      phaseMass j (dFall p f) ≤ ε := by
  filter_upwards [loss_fall_small hb (show 0 < ε/2 by positivity),
    absorb_period (100000*B^3) (show 0 < ε/2 by positivity)] with j ha hs
  intro p f h
  apply le_of_mul_le_mul_left _ (real_period j)
  linarith [ha p f h,h.neg_density]

theorem penalty_small (hb : 100 ≤ B) (D : ℝ) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (p : Params j) (f : ℤ → ℝ), Challenger p B f →
      expense p f ≤ D → ∑ i ∈ residues (P j), |losses p f i| ≤ ε*P j := by
  have hε : 0 < ε/3 := by positivity
  filter_upwards [mean_loss_upper hb D hε,loss_fall_small hb hε] with j ha hs
  intro p f h hd
  simp only [abs_deficit,sum_add_distrib,← mul_sum]
  have h₁ := ha p f h hd
  have h₂ := hs p f h
  unfold phaseMass lossFall at *
  linarith

/-- An integer multiple of A for the mass of the short window. -/
def windowLevel (p : Params j) (f : ℤ → ℝ) (i : ℤ) : ℤ :=
  if win p f i ≤ p.A/2 then 1 else 2

lemma windowLevel_values (p : Params j) (f : ℤ → ℝ) (i : ℤ) :
    windowLevel p f i = 1 ∨ windowLevel p f i = 2 := by
  unfold windowLevel; split <;> simp

lemma windowLevel_error (hj : 3 ≤ j) (p : Params j) (f : ℤ → ℝ) (i : ℤ) :
    |win p f i + p.A - windowLevel p f i * p.A| ≤ |losses p f i| := by
  have ht := (theta_range hj p).1
  have ha := p.amp.1
  rw [windowLevel,losses,penalty,abs_mul,abs_mul,abs_of_pos (by linarith : 0 < theta p)]
  split
  · rw [Int.cast_one,one_mul,add_sub_cancel_right,abs_of_pos (by linarith : 0 < p.A-win p f i)]
    linarith [mul_le_mul_of_nonneg_left
      (by nlinarith : 1 ≤ theta p*(p.A-win p f i)) (abs_nonneg (win p f i))]
  rw [Int.cast_ofNat,show win p f i + p.A - 2*p.A = -(p.A-win p f i) by ring,
    abs_neg,abs_of_pos (by linarith : 0 < win p f i)]
  exact le_mul_of_one_le_left (abs_nonneg _) (by nlinarith)

theorem binary_windows (hb : 100 ≤ B) (D : ℝ) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (p : Params j) (f : ℤ → ℝ), Challenger p B f →
      expense p f ≤ D →
      ∑ i ∈ residues (P j), |win p f i + p.A - windowLevel p f i * p.A| ≤ ε*P j := by
  filter_upwards [penalty_small hb D he] with j hh
  intro p f h hd
  exact (sum_le_sum (fun i _ => windowLevel_error h.size p f i)).trans (hh p f h hd)

end Separation.Square.InfiniteJumps.Grid
