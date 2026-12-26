import MeanLoss

/-! All interval sums have a uniform one-sided estimate. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Filter Finset
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {B ε : ℝ}

def meanLoss (p : Params j) (f : ℤ → ℝ) := rate j * phaseMass j (losses p f)

lemma scale_mean (hj : 3 ≤ j) (p : Params j) (f : ℤ → ℝ) :
    (P j:ℝ)*meanLoss p f = phaseMass j (losses p f) := by
  rw [meanLoss,← mul_assoc,mul_rate hj,one_mul]

lemma Challenger.mean_bound (h : Challenger p B f) :
    |meanLoss p f| ≤ 100*B^2 := by
  have hp := real_period j
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,scale_mean h.size]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_card_nsmul _ _ (100*B^2) (fun i _ => h.loss_bound i)).trans
  rw [nsmul_eq_mul,res_card (p_pos j)]

lemma segment_dom {g : ℤ → ℝ} (hg : Cyclic (P j) g) (hn : ∀ i, 0 ≤ g i)
    (m : ℤ) {l : ℤ} (hl : l ≤ P j) : segment m l g ≤ phaseMass j g := by
  rw [← arc_sum hg m hl]
  refine sum_le_sum fun i _ => ?_
  unfold arc; split <;> simp [hn i]

lemma Challenger.slant_segment (h : Challenger p B f) (m : ℤ) {l : ℤ} (hl : l ≤ P j) :
    segment m l (fun i => losses p f (Y j*i)) ≤
      (P j:ℝ)*segment m l (density p f) + 100000*B^3 := by
  have hv := (segment_dom (h.per.absD p) (fun _ => abs_nonneg _) m hl).trans h.d_total
  have hb := h.posB
  have ht := sum_le_sum (s := residues l) (fun i _ => h.scaled_slant (m+i))
  rw [sum_add_distrib,← mul_sum,← mul_sum] at ht
  unfold segment at hv ⊢
  linarith [mul_le_mul_of_nonneg_left hv hb.le]

def SegmentFloor (p : Params j) (f : ℤ → ℝ) (ε : ℝ) : Prop :=
  ∀ m l : ℤ, 0 < l → l ≤ P j →
    (l:ℝ)*meanLoss p f ≤ (P j:ℝ)*(segment m l (density p f)+ε)

theorem segment_floor (hb : 100 ≤ B) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (p : Params j) (f : ℤ → ℝ), Challenger p B f → SegmentFloor p f ε := by
  have hB : 0 < B := by linarith
  let T := 100000*B^3
  have ht : 0 < T := by unfold T; positivity
  let δ := ε/(2*T)
  have hd : 0 < δ := by unfold δ; positivity
  have heq : T*δ = ε/2 := by unfold δ; field_simp
  filter_upwards [segment_mix hd,absorb_period T (show 0 < ε/2 by positivity)] with j hw hr
  intro p f h m l hl hu
  have hp := real_period j
  have hs := (abs_le.mp (hw _ (h.per.losses p) m l hl hu)).1
  rw [← scale_mean h.size] at hs
  have hv : phaseTV j (losses p f) ≤ T := h.g_variation
  have ha : segment m l (fun i => losses p f (Y j*i)) ≤
      (P j:ℝ)*segment m l (density p f) + T := h.slant_segment m hu
  apply le_of_mul_le_mul_left _ hp
  linarith [mul_le_mul_of_nonneg_right hv (show 0 ≤ δ*(P j:ℝ)*P j by positivity),
    mul_le_mul_of_nonneg_left ha hp.le,mul_le_mul_of_nonneg_left hr hp.le,
    congrArg (fun c => c*(P j:ℝ)^2) heq]

def tailLen (j : ℕ) := P j - 3*Y j

lemma tail_range (hj : 3 ≤ j) : 0 < tailLen j ∧ tailLen j ≤ P j ∧
    (tailLen j:ℝ) ≤ 175/1000*P j := by
  have hp := real_period j
  have h₁ := mul_lt_mul_of_pos_right (y_range hj).1 hp
  have h₂ := mul_lt_mul_of_pos_right (y_range hj).2 hp
  rw [mul_assoc,mul_comm (rate j),mul_rate hj,mul_one] at h₁ h₂
  have ha : 0 < (tailLen j:ℝ) := by
    unfold tailLen; rw [Int.cast_sub,Int.cast_mul,Int.cast_ofNat]; linarith
  have hb : (tailLen j:ℝ) ≤ 175/1000*P j := by
    unfold tailLen; rw [Int.cast_sub,Int.cast_mul,Int.cast_ofNat]; linarith
  exact ⟨by exact_mod_cast ha,by exact_mod_cast (by linarith : (tailLen j:ℝ) ≤ P j),hb⟩

lemma tail_identity (hj : 3 ≤ j) (p : Params j) (hf : Cyclic (P j) f) (i : ℤ) :
    win p f i + win p f (i+Y j) + win p f (i+2*Y j) +
      segment (i+3*Y j) (tailLen j) (density p f) = p.A := by
  rw [density_segment p f _ (tail_range hj).1]
  have ht : f (i+P j) = f i := hf _ _ (by rw [add_sub_cancel_left])
  unfold win inc low tailLen
  rw [show i+Y j+Y j=i+2*Y j by ring,show i+2*Y j+Y j=i+3*Y j by ring,
    show i+3*Y j+(P j-3*Y j)=i+P j by ring,ht,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  linarith [congrArg (fun c => p.A*c) (mul_rate hj)]

lemma Challenger.window_ceiling (h : Challenger p B f) (hs : SegmentFloor p f ε) (i : ℤ) :
    win p f i ≤ p.A + 175/1000*deficit (meanLoss p f) +
      (ε+shortFall p f (i+Y j)+shortFall p f (i+2*Y j)) := by
  obtain ⟨ha,hb,hc⟩ := tail_range h.size
  have hp := real_period j
  have hd := hs (i+3*Y j) _ ha hb
  have hh : (tailLen j:ℝ)*(-meanLoss p f) ≤
      175/1000*P j*deficit (meanLoss p f) := by
    apply (mul_le_mul_of_nonneg_left (minus_deficit (meanLoss p f))
      (by exact_mod_cast ha.le : (0:ℝ) ≤ tailLen j)).trans
    exact mul_le_mul_of_nonneg_right hc (deficit_nn _)
  have he : -(175/1000*deficit (meanLoss p f)) ≤
      segment (i+3*Y j) (tailLen j) (density p f)+ε := by
    apply le_of_mul_le_mul_left _ hp
    linarith
  unfold shortFall
  linarith [tail_identity h.size p h.per i,minus_deficit (win p f (i+Y j)),
    minus_deficit (win p f (i+2*Y j))]

end Separation.Square.InfiniteJumps.Grid
