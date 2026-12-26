import Restoration

/-! The minimum cost tends to minus infinity, without a continuum potential. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Filter Finset
variable {j : ℕ}

lemma controlled_rate (hj : 3 ≤ j) (p : Params j) :
    Controlled p (10000/(V j:ℝ)) := by
  apply controlled hj
  obtain ⟨hm,hk,-⟩ := sizes hj
  have hv : (0:ℝ) < V j := by linarith
  have hw := wide hj
  have hs : 200*cornerError j ≤ 10000*(W j:ℝ) := by
    unfold cornerError; linarith
  have hc : coeff p*side j ≤ 100 := by linarith [coeff_side hj p,p.amp.2]
  rw [le_div_iff₀ hv]
  apply le_of_mul_le_mul_right _ (by linarith : (0:ℝ)<W j)
  have h := mul_le_mul_of_nonneg_right hc (show 0 ≤ cornerError j by unfold cornerError; linarith)
  unfold side at h
  linarith

lemma Controlled.increase {p : Params j} {δ : ℝ} (h : Controlled p δ) {m t : ℤ}
    (hl : m ≤ t) : trialSlope p t - trialSlope p m ≤ ((t-m:ℤ):ℝ)*δ := by
  have hh := h.forward m (t-m).toNat
  rw [Int.toNat_of_nonneg (by omega),add_sub_cancel,← Int.cast_natCast,
    Int.toNat_of_nonneg (by omega)] at hh
  linarith

lemma Controlled.crossing {p : Params j} {δ : ℝ} (h : Controlled p δ) {m u t : ℤ}
    (hl : m < u) (hu : u ≤ t) (hd : V j ∣ u) :
    trialSlope p t - trialSlope p m ≤ ((t-m:ℤ):ℝ)*δ - 4 := by
  have hh := (h (u-1)).2
  rw [sub_add_cancel] at hh
  have h₁ := h.increase (show m ≤ u-1 by omega)
  have h₂ := h.increase hu
  push_cast at h₁ h₂ ⊢
  linarith [hh (fun hi => hi.2 hd)]

def stride (j : ℕ) := V j/10000+1

lemma stride_range (hj : 3 ≤ j) :
    0 < stride j ∧ V j ≤ 10000*stride j ∧
    (stride j:ℝ)*(10000/(V j:ℝ)) < 3 := by
  have hk := (geom_bounds hj).2.1
  unfold stride
  refine ⟨by omega, by omega,?_⟩
  rw [← mul_div_assoc,div_lt_iff₀ (by linarith [(sizes hj).2.1] : (0:ℝ)<V j)]
  exact_mod_cast (show (V j/10000+1)*10000 < 3*V j by omega)

lemma slope_block (hj : 3 ≤ j) (p : Params j) (m : ℤ) :
    ∃ i ∈ range 10001, 1/2 < |trialSlope p (m+(i:ℤ)*stride j)| := by
  obtain ⟨hr,hl,hu⟩ := stride_range hj
  have hv : 0 < V j := by have := geom_bounds hj; omega
  let u := m + V j - m%V j
  have h₁ : m < u := by unfold u; have := Int.emod_lt_of_pos m hv; omega
  have h₂ : u ≤ m+10000*stride j := by
    unfold u; have := Int.emod_nonneg m hv.ne'; omega
  have h₃ : V j ∣ u := ⟨m/V j+1,by unfold u; linarith [Int.emod_add_mul_ediv m (V j)]⟩
  let i := (u-m-1)/stride j
  have hi : 0 ≤ i := Int.ediv_nonneg (by omega) hr.le
  have hx : i < 10000 := (Int.ediv_lt_iff_lt_mul hr).mpr (by omega)
  have h₄ : m+i*stride j < u := by
    have := Int.emod_add_mul_ediv (u-m-1) (stride j)
    have := Int.emod_nonneg (u-m-1) hr.ne'
    unfold i; linarith
  have h₅ : u ≤ m+(i+1)*stride j := by
    have := Int.emod_add_mul_ediv (u-m-1) (stride j)
    have := Int.emod_lt_of_pos (u-m-1) hr
    unfold i; linarith
  have hh := (controlled_rate hj p).crossing h₄ h₅ h₃
  rw [show m+(i+1)*stride j-(m+i*stride j) = stride j by ring] at hh
  by_contra! hn
  have ha := hn i.toNat (mem_range.mpr (by omega))
  have hb := hn (i+1).toNat (mem_range.mpr (by omega))
  rw [Int.toNat_of_nonneg hi,abs_le] at ha
  rw [Int.toNat_of_nonneg (by omega),abs_le] at hb
  linarith

def depth (p : Params j) := -bottom p

lemma aboveMin_cyclic (p : Params j) : Cyclic (P j) (aboveMin p) := by
  intro i l h
  unfold aboveMin; rw [cost_cyclic p _ _ h]

lemma depth_total (hj : 3 ≤ j) (p : Params j) :
    ∑ m ∈ residues (P j), aboveMin p m = (P j:ℝ)*depth p := by
  simp only [aboveMin,sum_sub_distrib,sum_const,nsmul_eq_mul,res_card (p_pos j),
    cost_mean hj,depth,mul_neg,zero_sub]

theorem depth_grows (C : ℝ) : ∀ᶠ j in atTop, ∀ p : Params j, C ≤ depth p := by
  filter_upwards [eventually_ge_atTop 3,small_slope (10001*C)
    (by norm_num : (0:ℝ) < 1/2)] with j hj h
  intro p
  have hh (m : ℤ) : 10001*C ≤ ∑ i ∈ range 10001, aboveMin p (m+(i:ℤ)*stride j) := by
    obtain ⟨i,hi,he⟩ := slope_block hj p m
    exact (le_of_not_ge (fun hs => he.not_ge (h p _ hs))).trans
      (single_le_sum (f := fun i : ℕ => aboveMin p (m+(i:ℤ)*stride j))
        (fun _ _ => aboveMin_nn p _) hi)
  have ha := sum_le_sum (s := residues (P j)) (fun m _ => hh m)
  rw [sum_const,nsmul_eq_mul,res_card (p_pos j),sum_comm] at ha
  simp only [sum_shift (p_pos j) (aboveMin_cyclic p),depth_total hj,sum_const,
    nsmul_eq_mul,card_range,Nat.cast_ofNat] at ha
  apply le_of_mul_le_mul_left _ (by exact_mod_cast p_pos j : (0:ℝ)<P j)
  linarith

end Separation.Square.InfiniteJumps.Grid
