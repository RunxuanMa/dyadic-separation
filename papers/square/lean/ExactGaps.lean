import NearGap

/-! The total residual and the endpoint errors have a common constant bound. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {s : Stairs j} {B b D ε : ℝ}
variable {i l : ℤ}

lemma gaps_abs (hr : ∑ i ∈ residues (P j), |remMass p f b s i| ≤ ε) (h : Challenger p B f)
    (hh : phaseMass j (shortFall p f) ≤ ε) (he : 0 < ε) :
    ∀ n, (s.cut (n+1):ℝ)-s.cut n-Y j ≤ ε := by
  intro n
  let l := s.cut (n+1)-s.cut n-Y j
  suffices (l:ℝ) ≤ ε by
    unfold l at this; rw [Int.cast_sub,Int.cast_sub] at this; linarith
  by_cases hl : 0 < l
  · have hy := y_positive h.size
    have hu : l ≤ P j := by
      have h₁ := s.cut_mono (show n+1 ≤ n+4 by omega)
      rw [s.cut_four] at h₁
      unfold l; omega
    let m := s.cut n+1
    let r := remMass p f b s
    have ha (i : ℤ) (hi : i ∈ residues l) :
        p.A ≤ |r (m+i+Y j)|+|r (m+i)|+shortFall p f (m+i) := by
      rw [mem_res] at hi
      unfold l at hi
      have hq : s.q (m+i+Y j) = n+1 := s.slab (by unfold m; omega) (by unfold m; omega)
      have hq' : s.q (m+i) = n+1 := s.slab (by unfold m; omega) (by unfold m; omega)
      have hw := remMass_window p f b s (m+i)
      rw [hq,hq'] at hw
      unfold shortFall r
      linarith [minus_deficit (win p f (m+i)),le_abs_self (remMass p f b s (m+i+Y j)),
        neg_le_abs (remMass p f b s (m+i))]
    have hs := sum_le_sum ha
    rw [sum_const,nsmul_eq_mul,res_card hl,sum_add_distrib,sum_add_distrib] at hs
    have hx : Cyclic (P j) (fun i => |r i|) := (remMass_per h.size p h.per b s).absolute
    have h₁ := segment_dom (hx.translate (Y j)) (fun _ => abs_nonneg _) m hu
    have h₂ := (segment_dom hx (fun _ => abs_nonneg _) m hu).trans hr
    have h₃ := (segment_dom (h.per.shortFall p) (fun _ => deficit_nn _) m hu).trans hh
    unfold phaseMass segment at h₁
    rw [sum_shift (p_pos j) hx] at h₁
    have h₄ : ∑ i ∈ residues (P j), |r i| ≤ ε := hr
    unfold segment at h₂ h₃
    have hl' : (0:ℝ) < l := by exact_mod_cast hl
    dsimp only at h₁ h₂
    linarith [mul_le_mul_of_nonneg_left p.amp.1 hl'.le]
  exact le_trans (by exact_mod_cast le_of_not_gt hl : (l:ℝ) ≤ 0) (by positivity)


structure FourCuts (p : Params j) (f : ℤ → ℝ) (b : ℝ) (s : Stairs j) (R : ℤ) : Prop where
  spaced : WellSpaced s
  negative : (P j:ℝ)*phaseMass j (dFall p f) ≤ R
  rem : ∑ i ∈ residues (P j), |remMass p f b s i| ≤ R
  upper : ∀ n, s.cut (n+1)-s.cut n ≤ X j+R
  reach : ∃ n, X j-R ≤ s.cut (n+1)-s.cut n

theorem four_cuts (hb : 100 ≤ B) (C : ℝ) :
    ∃ R : ℤ, 1 ≤ R ∧ ∀ᶠ j in atTop, ∀ (p : Params j) (f : ℤ → ℝ), Challenger p B f →
      expense p f ≤ C → ∃ (b : ℝ) (s : Stairs j), FourCuts p f b s R := by
  obtain ⟨L,hl,hn⟩ := close_gap_eventually B
  obtain ⟨A,ha,hu⟩ := bounded_scale B
  obtain ⟨J,hj,hs⟩ := samples_exist
  obtain ⟨R,hr⟩ := exists_int_gt (3000*A+160+520*((J:ℝ)+1)+L)
  have hj' : (1:ℝ) ≤ J := by exact_mod_cast hj
  have hl' : (0:ℝ) ≤ L := by exact_mod_cast hl
  have hr' : L+1 ≤ R := by exact_mod_cast (by linarith : (L:ℝ)+1 ≤ R)
  have hR : (0:ℝ) < R := by linarith
  refine ⟨R,by omega,?_⟩
  filter_upwards [hs,hn,hu,small_scale hb C scaleLimit_pos] with j hx hh hy hg
  intro p f h hc
  obtain ⟨b,s,D,hd,he⟩ := hg p f h hc
  have h₁ := hy p f b s D hd he
  have h₂ : ∑ i ∈ residues (P j), |remMass p f b s i| ≤ R := by linarith [hd.total_rem]
  have h₃ : phaseMass j (shortFall p f) ≤ R := by
    have ha' (i : ℤ) : shortFall p f i ≤ spike p f D i+6*D := by
      rw [shortFall,deficit,max_le_iff]
      exact ⟨by unfold spike; linarith [minus_deficit (win p f i+6*D)],
        by linarith [spike_nn p f D i,hd.nn]⟩
    apply (sum_le_sum (s := residues (P j)) (fun i _ => ha' i)).trans
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,res_card (p_pos j)]
    have ht := hd.spike_coarse hj hx
    unfold phaseMass at ht
    linarith
  obtain ⟨n,hn'⟩ := hh p f b s D hd he
  have ht := diag_step j
  refine ⟨b,s,hd.spaced,?_,h₂,?_,n,by omega⟩
  · linarith [mul_le_mul_of_nonneg_left hd.negative (real_period j).le]
  intro a
  have h₄ : s.cut (a+1)-s.cut a-Y j ≤ R := by exact_mod_cast gaps_abs h₂ h h₃ hR a
  omega

end Separation.Square.InfiniteJumps.Grid
