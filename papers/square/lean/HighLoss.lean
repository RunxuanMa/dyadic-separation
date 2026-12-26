import LinearLoss

/-! The high-window negative penalty is controlled by the interior estimates. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {s : Stairs j} {B b D ε : ℝ}
variable {E M : ℝ} {v : ℤ → ℝ}

lemma WellSpaced.high_span (h : WellSpaced s) (i : ℤ) (hh : s.q i+1 < s.q (i+Y j)) :
    let n := s.q i
    s.q (i+Y j)=n+2 ∧ s.cut (n-1)+10*tick j ≤ i ∧ i+Y j ≤ s.cut (n+2)-10*tick j := by
  intro n
  have hi := s.loc i
  have ha := (s.lt_q _ _).mp hh
  change s.cut (n-1) < i ∧ i ≤ s.cut n at hi
  change s.cut (n+1) < i+Y j at ha
  have h₁ := h.gap (n-1)
  have h₂ := h.gap n
  have h₃ := h.gap (n+1)
  rw [sub_add_cancel] at h₁
  rw [show n+1+1=n+2 by ring] at h₃
  have := h.wid; have := h.many
  refine ⟨s.on_level ?_ (by omega),by omega,by omega⟩
  rw [show n+2-1=n+1 by ring]; omega

lemma WellSpaced.left_core (h : WellSpaced s) (n : ℤ) :
    Interior s (tick j) (s.cut (n-1)+10*tick j) ∧ s.q (s.cut (n-1)+10*tick j)=n := by
  have hh := h.bridge n _ le_rfl (by unfold margin; have := h.many; omega)
  exact ⟨hh.1,hh.2.1⟩

lemma Scale.high_inc (h : Scale p B f b s D) (hm : D ≤ M)
    (hr : Feedback p f s (truncRem p f b s M) E) (i : ℤ)
    (hi : s.q i+1 < s.q (i+Y j)) :
    inc (truncRem p f b s M) i (Y j) ≤ 10000002*E := by
  obtain ⟨he,hl,hu⟩ := h.spaced.high_span i hi
  obtain ⟨hx,hx'⟩ := h.spaced.left_core (s.q i)
  obtain ⟨hy,hy'⟩ := h.spaced.some_core (s.q i+2)
  have ha := hr.trunc_drop h.spaced hl hx'
  have hb := hr.trunc_drop h.spaced hu (he.trans hy'.symm)
  rw [h.exact_core hm hx] at ha
  rw [h.exact_core hm hy] at hb
  unfold inc
  linarith [abs_le.mp (h.flat_core hm hr hx),abs_le.mp (h.flat_core hm hr hy)]

lemma Scale.linear_floor (h : Scale p B f b s D) (hm : D ≤ M)
    (hr : Feedback p f s (truncRem p f b s M) E) (i : ℤ) :
    let v := truncRem p f b s M
    (-linearLoss p s v i) ≤ 60*lowNeg s v (Y j) i + 700000000*E := by
  intro v
  have hf := factor_range h.chall.size p
  have he := hr.nonneg
  have hn : 0 ≤ lowNeg s v (Y j) i := deficit_nn _
  rw [linear_piece]
  split
  · next hi =>
      have hh : -inc v i (Y j) ≤ lowNeg s v (Y j) i := by
        rw [lowNeg,lowDiff,if_pos hi]; exact minus_deficit _
      linarith [mul_le_mul hh hf.2 (by linarith : 0 ≤ factor p) hn]
  · next hi =>
      have hh : inc v i (Y j) ≤ 10000002*E := h.high_inc hm hr i (lt_of_not_ge hi)
      linarith [mul_le_mul hh hf.2 (by linarith : 0 ≤ factor p) (by positivity)]

lemma Scale.loss_control (h : Scale p B f b s D) (hm : D ≤ M)
    (hr : Feedback p f s (truncRem p f b s M) E) :
    let v := truncRem p f b s M
    phaseMass j (lossFall p f) ≤ phaseMass j (gapLoss p f s v) +
      60*phaseMass j (lowNeg s v (Y j)) + 700000000*E*P j := by
  intro v
  have hh (i : ℤ) : lossFall p f i ≤ gapLoss p f s v i +
      60*lowNeg s v (Y j) i + 700000000*E := by
    have hn : 0 ≤ gapLoss p f s v i := deficit_nn _
    have hn' : 0 ≤ lowNeg s v (Y j) i := deficit_nn _
    have he := hr.nonneg
    rw [lossFall,deficit]; apply max_le
    · have hl : -linearLoss p s v i ≤ 60*lowNeg s v (Y j) i + 700000000*E :=
        h.linear_floor hm hr i
      unfold gapLoss
      linarith [minus_deficit (losses p f i-linearLoss p s v i)]
    positivity
  apply (sum_le_sum (s := residues (P j)) (fun i _ => hh i)).trans
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,res_card (p_pos j),
    mul_comm (P j:ℝ)]
  exact le_rfl

end Separation.Square.InfiniteJumps.Grid
