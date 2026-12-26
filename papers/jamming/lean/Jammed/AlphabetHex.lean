import Jammed.AlphabetStep

/-! # Closing the six-step walk

Rotate the j-th visited center by (6-j) times sixty degrees. The new
successive squared distances are at most 1/5, so all six steps stay in
the open half-plane facing the initial center. A positive residual turn
cannot disappear there. At step six separation forces exact return.
-/

noncomputable section
namespace Jammed.Plane.Alphabet

private theorem accumulate {a b c : Pt} {j : ℝ} (hj : 0 < j)
    (h₁ : dist2 a b ≤ j^2/5) (h₂ : dist2 b c ≤ 1/5) :
    dist2 a c ≤ (j+1)^2/5 := by
  have h : j * dist2 a c ≤ (j+1)*(dist2 a b + j*dist2 b c) := by
    unfold dist2
    linear_combination sq_nonneg (a.1-b.1-j*(b.1-c.1)) +
      sq_nonneg (a.2-b.2-j*(b.2-c.2))
  apply le_of_mul_le_mul_left _ hj
  exact h.trans ((mul_le_mul_of_nonneg_left
    (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hj.le))
    (by positivity : 0 ≤ j+1)).trans_eq (by ring))

private theorem facing {a b : Pt} {j : ℝ} (hj : 0 ≤ j) (hj' : j ≤ 6)
    (ha : 20/3 ≤ dot a a) (hb : 20/3 ≤ dot b b)
    (hd : dist2 a b ≤ j^2/5) : 0 < dot a b := by
  rw [dist_expand] at hd
  linarith only [ha,hb,hd,pow_le_pow_left₀ hj hj' 2]

private theorem forward {a b c : Pt} (hb : 0 < dot a b) (hc : 0 < dot a c)
    (hx : 0 < cross a b) (hy : 0 ≤ cross b c) : 0 < cross a c := by
  have he : dot a b * cross a c = dot a c * cross a b + dot a a * cross b c := by
    unfold dot cross
    ring
  apply pos_of_mul_pos_right _ hb.le
  rw [he]
  exact add_pos_of_pos_of_nonneg (mul_pos hc hx) (mul_nonneg (norm_nonneg a) hy)

private theorem no_walk {S : Finset Pt} (hs : Feasible S) (hl : Local S) (hz : 0 ∉ S)
    {a : Pt} (ha : a ∈ S) (k : ℕ) :
    ∀ j : ℕ, 1 ≤ j → k+j = 6 → ∀ p ∈ S,
      dist2 a (turn^[k] p) ≤ (j:ℝ)^2/5 → 0 < cross a (turn^[k] p) → False := by
  induction k with
  | zero =>
    intro j _ hj p hp hd hx
    obtain rfl : j = 6 := by omega
    rw [Function.iterate_zero_apply] at hd hx
    have hap : a ≠ p := by
      rintro rfl
      simp [cross,mul_comm] at hx
    norm_num at hd
    linarith only [hd,hs.sep _ ha _ hp hap]
  | succ k ih =>
    intro j hj hk p hp hd hx
    rw [Function.iterate_succ_apply] at hd hx
    have hjp : 0 < (j:ℝ) := by positivity
    have hj6 : (j:ℝ)+1 ≤ 6 := by exact_mod_cast show j+1 ≤ 6 by omega
    obtain ⟨q,hq,h⟩ := successor hs hl hz hp
    have he := (repeated_dist k (turn p) q).le.trans h.close
    have hd' := accumulate hjp hd he
    have ha' := (annular hs hl hz ha).1
    have hb : 0 < dot a (turn^[k] (turn p)) := by
      apply facing hjp.le (by linarith only [hj6]) ha' _ hd
      rw [repeated_dot,turn_dot]
      exact h.left.1
    have hc : 0 < dot a (turn^[k] q) := by
      apply facing (by positivity) hj6 ha' _ hd'
      rw [repeated_dot]
      exact h.right.1
    have hy := h.weak.trans_eq (repeated_cross k (turn p) q).symm
    exact ih (j+1) (by omega) (by omega) q hq (by simpa using hd') (forward hb hc hx hy)

/-- Every noncentral disk of a locally blocked filling lies at an exact
tip, without any rationality hypothesis on the configuration. -/
theorem is_tip {S : Finset Pt} (hs : Feasible S) (hl : Local S)
    {p : Pt} (hp : p ∈ S) (hp' : p ≠ 0) : ∃ i, tipAt i = p := by
  obtain ⟨hb,he⟩ := free_disk (hs.bound p hp) (hs.rim p hp)
  apply he
  apply le_antisymm hb
  by_cases hz : 0 ∈ S
  · rw [← dist_zero]
    exact hs.sep _ hp _ hz hp'
  by_contra! h
  obtain ⟨q,hq,hpq⟩ := successor hs hl hz hp
  have hd := (repeated_dist 5 (turn p) q).le.trans hpq.close
  have hx := (hpq.strict h).trans_eq (repeated_cross 5 (turn p) q).symm
  rw [turn_six] at hd hx
  exact no_walk hs hl hz hp 5 1 (by decide) rfl q hq (by simpa using hd) hx

end Jammed.Plane.Alphabet
