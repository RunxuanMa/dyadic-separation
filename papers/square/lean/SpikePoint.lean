import SpikeMass

/-! A nearby good horizontal row controls each negative excursion by its two endpoint variations. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {s : Stairs j} {B b D ε : ℝ}
variable {i l : ℤ}

def walkVar (v : ℤ → ℝ) (r i : ℤ) :=
  segment i r (fun a => |v (a+1)-v a|)

lemma walkVar_nn (v : ℤ → ℝ) (r i : ℤ) : 0 ≤ walkVar v r i :=
  segment_pos (fun _ => abs_nonneg _) i r

lemma walkVar_le (v : ℤ → ℝ) {r : ℤ} (hi : i ≤ l) (hu : l ≤ i+r) :
    |v l-v i| ≤ walkVar v r i := by
  rcases hi.eq_or_lt with h|h
  · rw [h,sub_self,abs_zero]; exact walkVar_nn _ _ _
  have ht := segment_telescope v i (show 0 < l-i by omega)
  rw [add_sub_cancel] at ht
  rw [← ht]
  apply (abs_sum_le_sum_abs _ _).trans
  dsimp only [walkVar,segment]
  apply sum_le_sum_of_subset_of_nonneg
  · intro a ha; rw [mem_res] at ha ⊢; omega
  exact fun _ _ _ => abs_nonneg _

lemma walk_local {M : ℝ} {d J : ℤ}
    (hd : 0 ≤ d) (hj : 1 ≤ J)
    (hc : ∀ i, Interior s d i → |remMass p f b s i| ≤ M)
    (hi : Interior s (d+J+1) i) {x : ℤ} (hx : 0 ≤ x) (hu : x ≤ J+1) :
    |primitive p f (i+x)-primitive p f i| ≤ walkVar (truncRem p f b s M) (J+1) i := by
  have ha := hi.slide (u := x) hd (by omega)
  have hb := hi.shrink (by omega : d ≤ d+J+1)
  have ht := walkVar_le (truncRem p f b s M) (show i ≤ i+x by omega)
    (show i+x ≤ i+(J+1) by omega)
  rw [truncRem,truncRem,clip_same (hc _ ha),clip_same (hc _ hb),remMass,remMass,
    hi.level (by omega : -(d+J+1) ≤ x ∧ x ≤ d+J+1),sub_sub_sub_cancel_right,
    sub_sub_sub_cancel_right] at ht
  exact ht

lemma prim_long (p : Params j) (f : ℤ → ℝ) (i : ℤ) :
    primitive p f (i+X j)-primitive p f i = longWin p f i+p.A := by
  unfold primitive longWin inc low; rw [Int.cast_add]; ring

lemma Scale.spike_point (h : Scale p B f b s D) {M T : ℝ} {d J : ℤ}
    (hd : 0 ≤ d) (hj : 1 ≤ J) (hs : Samples j J)
    (hc : ∀ i, Interior s d i → |remMass p f b s i| ≤ M)
    (ht : 0 ≤ T) (hu : ∀ i, spike p f D i ≤ T) (i : ℤ) :
    let w := walkVar (truncRem p f b s M) (J+1)
    let r := d+J+1
    spike p f D i ≤ w i+w (i+Y j) + T*(bandMass s r i + bandMass s r (i+Y j)) := by
  intro w r
  have ha : 0 ≤ w i := walkVar_nn _ _ _
  have hb : 0 ≤ w (i+Y j) := walkVar_nn _ _ _
  have hr : 0 ≤ r := by unfold r; omega
  have h₁ := band_nn s hr i
  have h₂ := band_nn s hr (i+Y j)
  by_cases hi : Interior s r i
  · by_cases hi' : Interior s r (i+Y j)
    · apply le_add_of_le_of_nonneg _ (mul_nonneg ht (add_nonneg h₁ h₂))
      obtain ⟨m,hm,hm',hh,hg⟩ := hs s h.spaced i
      have h₃ := h.row_lower m hh (abs_le.mp (h.hit_bound hg).2).2
      have h₄ := walk_local hd hj hc hi (x := m-i) (by omega) (by omega)
      have h₅ := walk_local hd hj hc hi' (x := m-i+1) (by omega) (by omega)
      rw [add_sub_cancel] at h₄
      rw [show i+Y j+(m-i+1)=m+X j by rw [← diag_step]; ring] at h₅
      rw [spike,deficit]
      apply max_le _ (add_nonneg ha hb)
      unfold w
      linarith [prim_window p f i,prim_long p f m,abs_le.mp h₄,abs_le.mp h₅]
    exact (hu i).trans (le_add_of_nonneg_of_le (add_nonneg ha hb)
      (le_mul_of_one_le_right ht (by linarith [band_one hr hi'])))
  exact (hu i).trans (le_add_of_nonneg_of_le (add_nonneg ha hb)
    (le_mul_of_one_le_right ht (by linarith [band_one hr hi])))

end Separation.Square.InfiniteJumps.Grid
