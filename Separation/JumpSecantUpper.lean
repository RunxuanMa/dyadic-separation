import Separation.JumpMass

/-! # Supporting slope widths bounded by exterior secants -/
noncomputable section
namespace Separation.Square.Jump
open Set

/-- Both sorts of singularities draw their supporting slopes from the
same interval between exterior secants, enlarged by the midpoint error. -/
theorem outer_secants {n : ℕ} {A D u v r e : ℝ} (hn : 2 ≤ n) (hA : 0 < A)
    (hD : Room n D) (hl : A ≤ u-r) (hr : v+r ≤ D) (hpos : 0 < r) (huv : u < v)
    (he : 0 ≤ e) (h : MidError (value n) A D e) :
    (jumpWidth n A D (Ioo u v) + turnWidth n A D (Ioo u v))*r ≤
      value n u-value n (u-r) - (value n (v+r)-value n v) + 2*e := by
  let L := (value n (v+r)-value n v-e)/r
  let R := (value n u-value n (u-r)+e)/r
  have hL (p : ℝ) (hp : value n (v+r)-p*(v+r) ≤ value n v-p*v+e) : L ≤ p :=
    (div_le_iff₀ hpos).mpr (by linarith only [hp])
  have hR (p : ℝ) (hp : value n (u-r)-p*(u-r) ≤ value n u-p*u+e) : p ≤ R :=
    (le_div_iff₀ hpos).mpr (by linarith only [hp])
  have hLR : L ≤ R := by
    let s := (value n (v+r)-value n (u-r))/(v+r-(u-r))
    have hs : s*(v+r-(u-r)) = value n (v+r)-value n (u-r) :=
      div_mul_cancel₀ _ (by linarith)
    have h' : value n (u-r)-s*(u-r) = value n (v+r)-s*(v+r) := by linarith only [hs]
    exact (hL s ((h.tilt s).valley he (tilt_bdd hn hA hD s) hl hr
       ⟨by linarith,by linarith⟩ h'.ge le_rfl)).trans
      (hR s ((h.tilt s).valley he (tilt_bdd hn hA hD s) hl hr
         ⟨by linarith,by linarith⟩ le_rfl h'.le))
  have hw : Ioo u v ⊆ Icc A D := by
    intro t ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hp : ∀ t ∈ Ioo u v, ∀ p ∈ supports n A D t, L ≤ p ∧ p ≤ R := by
    intro t ht p hp
    constructor
    · exact hL p ((h.tilt p).valley he (tilt_bdd hn hA hD p) (hw ht).1 hr ⟨ht.2.le,by linarith⟩
        (hp (v+r) ⟨by linarith,hr⟩) le_rfl)
    exact hR p ((h.tilt p).valley he (tilt_bdd hn hA hD p) hl (hw ht).2 ⟨by linarith,ht.1.le⟩
      le_rfl (hp (u-r) ⟨hl,by linarith⟩))
  refine (mul_le_mul_of_nonneg_right (combined_width_le hp hLR hw) hpos.le).trans ?_
  unfold R L
  rw [sub_mul,div_mul_cancel₀ _ hpos.ne',div_mul_cancel₀ _ hpos.ne']
  linarith only

end Separation.Square.Jump
