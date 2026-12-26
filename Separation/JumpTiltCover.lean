import Separation.JumpTilt
import Separation.JumpExposed

/-! # Covering a local interval of slopes by global contacts -/
noncomputable section
namespace Separation.Square.Jump
open Set
open scoped Classical
variable {n : ℕ} {A D a m b e p : ℝ}

/-- Slopes selected from local samples are supported inside that
window when the maximization runs over the entire band. -/
theorem tilt_cover (hn : 2 ≤ n) (hA : 0 < A) (hD : Room n D)
    (hl : A ≤ a) (ham : a < m) (hmb : m < b) (hr : b ≤ D)
    (he : 0 ≤ e) (h : MidError (value n) A D e)
    (hp : (value n b-value n m+e)/(b-m) < p)
    (hq : p < (value n m-value n a-e)/(m-a)) :
    ∃ t ∈ Ioo a b, (∀ x ∈ Icc A D, value n x-p*x ≤ value n t-p*t) ∧
      (Event n t ∨ (Turn n t ∧ p < leftRate n t ∧ (vertical n t ∨ rightRate n t ≤ p))) := by
  have hu : value n a-p*a+e < value n m-p*m :=
    by linarith only [(lt_div_iff₀ (sub_pos.mpr ham)).mp hq]
  have hv : value n b-p*b+e < value n m-p*m :=
    by linarith only [(div_lt_iff₀ (sub_pos.mpr hmb)).mp hp]
  have hout := (h.tilt p).outside he (tilt_bdd hn hA hD p) hl ham hmb hr hu hv
  have hleft : value n A-p*A < value n m-p*m :=
    lt_of_not_ge fun hge => hl.not_gt (hout A ⟨le_rfl,by linarith⟩ hge).1
  have hright : value n D-p*D < value n m-p*m :=
    lt_of_not_ge fun hge => hr.not_gt (hout D ⟨by linarith,le_rfl⟩ hge).2
  obtain ⟨t,ht,hs,_,hs'⟩ := exposed_first_max hn hA (hl.trans_lt ham)
    (hmb.trans_le hr) hD hleft hright
  exact ⟨t,hout t (Ioo_subset_Icc_self ht)
    (hs m ⟨hl.trans ham.le,hmb.le.trans hr⟩),hs,hs'⟩

theorem tilt_loss (hn : 2 ≤ n) (hA : 0 < A) (hD : Room n D)
    (hl : A ≤ a) (ham : a < m) (hmb : m < b) (hr : b ≤ D)
    (he : 0 ≤ e) (h : MidError (value n) A D e)
    (hj : ∀ t ∈ Ioo a b, exposed n A D t → ¬ Event n t)
    (hv : ∀ t ∈ Ioo a b, exposed n A D t → ¬ vertical n t) :
    (value n m-value n a-e)/(m-a) - (value n b-value n m+e)/(b-m) ≤
      exposedPart n A D a b := by
  refine cover_length _ (rightRate n) (leftRate n) ?_ ?_
  · intro t ht
    exact (sub_nonneg.mp (rate_gap_pos (Finset.mem_filter.mp ht).1).le)
  intro p hp
  obtain ⟨t,ht,hs,hb⟩ := tilt_cover hn hA hD hl ham hmb hr he h hp.1 hp.2
  have hx : exposed n A D t := ⟨p,hs⟩
  obtain ⟨hu,h₁,h₂⟩ := hb.resolve_left (hj t ht hx)
  have h₃ := hv t ht hx
  exact ⟨t,Finset.mem_filter.mpr ⟨mem_finiteTurns.mpr ⟨hu,h₃⟩,ht,hx⟩,h₂.resolve_left h₃,h₁⟩

end Separation.Square.Jump
