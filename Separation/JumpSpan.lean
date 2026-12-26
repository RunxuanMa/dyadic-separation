import Separation.JumpCeiling
import Separation.JumpWidth

/-! # Confining global supporting slopes over the middle half of a window -/
noncomputable section
namespace Separation.Square.Jump
open Set Filter JumpMesh

variable {A D a m b t p e L r : ℝ} {n : ℕ}

private lemma reflected (f : ℝ → ℝ) (he : 0 ≤ e) (h : MidError f A D e)
    (ha : A ≤ a) (hb : b ≤ D) (ht : t ∈ Icc a b) (hm : (a+b)/2 = m) :
    f t + f (a+b-t) ≤ 2*f m + e := by
  have hx := Icc_subset_Icc ha hb ht
  have hy : a+b-t ∈ Icc A D := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  rcases lt_trichotomy t (a+b-t) with hlt|heq|hgt
  · rw [show m = (t+(a+b-t))/2 by linarith]
    exact h _ hx _ hy hlt
  · rw [← heq,show m = t by linarith];linarith
  rw [show m = (a+b-t+t)/2 by linarith,add_comm (f t)]
  exact h _ hy _ hx hgt

lemma secant_span (hn : 2 ≤ n) (hA : 0 < A) (hD : Room n D)
    (he : 0 ≤ e) (h : MidError (value n) A D e) (ha : A ≤ a) (hb : b ≤ D)
    (hab : a < b) (hm : (a+b)/2 = m)
    (hc : 2*value n m - value n a - value n b + 2*e ≤ L)
    (hr : 0 < r) (ht : a+r ≤ t) (ht' : t+r ≤ b) (hp : p ∈ supports n A D t) :
    let s := (value n b-value n a)/(b-a)
    s-L/r ≤ p ∧ p ≤ s+L/r := by
  intro s
  let f := fun z => value n z-s*z
  have heq : f a = f b := by
    have hs : s*(b-a) = value n b-value n a := div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
    unfold f
    linarith only [hs]
  have h' : MidError f A D e := h.tilt s
  have hy : f a ≤ f (a+b-t) + e :=
    h'.valley he (tilt_bdd hn hA hD s) ha hb ⟨by linarith,by linarith⟩ le_rfl heq.le
  have ht₀ := reflected f he h' ha hb (t := t) ⟨by linarith,by linarith⟩ hm
  have hc' : 2*f m-f a-f b+2*e ≤ L := by
    unfold f
    linarith only [hc,congrArg (fun x => x*s) hm]
  have h₁ : (p-s)*(b-t) ≥ -L := by
    have hpb := hp b ⟨ha.trans hab.le,hb⟩
    unfold f at ht₀ hy heq hc'
    linarith only [ht₀,hy,heq,hc',hpb]
  have h₂ : (p-s)*(t-a) ≤ L := by
    have hpa := hp a ⟨ha,hab.le.trans hb⟩
    unfold f at ht₀ hy heq hc'
    linarith only [ht₀,hy,heq,hc',hpa]
  have hL : 0 ≤ L := by
    have hv := h _ ⟨ha,hab.le.trans hb⟩ _ ⟨ha.trans hab.le,hb⟩ hab
    rw [hm] at hv
    linarith only [hc,hv,he]
  constructor
  · rw [sub_le_comm,le_div_iff₀ hr]
    rcases le_total p s with hps|hps
    · linarith only [h₁,mul_le_mul_of_nonneg_left ht' (sub_nonneg.mpr hps)]
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hps) hr.le).trans hL
  rw [← sub_le_iff_le_add',le_div_iff₀ hr]
  rcases le_total s p with hps|hps
  · linarith only [h₂,mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hps)]
  exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hps) hr.le).trans hL

end Separation.Square.Jump
