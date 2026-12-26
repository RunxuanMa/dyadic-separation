import Separation.JumpSlopeCover

/-! # A local test that forces a global supporting slope

A value between two endpoints cannot fall below both by more than
the error in midpoint concavity. Apply this to F(t)-p*t on a fixed band.
-/
noncomputable section
namespace Separation.Square.Jump
open Geometry Distance Set

def MidError (f : ℝ → ℝ) (A D e : ℝ) :=
  ∀ x ∈ Icc A D, ∀ y ∈ Icc A D, x < y →
    f x + f y ≤ 2*f ((x+y)/2)+e

variable {f : ℝ → ℝ} {A D a b e p m : ℝ}

lemma MidError.tilt (h : MidError f A D e) (p : ℝ) :
    MidError (fun t => f t-p*t) A D e := by
  intro x hx y hy hxy
  dsimp
  linarith only [h x hx y hy hxy]

theorem MidError.valley (h : MidError f A D e) (he : 0 ≤ e)
    (hb : BddBelow (f '' Icc A D)) (hl : A ≤ a) (hr : b ≤ D)
    (hm : m ∈ Icc a b) (ha : p ≤ f a) (hc : p ≤ f b) : p ≤ f m + e := by
  let S := f '' Icc a b
  have hn : S.Nonempty := ⟨f m,mem_image_of_mem _ hm⟩
  have hs : BddBelow S := hb.mono (image_mono (Icc_subset_Icc hl hr))
  have hlow (t : ℝ) (ht : t ∈ Icc a b) : sInf S ≤ f t :=
    csInf_le hs (mem_image_of_mem _ ht)
  have hbound : (p+sInf S-e)/2 ≤ sInf S := by
    apply le_csInf hn
    rintro _ ⟨t,ht,rfl⟩
    have hab := ht.1.trans ht.2
    rcases le_or_gt (2*t) (a+b) with hmid | hmid
    · rcases ht.1.eq_or_lt with hat|hat
      · rw [← hat];linarith only [ha,hlow a ⟨le_rfl,hab⟩,he]
      have ht' : 2*t-a ∈ Icc a b := ⟨by linarith,by linarith⟩
      have h' := h a ⟨hl,hab.trans hr⟩ _ (Icc_subset_Icc hl hr ht') (by linarith)
      rw [show (a+(2*t-a))/2=t by ring] at h'
      linarith only [h',ha,hlow _ ht']
    rcases ht.2.eq_or_lt with htb|htb
    · rw [htb];linarith only [hc,hlow b ⟨hab,le_rfl⟩,he]
    have ht' : 2*t-b ∈ Icc a b := ⟨by linarith,by linarith⟩
    have h' := h _ (Icc_subset_Icc hl hr ht') b ⟨hl.trans hab,hr⟩ (by linarith)
    rw [show (2*t-b+b)/2=t by ring] at h'
    linarith only [h',hc,hlow _ ht']
  linarith only [hbound,hlow _ hm]

theorem MidError.outside (h : MidError f A D e) (he : 0 ≤ e)
    (hb : BddBelow (f '' Icc A D)) (hl : A ≤ a) (ham : a < m) (hmb : m < b)
    (hr : b ≤ D) (ha : f a+e < f m) (hc : f b+e < f m) :
    ∀ t ∈ Icc A D, f m ≤ f t → t ∈ Ioo a b := by
  intro t ht ht'
  constructor
  · exact lt_of_not_ge fun hta =>
      ha.not_ge (h.valley he hb ht.1 (hmb.le.trans hr) ⟨hta,ham.le⟩ ht' le_rfl)
  exact lt_of_not_ge fun hbt =>
    hc.not_ge (h.valley he hb (hl.trans ham.le) ht.2 ⟨hmb.le,hbt⟩ le_rfl ht')

lemma tilt_bdd {n : ℕ} (hn : 2 ≤ n) (hA : 0 < A) (hD : Room n D) (p : ℝ) :
    BddBelow ((fun t => value n t-p*t) '' Icc A D) := by
  obtain ⟨s,hs,hy⟩ := hD
  have H := zero_eligible (Fin n) (by simpa using hn)
  refine ⟨value n D - max (p*A) (p*D),?_⟩
  rintro _ ⟨t,ht,rfl⟩
  have ht0 := hA.trans_le ht.1
  have hfeas := hy.mono (nested (ht0.trans_le ht.2).le hs.le)
  apply sub_le_sub
  · exact div_le_div_of_nonneg_right (H.antitone ht0.le ht.2 hfeas) (by norm_num)
  rcases le_total 0 p with hp|hp
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_left ht.2 hp)
  exact le_max_of_le_left (mul_le_mul_of_nonpos_left ht.1 hp)

end Separation.Square.Jump
