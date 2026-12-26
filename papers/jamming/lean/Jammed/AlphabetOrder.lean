import Jammed.AlphabetTips
import Jammed.PopulationGaps

/-! # Ordered tip sets and the gap words

The geometric separation and positive spanning conditions are exactly
the lower and upper bounds on cyclic gaps in the counting module.
-/

noncomputable section
namespace Jammed.Plane.Alphabet
open Finset Jammed.Population

variable {k : ℕ}

private theorem lower_gaps (p : Gaps.Pattern k) {a b : Fin (k+1)} (hab : a < b) :
    (p.pos a).val + 2 ≤ (p.pos b).val ∧ (p.pos b).val + 2 ≤ (p.pos a).val + 12 := by
  have hm := (Gaps.strictMono_pos p).monotone
  let j : Fin k := ⟨a.val,by omega⟩
  have he : j.castSucc = a := Fin.ext rfl
  have h := (p.adjacent j).1
  rw [he] at h
  have h₁ := hm (show j.succ ≤ b by simp only [Fin.le_def,Fin.val_succ,j]; omega)
  have h₂ := hm (show 0 ≤ a from Fin.zero_le a)
  have h₃ := hm (Fin.le_last b)
  have hh := p.closing
  omega

theorem pattern_spaced (p : Gaps.Pattern k) : Spaced (Gaps.tips p) := by
  intro i hi j hj hn
  obtain ⟨a,_,rfl⟩ := mem_image.mp hi
  obtain ⟨b,_,rfl⟩ := mem_image.mp hj
  rcases lt_or_gt_of_ne (show a ≠ b from fun he => hn (congrArg p.pos he)) with h | h
  · exact .inl (lower_gaps p h)
  · exact .inr (lower_gaps p h)

theorem pattern_reach (p : Gaps.Pattern k) : Reach (Gaps.tips p) := by
  have hm (i) : p.pos i ∈ Gaps.tips p := mem_image_of_mem _ (mem_univ i)
  refine ⟨⟨_,hm 0⟩,?_⟩
  intro i hi
  obtain ⟨a,_,rfl⟩ := mem_image.mp hi
  by_cases h : a.val < k
  · let j : Fin k := ⟨a.val,h⟩
    have he : j.castSucc = a := Fin.ext rfl
    have hn := p.adjacent j
    rw [he] at hn
    exact ⟨_,hm j.succ,.inl ⟨by omega,hn.2⟩⟩
  · obtain rfl : a = Fin.last k := Fin.ext (by rw [Fin.val_last]; omega)
    exact ⟨_,hm 0,.inr p.closing.2⟩

private theorem two_le {U : Finset Index} (hr : Reach U) : 2 ≤ U.card := by
  obtain ⟨i,hi⟩ := hr.1
  obtain ⟨j,hj,ha⟩ := hr.2 i hi
  have h : ({i,j} : Finset Index) ⊆ U := insert_subset hi (singleton_subset_iff.mpr hj)
  have he := card_le_card h
  rwa [card_pair (ahead_ne ha)] at he

private theorem of_order {U : Finset Index} (h : Spaced U) (hr : Reach U)
    (hk : 0 < k) (e : U.card = k+1) :
    ∃ p : Gaps.Pattern k, Gaps.tips p = U := by
  let f := U.orderEmbOfFin e
  have hf (i) : f i ∈ U := U.orderEmbOfFin_mem e i
  have hc : univ.image f = U := U.image_orderEmbOfFin_univ e
  have ha (a) : ∃ b, Ahead (f a) (f b) := by
    obtain ⟨j,hj,hh⟩ := hr.2 _ (hf a)
    rw [← hc] at hj
    obtain ⟨b,_,rfl⟩ := mem_image.mp hj
    exact ⟨b,hh⟩
  have hl {a b} (hab : a < b) :
      (f a).val+2 ≤ (f b).val ∧ (f b).val+2 ≤ (f a).val+12 := by
    have hlt := f.strictMono hab
    have hfar := h _ (hf a) _ (hf b) hlt.ne
    unfold Far at hfar
    change (f a).val < (f b).val at hlt
    omega
  have adj (i : Fin k) :
      (f i.castSucc).val+2 ≤ (f i.succ).val ∧ (f i.succ).val ≤ (f i.castSucc).val+5 := by
    refine ⟨(hl (Fin.castSucc_lt_succ i)).1,?_⟩
    obtain ⟨b,hb⟩ := ha i.castSucc
    rcases hb with ⟨hb,hb'⟩ | hb
    · have hlt : i.castSucc < b := f.lt_iff_lt.mp hb
      have hle : i.succ ≤ b := by
        rw [Fin.le_def,Fin.val_succ]
        exact hlt
      exact le_trans (f.monotone hle) hb'
    · omega
  have close : (f (Fin.last k)).val+2 ≤ (f 0).val+12 ∧
      (f 0).val+12 ≤ (f (Fin.last k)).val+5 := by
    refine ⟨(hl (show 0 < Fin.last k by simpa [Fin.lt_def] using hk)).2,?_⟩
    obtain ⟨b,hb⟩ := ha (Fin.last k)
    have h₁ : (f 0).val ≤ (f b).val := f.monotone (Fin.zero_le b)
    have h₂ : (f b).val ≤ (f (Fin.last k)).val := f.monotone (Fin.le_last b)
    unfold Ahead at hb
    omega
  exact ⟨⟨f,adj,close⟩,hc⟩

/-- The ordered list is derived from the unlabeled tip set itself. -/
theorem order_pattern {U : Finset Index} (h : Spaced U) (hr : Reach U) :
    ∃ k : ℕ, ∃ p : Gaps.Pattern k, Gaps.tips p = U := by
  have h₂ := two_le hr
  exact ⟨U.card-1,of_order h hr (by omega) (by omega)⟩

end Jammed.Plane.Alphabet
