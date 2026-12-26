import Jammed.ExpandedMaskBase

/-! # Covering and restriction of the reflected checkerboard -/

namespace Jammed.Plane.Expanded
open Angular Finset

variable {m : ℕ}

private theorem unstamped (hm : 3 ≤ m) (w : Socket → Bool) (i j : ℤ)
    (ho : (i+j)%2 = 1) (hs : stamp m w i j = none) :
    ((MaskAxis.read m ((i+j)/2)).1,(MaskAxis.read m ((i-j)/2)).1) ∈ opened m := by
  by_contra hn
  have hh : (false,(MaskAxis.read m ((i+j)/2)).1,(MaskAxis.read m ((i-j)/2)).1) ∈
      required m (opened m) :=
    mem_required.mpr ⟨rfl,⟨MaskAxis.bound hm _,MaskAxis.bound hm _⟩,hn⟩
  simp [stamp,ho,paint,hh] at hs

/-- The boundary row is complete. Any odd site omitted by the mask folds
to an interior cell, so both of its forward diagonal neighbors fold to
cells of the opposite color. -/
theorem stamp_cover (hm : 3 ≤ m) (w : Socket → Bool) :
    Covering (fun i j => stamp m w i j ≠ none) := by
  apply covering_of_neighbours
  · intro i hs
    have he := unstamped hm w i (1-i) (by omega) hs
    have hl := (mem_filter.mp he).2.1
    rw [show (i+(1-i))/2 = 0 by omega,
      MaskAxis.inside (by decide : (0:ℤ) ≤ 0) (by omega : (0:ℤ) < m)] at hl
    exact lt_irrefl _ hl
  · intro i j ho
    by_cases h : stamp m w i j = none
    · obtain ⟨_,hl,hr,hb,ht,hc⟩ := mem_filter.mp (unstamped hm w i j ho h)
      dsimp only at hl hr hb ht hc
      constructor
      · right
        intro he
        have hg := (mem_filter.mp
          (unstamped hm w (i+1) (j+1) (by omega) he)).2.2.2.2.2
        rw [show (i+1+(j+1))/2 = (i+j)/2+1 by omega,
          show i+1-(j+1) = i-j by omega] at hg
        dsimp only at hg
        have hn := MaskAxis.neighbor hm _ hl hr
        omega
      · right
        intro he
        have hg := (mem_filter.mp
          (unstamped hm w (i+1) (j-1) (by omega) he)).2.2.2.2.2
        rw [show i+1+(j-1) = i+j by omega,
          show (i+1-(j-1))/2 = (i-j)/2+1 by omega] at hg
        dsimp only at hg
        have hn := MaskAxis.neighbor hm _ hb ht
        omega
    · exact ⟨.inl h,.inl h⟩

theorem stamp_inside (hm : 3 ≤ m) (w : Socket → Bool) (i j : ℤ) (b : Bool)
    (hl : 0 < i+j) (hr : i+j < 2*m) (hb : 0 < i-j) (ht : i-j < 2*m) :
    stamp m w i j = some b ↔
      ∃ s ∈ required m (opened m), i = (s.2.1 : ℤ)+s.2.2+1 ∧ j = (s.2.1 : ℤ)-s.2.2 ∧ b = w s := by
  let s : Socket := (false,((i+j)/2).toNat,((i-j)/2).toNat)
  have he (ho : (i+j)%2 = 1) :
      stamp m w i j = if s ∈ required m (opened m) then some (w s) else none := by
    rw [stamp,if_pos ho,MaskAxis.inside (by omega : 0 ≤ (i+j)/2) (by omega : (i+j)/2 < m),
      MaskAxis.inside (by omega : 0 ≤ (i-j)/2) (by omega : (i-j)/2 < m)]
    simp only [paint,s,ite_true]
  constructor
  · intro hs
    have ho := stamp_odd hm w i j (by rw [hs]; simp)
    rw [he ho] at hs
    split at hs
    · rename_i h
      refine ⟨s,h,?_,?_,(Option.some.inj hs).symm⟩ <;> dsimp only [s] <;> omega
    · contradiction
  · rintro ⟨t,ht,hi,hj,rfl⟩
    have hoe : (i+j)%2 = 1 := by omega
    have hts : t = s := by
      refine Prod.ext (mem_required.mp ht).1 (Prod.ext ?_ ?_) <;> dsimp only [s] <;> omega
    rw [he hoe,← hts,if_pos ht]

end Jammed.Plane.Expanded
