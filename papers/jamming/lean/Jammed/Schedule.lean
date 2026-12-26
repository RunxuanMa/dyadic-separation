import Jammed.Packing
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.EquivFin

/-! # Selecting prescribed numbers of distinct sockets -/

namespace Jammed.Plane
open Finset

def required (m : ℕ) (U : Finset Node) : Finset Socket := {false} ×ˢ (rect m m \ U)
def free (m : ℕ) (U : Finset Node) : Finset Socket :=
  ({false} ×ˢ U) ∪ ({true} ×ˢ (Ico 1 m ×ˢ Ico 1 m))
def cuts (U : Finset Node) (i j : ℕ) : Prop := (i,j) ∈ U

variable {m : ℕ} {U : Finset Node} {s : Socket}

theorem mem_required : s ∈ required m U ↔
    s.1 = false ∧ (s.2.1 < m ∧ s.2.2 < m) ∧ s.2 ∉ U := by
  simp only [required,mem_product,mem_singleton,mem_sdiff,rect,mem_range]

theorem mem_free : s ∈ free m U ↔ (s.1 = false ∧ s.2 ∈ U) ∨
    (s.1 = true ∧ (1 ≤ s.2.1 ∧ s.2.1 < m) ∧ (1 ≤ s.2.2 ∧ s.2.2 < m)) := by
  simp only [free,mem_product,mem_singleton,mem_union,mem_Ico]

theorem no_overlap (m : ℕ) (U : Finset Node) : Disjoint (required m U) (free m U) := by
  apply disjoint_left.mpr
  intro s hs ht
  obtain ⟨e,_,hn⟩ := mem_required.mp hs
  rcases mem_free.mp ht with ht | ht
  · exact hn ht.2
  · exact Bool.false_ne_true (e.symm.trans ht.1)

theorem required_card (hU : U ⊆ rect m m) :
    (required m U).card = m^2 - U.card := by
  rw [required,card_product,card_singleton,one_mul,card_sdiff_of_subset hU]
  simp [rect,sq]

theorem free_card (m : ℕ) (U : Finset Node) :
    (free m U).card = (m-1)^2 + U.card := by
  have h : Disjoint ({false} ×ˢ U) ({true} ×ˢ (Ico 1 m ×ˢ Ico 1 m)) := by
    apply disjoint_left.mpr
    intro p hs ht
    exact Bool.false_ne_true ((mem_singleton.mp (mem_product.mp hs).1).symm.trans
      (mem_singleton.mp (mem_product.mp ht).1))
  unfold free
  rw [card_union_of_disjoint h]
  simp only [card_product,card_singleton,one_mul,Nat.card_Ico,sq,add_comm]

theorem all_legal (hU : U ⊆ rect m m) : AllLegal m (required m U ∪ free m U) := by
  intro s hs
  rcases mem_union.mp hs with h | h
  · obtain ⟨e,hc,_⟩ := mem_required.mp h
    exact ⟨hc.1,hc.2,by simp [e]⟩
  · rcases mem_free.mp h with ⟨e,hu⟩ | ⟨_,⟨hi,ha⟩,hj,hb⟩
    · have he := hU hu
      simp only [rect,mem_product,mem_range] at he
      exact ⟨he.1,he.2,by simp [e]⟩
    · exact ⟨ha,hb,fun _ => ⟨hi,hj⟩⟩

structure Schedule (m : ℕ) (U : Finset Node) (A B : Finset Socket) : Prop where
  safe : AllLegal m (A ∪ B)
  disj : Disjoint A B
  full : required m U ⊆ B

theorem schedule (hU : U ⊆ rect m m) {a b : ℕ} (hab : a+b ≤ (m-1)^2 + U.card) :
    ∃ A B : Finset Socket, Schedule m U A B ∧ A.card = a ∧ B.card = m^2 - U.card + b := by
  rw [← free_card] at hab
  obtain ⟨A,ha,hA⟩ := exists_subset_card_eq
    (show a ≤ (free m U).card by omega)
  have hh : b ≤ (free m U \ A).card := by rw [card_sdiff_of_subset ha]; omega
  obtain ⟨D,hd,hD⟩ := exists_subset_card_eq hh
  have hd' : D ⊆ free m U := fun _ j => (mem_sdiff.mp (hd j)).1
  have he := no_overlap m U
  refine ⟨A,required m U ∪ D,⟨?_,?_,subset_union_left⟩,hA,?_⟩
  · intro s hs
    apply all_legal hU s
    rcases mem_union.mp hs with t | t
    · exact mem_union_right _ (ha t)
    · rcases mem_union.mp t with t | t
      · exact mem_union_left _ t
      · exact mem_union_right _ (hd' t)
  · exact disjoint_union_right.mpr ⟨he.symm.mono_left ha,
      disjoint_left.mpr fun _ i j => (mem_sdiff.mp (hd j)).2 i⟩
  · rw [card_union_of_disjoint (he.mono_right hd'),required_card hU,hD]

variable {A B : Finset Socket}

noncomputable def word (B : Finset Socket) (q : Fin B.card → Bool) (s : Socket) : Fill :=
  if hs : s ∈ B then some (q (B.equivFin ⟨s,hs⟩)) else none

theorem Schedule.realize (h : Schedule m U A B) (hm : 0 < m) (hl : Layout m (cuts U)) :
    ∃ f : (Fin B.card → Bool) → Finset Pt, Function.Injective f ∧
      ∀ q, Sound m (f q) ∧ (f q).card = 16*m^2 + 4*m + 4*A.card + 7*B.card := by
  refine ⟨fun q => packing m (A ∪ B) (word B q),?_,?_⟩
  · intro q p he
    funext i
    obtain ⟨s,hs⟩ := B.equivFin.surjective i
    have e := recover he (mem_union_right A s.property)
    simp [word,s.property,hs] at e
    exact e
  · intro q
    constructor
    · apply sound hm hl h.safe
      intro i hi j hj hn
      have hs : (false,i,j) ∈ B := h.full (mem_required.mpr ⟨rfl,⟨hi,hj⟩,hn⟩)
      exact ⟨mem_union_right A hs,q (B.equivFin ⟨_,hs⟩),by simp [word,hs]⟩
    · rw [packing_card,sum_union h.disj]
      have hA (s : Socket) (hs : s ∈ A) : word B q s = none :=
        dif_neg (disjoint_left.mp h.disj hs)
      have hB (s : Socket) (hs : s ∈ B) : word B q s ≠ none := by simp [word,hs]
      rw [sum_congr (s₁ := A) rfl (g := fun _ => (4:ℕ)) (fun i hi => if_pos (hA i hi)),
        sum_congr (s₁ := B) rfl (g := fun _ => (7:ℕ)) (fun i hi => if_neg (hB i hi))]
      simp only [sum_const,smul_eq_mul]
      ring

end Jammed.Plane
