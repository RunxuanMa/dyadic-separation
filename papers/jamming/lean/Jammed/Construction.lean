import Jammed.Schedule
import Jammed.PopulationChecker

/-! # Realizations of the two population formulas -/

namespace Jammed.Plane
open Finset
open Jammed.Population

def Many (m n k : ℕ) : Prop :=
  ∃ f : (Fin k → Bool) → Finset Pt, Function.Injective f ∧
    ∀ q, Sound m (f q) ∧ (f q).card = n

theorem realization {m a b : ℕ} (hm : 0 < m) {U : Finset Node}
    (hU : U ⊆ rect m m) (hl : Layout m (cuts U)) (hab : a+b ≤ (m-1)^2 + U.card) :
    Many m (16*m^2 + 4*m + 7*(m^2-U.card) + 4*a + 7*b) (m^2-U.card+b) := by
  obtain ⟨A,B,h,hA,hB⟩ := schedule hU hab
  have hr : Many m (16*m^2 + 4*m + 4*A.card + 7*B.card) B.card := h.realize hm hl
  rw [hA,hB] at hr
  convert hr using 1
  ring

theorem original {m a b : ℕ} (hm : 0 < m) (hab : a+b ≤ (m-1)^2) :
    Many m (23*m^2 + 4*m + 4*a + 7*b) (m^2+b) := by
  have hu : (∅ : Finset Node) ⊆ rect m m := empty_subset _
  have hl : Layout m (cuts ∅) := by
    constructor <;> simp [cuts]
  have h := realization hm hu hl (a := a) (b := b) (by simpa using hab)
  simp only [card_empty, Nat.sub_zero] at h
  convert h using 1
  ring

def opened (m : ℕ) : Finset Node :=
  (rect m m).filter fun p => 0 < p.1 ∧ p.1+1 < m ∧ 0 < p.2 ∧ p.2+1 < m ∧
    (p.1+p.2)%2 = 0

theorem chess_layout (m : ℕ) : Layout m (cuts (opened m)) := by
  constructor
  · intro i _ j _ h
    obtain ⟨_,ha,hb,hc,hd,_⟩ := mem_filter.mp h
    exact ⟨ha,hb,hc,hd⟩
  · intro i _ j _ h g
    have a := (mem_filter.mp h).2.2.2.2.2
    have b := (mem_filter.mp g).2.2.2.2.2
    dsimp only at a b
    omega
  · intro i _ j _ h g
    have a := (mem_filter.mp h).2.2.2.2.2
    have b := (mem_filter.mp g).2.2.2.2.2
    dsimp only at a b
    omega

theorem checkerboard {m a b : ℕ} (hm : 0 < m) (hab : a+b ≤ Board.H m) :
    Many m (Board.base m + 4*a + 7*b) (Board.F m + b) := by
  have hU : opened m ⊆ rect m m := filter_subset _ _
  have hq : (opened m).card = Board.Q m := Board.card_open_range m
  have h := realization hm hU (chess_layout m) (a := a) (b := b)
    (by rw [hq]; exact hab)
  rw [hq] at h
  exact h

theorem capacity {m : ℕ} (hm : 0 < m) :
    ∃ S : Finset Pt, Sound m S ∧ S.card = 23*m^2 + 4*m + 7*(m-1)^2 := by
  obtain ⟨f,_,h⟩ := original hm (a := 0) (b := (m-1)^2) (by simp)
  exact ⟨f (fun _ => false),by simpa using h (fun _ => false)⟩

end Jammed.Plane
