import SpikeUpper

/-! A short window containing a whole transition has a uniform lower bound, even at tiny slack. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {s : Stairs j} {B b D ε : ℝ}
variable {i l : ℤ}

lemma WellSpaced.deep_cut (h : WellSpaced s) {r : ℤ} (hr : 0 ≤ r) (ht : r ≤ tick j)
    (hg : ∀ n, s.cut (n+1) - s.cut n ≤ Y j-2*r) (i : ℤ) :
    ∃ x y, i ≤ x ∧ x ≤ y ∧ y ≤ i+Y j ∧
      Interior s r x ∧ Interior s r y ∧ s.q y = s.q x + 1 := by
  let n := s.q (i+r)
  have hl : s.cut (n-1) < i+r ∧ i+r ≤ s.cut n := s.loc _
  have ha := h.gap (n-1)
  have hb := h.gap n
  have hc := hg (n-1)
  rw [sub_add_cancel] at ha hc
  have hh := h.many
  let x := s.cut n-r
  let y := s.cut n+r+1
  have hx : s.cut (n-1)+r < x ∧ x+r ≤ s.cut n := by unfold x; omega
  have hy : s.cut (n+1-1)+r < y ∧ y+r ≤ s.cut (n+1) := by
    unfold y; rw [add_sub_cancel_right]; omega
  refine ⟨x,y,by unfold x; omega,by unfold x y; omega,by unfold y; omega,
    Interior.of_edges hr hx.1 hx.2,Interior.of_edges hr hy.1 hy.2,?_⟩
  rw [s.on_level (n := n) (i := x) (by omega) (by omega)]
  exact s.on_level (by omega) (by omega)

lemma Scale.deep_spike (h : Scale p B f b s D) (hl : 0 < l) (hu : l+4 ≤ tick j)
    (hg : ∀ n, s.cut (n+1) - s.cut n ≤ Y j-2*(l+4)) (i : ℤ) :
    spike p f D i ≤ 6004*D*P j/l := by
  have hw := h.spaced
  obtain ⟨x,y,hx,hxy,hy,h₁,h₂,he⟩ := hw.deep_cut (by omega) hu hg i
  have hp := hw.len; have := hw.many; have := hw.wid
  have hd : l ≤ P j := by omega
  have ha := h.tail_point hl hd h₁
  have hb := h.tail_point hl hd h₂
  have hr {m n : ℤ} (hm : i ≤ m) (hmn : m ≤ n) (hn : n ≤ i+Y j) :
      primitive p f m - primitive p f n ≤ 2*D := by
    rcases hmn.eq_or_lt with h'|h'
    · rw [h',sub_self]; linarith [h.nn]
    have ht := prim_drop p h.chall.per m (show 0 < n-m by omega) (by omega)
    rw [add_sub_cancel] at ht; exact ht.trans h.negative
  have hh : -(win p f i+6*D) ≤ |remMass p f b s x|+|remMass p f b s y| := by
    have ht : primitive p f y-primitive p f x =
        remMass p f b s y-remMass p f b s x + p.A := by
      unfold remMass; rw [he,Int.cast_add,Int.cast_one]; ring
    linarith [hr le_rfl hx (by omega),hr (by omega) hy le_rfl,prim_window p f i,h.nn,
      le_abs_self (remMass p f b s x),neg_le_abs (remMass p f b s y)]
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  apply (show spike p f D i ≤ |remMass p f b s x|+|remMass p f b s y| from
    max_le hh (by positivity)).trans
  rw [le_div_iff₀ hl']
  linarith

end Separation.Square.InfiniteJumps.Grid
