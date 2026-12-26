import MirrorLevels

/-! Extracting the four unit contributions to a positive weighted sum. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {s : Stairs j} {B b D ε : ℝ}
variable {i l : ℤ}
variable {R n : ℤ} {C : ℝ}

def fourSum (s : Stairs j) (g : ℤ → ℝ) (n : ℤ) :=
  g (s.cut n)+g (s.cut (n+1))+g (s.cut (n+2))+g (s.cut (n+3))

lemma WellSpaced.rising (hw : WellSpaced s) (n : ℤ) : s.cut n < s.cut (n+1) := by
  have := hw.many; have := hw.gap n; omega

lemma WellSpaced.cut_wt (hw : WellSpaced s) (n : ℤ) : s.wt (s.cut n) = 1 := by
  have hl := hw.rising (n-1)
  rw [sub_add_cancel] at hl
  have hh := s.on_level hl le_rfl
  have ht := s.slab (i := s.cut n+1) (n := n) (by omega) (by linarith [hw.rising n])
  rw [Stairs.wt,hh,ht,Int.cast_add,Int.cast_one]; ring

lemma WellSpaced.four_le (hw : WellSpaced s) (n : ℤ) (hf : Cyclic (P j) f)
    (hn : ∀ i, 0 ≤ f i) :
    fourSum s f n ≤ ∑ i ∈ residues (P j), s.wt i * f i := by
  have hp : Cyclic (P j) (fun i => s.wt i * f i) := by
    intro i l h; dsimp; rw [s.wt_per _ _ h,hf _ _ h]
  let a := s.cut (n+1)-s.cut n
  let b := s.cut (n+2)-s.cut n
  let c := s.cut (n+3)-s.cut n
  have h₁ := hw.rising n
  have h₂ := hw.rising (n+1)
  have h₃ := hw.rising (n+2)
  have h₄ := hw.rising (n+3)
  rw [show n+1+1=n+2 by ring] at h₂
  rw [show n+2+1=n+3 by ring] at h₃
  rw [show n+3+1=n+4 by ring,s.cut_four] at h₄
  have ha : 0 < a ∧ a < b ∧ b < c ∧ c < P j := by unfold a b c; omega
  have hs : ({0,a,b,c} : Finset ℤ) ⊆ residues (P j) := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rw [mem_res]; omega
  rw [← sum_shift (p_pos j) hp (s.cut n)]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := fun t => s.wt (t+s.cut n)*f (t+s.cut n))
    hs (fun i _ _ => mul_nonneg (s.wt_nn _) (hn _)))
  rw [sum_insert (by simp only [mem_insert,mem_singleton]; omega),
    sum_insert (by simp only [mem_insert,mem_singleton]; omega),
    sum_insert (by simp only [mem_singleton]; omega),sum_singleton]
  simp only [a,b,c,zero_add,sub_add_cancel,hw.cut_wt,one_mul,fourSum,add_assoc,le_refl]

end Separation.Square.InfiniteJumps.Grid
