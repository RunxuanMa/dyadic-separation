import Rect

/-! Two-step cancellation on finite intervals, with both endpoints retained. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset

lemma line_range {n : ℤ} (hn : 0 ≤ n) (f : ℤ → ℝ) :
    ∑ i ∈ Icc 0 n, f i = ∑ i ∈ range (n.toNat+1), f ↑i := by
  symm
  refine sum_bij (fun i _ => (i:ℤ)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i h; rw [mem_range] at h; rw [mem_Icc]; dsimp; omega
  · intro i _ a _ h; dsimp at h; omega
  · intro a h; rw [mem_Icc] at h
    exact ⟨a.toNat,mem_range.mpr (by omega),by dsimp; omega⟩

def border (n : ℤ) (f : ℤ → ℝ) := f (-2) + f (-1) - f (n-1) - f n

lemma translate_two {n : ℤ} (hn : 0 ≤ n) (f : ℤ → ℝ) :
    ∑ i ∈ Icc 0 n, f (i-2) - ∑ i ∈ Icc 0 n, f i = border n f := by
  let g := fun i : ℕ => f ((i:ℤ)-2) + f ((i:ℤ)-1)
  rw [← sum_sub_distrib, line_range hn]
  calc
    _ = ∑ i ∈ range (n.toNat+1), (g i - g (i+1)) := by
      refine sum_congr rfl fun i _ => ?_
      simp only [g,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,
        show (i:ℤ)+1-2 = i-1 by ring]
      ring
    _ = _ := by
      rw [sum_range_sub']
      simp only [g,border,Nat.cast_zero,zero_sub,Nat.cast_add,Nat.cast_one,
        Int.toNat_of_nonneg hn,add_sub_cancel_right,show n+1-2=n-1 by ring]
      ring

abbrev LineOp := (ℤ → ℤ → ℝ) → ℝ
abbrev Kernel4 := ℤ → ℤ → ℤ → ℤ → ℝ

def tgt (n : ℤ) : LineOp := fun f => border n (fun i => ∑ a ∈ Icc 0 n, f i a)
def src (n : ℤ) : LineOp := fun f => border n (fun a => ∑ i ∈ Icc 0 n, f (i-2) a)

def deltaLine (n : ℤ) : LineOp := fun f =>
  linePair n (fun i a => f (i-2) (a-2)) - linePair n f

def crossOp (u v : LineOp) (f : Kernel4) := u (fun x a => v (f x a))

theorem delta_split {n : ℤ} (hn : 0 ≤ n) (f : ℤ → ℤ → ℝ) :
    deltaLine n f = tgt n f + src n f := by
  unfold deltaLine linePair tgt src
  rw [← translate_two hn,← translate_two hn]
  rw [sum_comm (s := Icc 0 n) (t := Icc 0 n) (f := fun i a => f (i-2) (a-2)),
    sum_comm (s := Icc 0 n) (t := Icc 0 n) (f := fun i a => f (i-2) a)]
  ring

theorem cross_split {w v : ℤ} (hw : 0 ≤ w) (hv : 0 ≤ v) (f : Kernel4) :
    crossOp (deltaLine w) (deltaLine v) f =
      crossOp (tgt w) (tgt v) f + crossOp (tgt w) (src v) f +
      crossOp (src w) (tgt v) f + crossOp (src w) (src v) f := by
  unfold crossOp
  simp only [delta_split hw,delta_split hv,tgt,src,border,sum_add_distrib]
  ring

def pull (u v : ℤ) (f : Kernel4) : Kernel4 :=
  fun x a y d => f (x-u) (a-u) (y-v) (d-v)

lemma cross_delta (j : ℕ) (f : Kernel4) :
    crossOp (deltaLine (W j)) (deltaLine (V j)) f =
      box j (pull 2 2 f) - box j (pull 2 0 f) - (box j (pull 0 2 f) - box j f) := by
  simp only [crossOp,deltaLine,box,linePair,pull,sub_zero,sum_sub_distrib]

lemma cross_horiz (j : ℕ) (f : Kernel4) :
    crossOp (deltaLine (W j)) (linePair (V j)) f = box j (pull 2 0 f) - box j f := by
  simp only [crossOp,deltaLine,box,linePair,pull,sub_zero]

lemma horiz_sub (j : ℕ) (f g : Kernel4) :
    crossOp (deltaLine (W j)) (linePair (V j)) (fun x a y d => f x a y d - g x a y d) =
      crossOp (deltaLine (W j)) (linePair (V j)) f -
        crossOp (deltaLine (W j)) (linePair (V j)) g := by
  simp only [crossOp,deltaLine,linePair,sum_sub_distrib]; ring

lemma horiz_invariant (j : ℕ) (f : ℤ → ℤ → ℝ) :
    crossOp (deltaLine (W j)) (linePair (V j)) (fun x a y d => f (x-a) (y-d)) = 0 := by
  rw [cross_horiz,sub_eq_zero]
  congr 1
  funext x a y d
  simp only [pull,sub_zero,sub_sub_sub_cancel_right]

end Separation.Square.InfiniteJumps.Grid
