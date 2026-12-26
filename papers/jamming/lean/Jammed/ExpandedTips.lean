import Jammed.ExpandedSheet
import Mathlib.Data.Finset.Card

/-! # The seven offsets and the action of wall reflections -/

noncomputable section
namespace Jammed.Plane.Expanded
open Angular Finset

/-- Index 12 is the hub, encoded by the default value of tipPoint. -/
def tags (b : Bool) : Finset ℕ :=
  insert 12 ((range 12).filter (fun k => k%2 = b.toNat))

theorem mem_tags {b : Bool} {k : ℕ} :
    k ∈ tags b ↔ k = 12 ∨ (k < 12 ∧ k%2 = b.toNat) := by simp [tags]

theorem tag_size (b : Bool) : (tags b).card = 7 := by cases b <;> decide

theorem tag_bound {k : ℕ} {b : Bool} (hk : k ∈ tags b) : k ≤ 12 := by
  rw [mem_tags] at hk
  omega

private def code : ℕ → ZP
  | 0 => ((0,1),(1,0))
  | 1 => ((1,0),(0,1))
  | 2 => ((0,0),(2,0))
  | 3 => ((-1,0),(0,1))
  | 4 => ((0,-1),(1,0))
  | 5 => ((-2,0),(0,0))
  | 6 => ((0,-1),(-1,0))
  | 7 => ((-1,0),(0,-1))
  | 8 => ((0,0),(-2,0))
  | 9 => ((1,0),(0,-1))
  | 10 => ((0,1),(-1,0))
  | 11 => ((2,0),(0,0))
  | _ => ((0,0),(0,0))

private theorem twice {k : ℕ} (h : k ≤ 12) :
    point (code k) = tipPoint k + tipPoint k := by
  interval_cases k <;> apply Prod.ext <;> norm_num [code,tipPoint,point,ev]

private theorem table : ∀ i j : Fin 13,
    (i ≠ j → zle (1,0) (gap (code i) (code j)) = true) ∧
    (i ≠ j → (i.val = 12 ∨ j.val = 12 ∨ i.val%2 = j.val%2) →
     zle (4,0) (gap (code i) (code j)) = true) := by decide +kernel

private theorem four {i j : ℕ} (hi : i ≤ 12) (hj : j ≤ 12) :
    ev (gap (code i) (code j)) = 4 * dist2 (tipPoint i) (tipPoint j) := by
  rw [ev_gap,twice hi,twice hj]
  simp only [dist2,Prod.fst_add,Prod.snd_add]
  ring

theorem tip_inj {i j : ℕ} (hi : i ≤ 12) (hj : j ≤ 12)
    (he : tipPoint i = tipPoint j) : i = j := by
  by_contra hn
  have a := (table ⟨i,by omega⟩ ⟨j,by omega⟩).1 (by intro h; exact hn (congrArg Fin.val h))
  have q : ev (1,0) ≤ ev (gap (code i) (code j)) := zle_sound a
  rw [ev_one,four hi hj,he] at q
  norm_num [dist2] at q

theorem tip_sep {i j : ℕ} {b : Bool} (hi : i ∈ tags b) (hj : j ∈ tags b) (hn : i ≠ j) :
    1 ≤ dist2 (tipPoint i) (tipPoint j) := by
  have a := tag_bound hi
  have c := tag_bound hj
  have t := (table ⟨i,by omega⟩ ⟨j,by omega⟩).2 (by intro h; exact hn (congrArg Fin.val h))
  rw [mem_tags] at hi hj
  have q : ev (4,0) ≤ ev (gap (code i) (code j)) :=
    zle_sound (t (by dsimp; omega))
  rw [four a c] at q
  norm_num [ev] at q
  linarith only [q]

theorem offsets {k : ℕ} (hk : k ≤ 12) :
    |(tipPoint k).1| ≤ 1 ∧ |(tipPoint k).2| ≤ 1 ∧
      ((|(tipPoint k).1| ≤ 1 ∧ |(tipPoint k).2| ≤ 0) ∨
       (|(tipPoint k).1| ≤ 0 ∧ |(tipPoint k).2| ≤ 1) ∨
       (|(tipPoint k).1| ≤ r/2 ∧ |(tipPoint k).2| ≤ 1/2) ∨
       (|(tipPoint k).1| ≤ 1/2 ∧ |(tipPoint k).2| ≤ r/2)) := by
  have hr : r/2 ≤ 1 := by linarith only [r_hi]
  have hp : 0 ≤ r/2 := by linarith only [r_pos]
  interval_cases k <;> norm_num [tipPoint,abs_of_pos r_pos,abs_of_neg (neg_neg_of_pos r_pos),
    abs_div,hr,hp,r_pos.le,r_hi.le]

theorem swapped {b : Bool} {k : ℕ} (hk : k ∈ tags b) :
    ∃ j ∈ tags (!b), (tipPoint k).swap = tipPoint j := by
  rcases mem_tags.mp hk with rfl|⟨hi,he⟩
  · exact ⟨12,mem_tags.mpr (.inl rfl),rfl⟩
  refine ⟨(13-k)%12,mem_tags.mpr (.inr ⟨by omega,?_⟩),?_⟩
  · cases b <;> simp [Bool.toNat] at he ⊢ <;> omega
  · interval_cases k <;> norm_num [tipPoint]

theorem opposed {b : Bool} {k : ℕ} (hk : k ∈ tags b) :
    ∃ j ∈ tags b, -tipPoint k = tipPoint j := by
  rcases mem_tags.mp hk with rfl|⟨hi,he⟩
  · exact ⟨12,mem_tags.mpr (.inl rfl),by simp [tipPoint]⟩
  refine ⟨(k+6)%12,mem_tags.mpr (.inr ⟨by omega,by omega⟩),?_⟩
  interval_cases k <;> apply Prod.ext <;> norm_num [tipPoint,neg_div]

end Jammed.Plane.Expanded
