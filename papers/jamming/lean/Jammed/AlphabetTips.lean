import Jammed.AlphabetRim

/-! # Distances and oriented order on the twelve tips

Far allows at least two gaps of thirty degrees in both directions.
Ahead selects the open counterclockwise half-circle. Jump advances
sixty degrees, which is the positive contact step.
-/

noncomputable section
namespace Jammed.Plane.Alphabet
open Finset

def Far (i j : Index) : Prop :=
  (i.val+2 ≤ j.val ∧ j.val+2 ≤ i.val+12) ∨
  (j.val+2 ≤ i.val ∧ i.val+2 ≤ j.val+12)

def Ahead (i j : Index) : Prop :=
  (i.val < j.val ∧ j.val ≤ i.val+5) ∨ j.val+12 ≤ i.val+5

instance (i j : Index) : Decidable (Far i j) := by unfold Far; infer_instance
instance (i j : Index) : Decidable (Ahead i j) := by unfold Ahead; infer_instance

def jump (i : Index) : Index := ⟨(i.val+2)%12,Nat.mod_lt _ (by decide)⟩

def Spaced (U : Finset Index) : Prop := ∀ i ∈ U, ∀ j ∈ U, i ≠ j → Far i j

def Reach (U : Finset Index) : Prop := U.Nonempty ∧ ∀ i ∈ U, ∃ j ∈ U, Ahead i j

def Closed (U : Finset Index) : Prop := ∀ i ∈ U, jump i ∈ U

theorem jump_ahead (i : Index) : Ahead i (jump i) := by
  simp only [jump,Ahead]
  omega

theorem ahead_ne {i j : Index} (h : Ahead i j) : i ≠ j := by
  rintro rfl
  unfold Ahead at h
  omega

theorem jump_six : ∀ i, jump (jump (jump (jump (jump (jump i))))) = i := by decide +kernel

private theorem jump_table : ∀ i : Index,
    gap (tip i.val) (tip (jump i).val) = (8,0) ∧
    add (tip i.val) (tip (jump (jump i)).val) = tip (jump i).val := by decide +kernel

theorem jump_gap (i : Index) : dist2 (tipAt i) (tipAt (jump i)) = 8 := by
  unfold tipAt A
  rw [← ev_gap, (jump_table i).1, ev_eight]

theorem jump_sum (i : Index) : tipAt i + tipAt (jump (jump i)) = tipAt (jump i) := by
  unfold tipAt A
  rw [← point_add,(jump_table i).2]

set_option maxHeartbeats 1200000 in
private theorem pair_table : ∀ i j : Index,
    zle (8,0) (gap (tip i.val) (rim j.val)) = true ∧
    (i ≠ j → zle (1,0) (gap (tip i.val) (tip j.val)) = true) ∧
    (if Far i j then zle (8,0) (gap (tip i.val) (tip j.val))
      else zle (gap (tip i.val) (tip j.val)) (7,0)) = true ∧
    (if Ahead i j then zle (1,0) (det (tip i.val) (tip j.val))
      else zle (det (tip i.val) (tip j.val)) (0,0)) = true ∧
    (Far i j → Ahead i j → j ≠ jump i →
      zle (9,0) (gap (tip i.val) (tip j.val)) = true) := by decide +kernel

theorem tip_rim (i j : Index) : 8 ≤ dist2 (tipAt i) (rimAt j) := by
  have h := zle_sound (pair_table i j).1
  rw [ev_eight,ev_gap] at h
  exact h

theorem tip_injective : Function.Injective tipAt := by
  intro i j h
  by_contra hn
  have hle := zle_sound ((pair_table i j).2.1 hn)
  rw [ev_one,ev_gap] at hle
  change 1 ≤ dist2 (tipAt i) (tipAt j) at hle
  rw [h] at hle
  norm_num [dist2] at hle

theorem separated_iff (i j : Index) : 8 ≤ dist2 (tipAt i) (tipAt j) ↔ Far i j := by
  have ht := (pair_table i j).2.2.1
  by_cases h : Far i j
  · rw [if_pos h] at ht
    have hle := zle_sound ht
    rw [ev_eight,ev_gap] at hle
    exact ⟨fun _ => h,fun _ => hle⟩
  · rw [if_neg h] at ht
    have hle := zle_sound ht
    rw [ev_gap,show ev (7,0) = 7 by norm_num [ev]] at hle
    unfold tipAt A
    exact ⟨fun h' => by linarith only [hle,h'],fun h' => (h h').elim⟩

theorem ahead_iff (i j : Index) : 0 < cross (tipAt i) (tipAt j) ↔ Ahead i j := by
  have ht := (pair_table i j).2.2.2.1
  by_cases h : Ahead i j
  · rw [if_pos h] at ht
    have hle := zle_sound ht
    rw [ev_one,ev_det] at hle
    exact ⟨fun _ => h,fun _ => lt_of_lt_of_le zero_lt_one hle⟩
  · rw [if_neg h] at ht
    have hle := zle_sound ht
    rw [ev_det,ev_zero] at hle
    exact ⟨fun h' => (not_lt_of_ge hle h').elim,fun h' => (h h').elim⟩

theorem positive_contact {i j : Index} (hd : dist2 (tipAt i) (tipAt j) = 8)
    (hx : 0 < cross (tipAt i) (tipAt j)) : j = jump i := by
  by_contra hn
  have hle := zle_sound ((pair_table i j).2.2.2.2
    ((separated_iff i j).mp hd.ge) ((ahead_iff i j).mp hx) hn)
  rw [ev_gap,show ev (9,0) = 9 by norm_num [ev]] at hle
  unfold tipAt A at hd
  linarith only [hle,hd]

end Jammed.Plane.Alphabet
