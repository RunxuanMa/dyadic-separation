import Jammed.Tile
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Equilibrium certificates for finite strut frameworks -/

namespace Jammed.Plane
open Finset

abbrev Edge := ℕ × ℕ × Z
abbrev Field := ℕ → Pt

def ends (e : Edge) := sub (xy e.1) (xy e.2.1)
def isGood (N : ℕ) (e : Edge) : Bool :=
  decide (e.1 < N ∧ e.2.1 < N) && gap (xy e.1) (xy e.2.1) == ((8,0) : Z) &&
    zle (1,0) e.2.2

def impulse (i : ℕ) (p : ZP) (k : ℕ) : ZP := if k = i then p else ((0,0),(0,0))

def resultant (E : List Edge) (k : ℕ) : ZP :=
  E.foldr (fun e acc =>
    let g := sm e.2.2 (ends e)
    add (sub (impulse e.1 g k) (impulse e.2.1 g k)) acc) ((0,0),(0,0))

def ex : ZP := ((24,12),(0,0))
def ey : ZP := ((0,0),(24,12))
def sides (k : ℕ) : ZP :=
  add (sub (add (impulse 8 ex k) (impulse 10 ex k)) (add (impulse 0 ex k) (impulse 18 ex k)))
    (sub (add (impulse 15 ey k) (impulse 13 ey k)) (add (impulse 3 ey k) (impulse 5 ey k)))

noncomputable section

def rate (v : Field) (i j : ℕ) : ℝ := dot (P i - P j) (v i - v j)
def Bar (E : List Edge) (v : Field) : Prop := ∀ e ∈ E, rate v e.1 e.2.1 = 0
def Strut (N : ℕ) (v : Field) : Prop :=
  ∀ i < N, ∀ j < N, dist2 (P i) (P j) = 8 → 0 ≤ rate v i j

def flux (v : Field) : ℝ :=
  ((v 8).1 + (v 10).1 - ((v 0).1 + (v 18).1)) +
    ((v 15).2 + (v 13).2 - ((v 3).2 + (v 5).2))

def work (v : Field) (g : ℕ → ZP) := ∑ k ∈ range 27, dot (point (g k)) (v k)
def payment (v : Field) (e : Edge) := ev e.2.2 * rate v e.1 e.2.1

theorem work_add (v : Field) (g h : ℕ → ZP) :
    work v (fun k => add (g k) (h k)) = work v g + work v h := by
  unfold work
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by simp [dot, add_mul]; ring

theorem work_sub (v : Field) (g h : ℕ → ZP) :
    work v (fun k => sub (g k) (h k)) = work v g - work v h := by
  unfold work
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by simp [dot, sub_mul]; ring

theorem work_point (v : Field) (p : ZP) {i : ℕ} (hi : i < 27) :
    work v (impulse i p) = dot (point p) (v i) := by
  unfold work
  rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
  · simp [impulse]
  · intro j _ hj
    simp [impulse, hj, point, dot]

theorem work_sides (v : Field) : work v sides = 12 * H * flux v := by
  unfold sides
  simp only [work_add, work_sub, work_point v _ (show 8 < 27 by decide),
    work_point v _ (show 10 < 27 by decide), work_point v _ (show 0 < 27 by decide),
    work_point v _ (show 18 < 27 by decide), work_point v _ (show 15 < 27 by decide),
    work_point v _ (show 13 < 27 by decide), work_point v _ (show 3 < 27 by decide),
    work_point v _ (show 5 < 27 by decide)]
  norm_num [point, ex, ey, ev, H, flux, dot]
  ring

theorem good_sound {N : ℕ} {e : Edge} (h : isGood N e = true) :
    e.1 < N ∧ e.2.1 < N ∧ dist2 (P e.1) (P e.2.1) = 8 ∧ 0 < ev e.2.2 := by
  simp only [isGood, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hp := zle_sound h.2
  rw [ev_one] at hp
  have hd := congrArg ev h.1.2
  rw [ev_gap, ev_eight] at hd
  exact ⟨h.1.1.1,h.1.1.2,hd,by linarith⟩

theorem work_total {N : ℕ} (hN : N ≤ 27) (v : Field) {E : List Edge}
    (hg : E.all (isGood N) = true) : work v (resultant E) = (E.map (payment v)).sum := by
  induction E with
  | nil => simp [work, resultant, point, dot]
  | cons e E ih =>
    rw [List.all_cons, Bool.and_eq_true] at hg
    obtain ⟨hi,hj,_⟩ := good_sound hg.1
    have hres : resultant (e::E) = (fun k =>
        add (sub (impulse e.1 (sm e.2.2 (ends e)) k)
          (impulse e.2.1 (sm e.2.2 (ends e)) k)) (resultant E k)) := rfl
    rw [hres, work_add, work_sub, work_point _ _ (lt_of_lt_of_le hi hN),
      work_point _ _ (lt_of_lt_of_le hj hN), ih hg.2, List.map_cons, List.sum_cons]
    congr 1
    simp [point, ends, sm, payment, dot, P, rate, sub]
    ring

theorem pay_nonneg {N : ℕ} {E : List Edge} {v : Field}
    (hg : E.all (isGood N) = true) (hv : Strut N v) :
    0 ≤ (E.map (payment v)).sum ∧ ((E.map (payment v)).sum = 0 → Bar E v) := by
  induction E with
  | nil => simp [Bar]
  | cons e E ih =>
    rw [List.all_cons, Bool.and_eq_true] at hg
    obtain ⟨hi,hj,hd,hw⟩ := good_sound hg.1
    have hp : 0 ≤ payment v e := mul_nonneg hw.le (hv _ hi _ hj hd)
    obtain ⟨ht,hq⟩ := ih hg.2
    rw [List.map_cons, List.sum_cons]
    refine ⟨add_nonneg hp ht,fun h a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact (mul_eq_zero.mp (show payment v a = 0 by linarith)).resolve_left hw.ne'
    · exact hq (by linarith) _ ha

theorem equilibrium {N : ℕ} (hN : N ≤ 27) {E : List Edge}
    (hg : E.all (isGood N) = true)
    (hb : (List.range 27).all (fun k => resultant E k == sides k) = true)
    {v : Field} (hv : Strut N v) : 0 ≤ flux v ∧ (flux v = 0 → Bar E v) := by
  have he : work v (resultant E) = work v sides := by
    refine sum_congr rfl fun i hi => ?_
    rw [eq_of_beq (List.all_eq_true.mp hb i (List.mem_range.mpr (mem_range.mp hi)))]
  rw [work_total hN v hg, work_sides] at he
  obtain ⟨hp,hb'⟩ := pay_nonneg hg hv
  constructor
  · exact nonneg_of_mul_nonneg_right (he ▸ hp : 0 ≤ 12 * H * flux v)
      (mul_pos (by norm_num) H_pos)
  · intro hz
    apply hb'
    rw [he, hz, mul_zero]

end
end Jammed.Plane
