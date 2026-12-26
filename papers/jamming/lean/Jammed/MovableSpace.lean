import Jammed.Strict

/-! # Independent open disks in physical coordinates
-/

noncomputable section
namespace Jammed.Plane.Movable
open Finset Filter Jammed.Population

variable {t : ℕ} {X : Finset Pt} {z y : Fin t → Pt} {ρ : ℝ}

/-- Each free centre can be chosen anywhere in its open disk of radius ρ.
There is no constraint relating different choices. -/
def Within (ρ : ℝ) (z y : Fin t → Pt) : Prop :=
  ∀ i, dist2 (y i) (z i) < ρ^2

def joined (X : Finset Pt) (y : Fin t → Pt) : Finset Pt := X ∪ univ.image y

/-- Clearance at the centres of the allowed open disks. -/
structure Reserve (ρ : ℝ) (X : Finset Pt) (z : Fin t → Pt) : Prop where
  walls : ∀ i, (2*ρ ≤ (z i).1 ∧ (z i).1 ≤ 1-2*ρ) ∧
    (2*ρ ≤ (z i).2 ∧ (z i).2 ≤ 1-2*ρ)
  core : ∀ i, ∀ x ∈ X, 10*ρ^2 ≤ dist2 (z i) x
  apart : ∀ i j, i ≠ j → 36*ρ^2 ≤ dist2 (z i) (z j)

/-- The moving disks have no contacts with a wall, a core disk, or each other. -/
structure Clear (ρ : ℝ) (X : Finset Pt) (y : Fin t → Pt) : Prop where
  walls : ∀ i, (ρ < (y i).1 ∧ (y i).1 < 1-ρ) ∧
    (ρ < (y i).2 ∧ (y i).2 < 1-ρ)
  core : ∀ i, ∀ x ∈ X, (2*ρ)^2 < dist2 (y i) x
  apart : ∀ i j, i ≠ j → (2*ρ)^2 < dist2 (y i) (y j)

theorem two_steps (a b c : Pt) : dist2 a c ≤ 2*(dist2 a b + dist2 b c) := by
  unfold dist2
  linear_combination sq_nonneg (a.1-2*b.1+c.1) + sq_nonneg (a.2-2*b.2+c.2)

theorem within_self (hr : 0 < ρ) (z : Fin t → Pt) : Within ρ z z := by
  intro i
  simpa only [dist2, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] using sq_pos_of_pos hr

private theorem coord {a b : ℝ} (hr : 0 < ρ) (hb : 2*ρ ≤ b ∧ b ≤ 1-2*ρ)
    (hd : (a-b)^2 < ρ^2) : ρ < a ∧ a < 1-ρ := by
  have hs := abs_lt.mp (sq_lt_sq.mp hd |>.trans_eq (abs_of_pos hr))
  constructor <;> linarith only [hs, hb]

theorem Reserve.clear (hz : Reserve ρ X z) (hr : 0 < ρ) (hy : Within ρ z y) :
    Clear ρ X y := by
  constructor
  · intro i
    have hd := hy i
    unfold dist2 at hd
    exact ⟨coord hr (hz.walls i).1 (by linarith only [hd,sq_nonneg ((y i).2-(z i).2)]),
      coord hr (hz.walls i).2 (by linarith only [hd,sq_nonneg ((y i).1-(z i).1)])⟩
  · intro i x hx
    have hd := two_steps (z i) (y i) x
    rw [dist_comm (z i) (y i)] at hd
    linarith only [hd,hy i,hz.core i x hx]
  · intro i j hij
    have ha := two_steps (z i) (y i) (z j)
    rw [dist_comm (z i) (y i)] at ha
    linarith only [ha,two_steps (y i) (y j) (z j),hy i,hy j,hz.apart i j hij,sq_nonneg ρ]

theorem mem_joined {p : Pt} : p ∈ joined X y ↔ p ∈ X ∨ ∃ i, y i = p := by
  simp [joined]

theorem Clear.injective (h : Clear ρ X y) : Function.Injective y := by
  intro i j he
  by_contra hn
  have h' := h.apart i j hn
  rw [he] at h'
  norm_num [dist2] at h'
  exact (not_lt_of_ge (sq_nonneg _)) h'

theorem Clear.outside (h : Clear ρ X y) (i : Fin t) : y i ∉ X := by
  intro hi
  have h' := h.core i _ hi
  norm_num [dist2] at h'
  exact (not_lt_of_ge (sq_nonneg _)) h'

theorem Clear.disjoint (h : Clear ρ X y) : Disjoint X (univ.image y) := by
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨i,_,rfl⟩ := mem_image.mp hq
  exact h.outside i hp

theorem Clear.card (h : Clear ρ X y) : (joined X y).card = X.card + t := by
  rw [joined, card_union_of_disjoint h.disjoint, card_image_of_injective _ h.injective, card_fin]

theorem Clear.packing (h : Clear ρ X y) (hp : Physical.Packing ρ (tuple X)) :
    Physical.Packing ρ (tuple (joined X y)) := by
  constructor
  · intro i a
    rcases mem_joined.mp i.property with hi|⟨k,hk⟩
    · exact hp.walls ⟨i.val,hi⟩ a
    · have hw := h.walls k
      rw [hk] at hw
      cases a
      · exact ⟨hw.1.1.le,hw.1.2.le⟩
      · exact ⟨hw.2.1.le,hw.2.2.le⟩
  · intro i j hij
    rw [dist_tuple]
    rcases mem_joined.mp i.property with hi|⟨k,hk⟩ <;>
      rcases mem_joined.mp j.property with hj|⟨l,hl⟩
    · have he := hp.pairs ⟨i.val,hi⟩ ⟨j.val,hj⟩ (fun e => hij (Subtype.ext (congrArg (fun p : X => p.val) e)))
      rwa [dist_tuple] at he
    · rw [dist_comm,← hl]
      exact (h.core _ _ hi).le
    · rw [← hk]
      exact (h.core _ _ hj).le
    · rw [← hk,← hl]
      exact (h.apart _ _ (by rintro rfl; exact hij (Subtype.ext (hk.symm.trans hl)))).le

end Jammed.Plane.Movable
