import Jammed.ExpandedGraftPin

/-! # Physical normalization for the enlarged square

The affine change of coordinates uses an arbitrary radius ρ with
scaled side w, subject to the exact equality of wall distances.
-/

noncomputable section
namespace Jammed.Plane.Refinement
open Finset

def ratio (ρ : ℝ) := ρ * Real.sqrt 2 / 2
def affine (ρ : ℝ) (x : Pt) : Pt := (ratio ρ*x.1+ρ,ratio ρ*x.2+ρ)
def normalize (ρ : ℝ) (S : Finset Pt) : Finset Pt := S.image (affine ρ)

structure Scale (w ρ : ℝ) : Prop where
  pos : 0 < ρ
  lt : ρ < 1/2
  side : ratio ρ*w = 1-2*ρ

theorem scale_at {m : ℕ} (hm : 0 < m) (p : ℕ) :
    Scale (4*T m p) (R' m p) := by
  refine ⟨radius_pos m p,(radius_le m p).trans_lt (Plane.radius_lt hm),?_⟩
  have ht : 0 < T m p := by
    have h := H_pos
    unfold T
    positivity
  have he : 2*(Real.sqrt 2*T m p+1)*R' m p = 1 :=
    mul_one_div_cancel (by positivity)
  unfold ratio
  linear_combination he

variable {ρ w : ℝ} {S : Finset Pt}

theorem ratio_pos (hr : 0 < ρ) : 0 < ratio ρ := by unfold ratio; positivity

theorem gap_affine (ρ : ℝ) : (2*ρ)^2 = (ratio ρ)^2*8 := by
  unfold ratio
  linear_combination -2*ρ^2*sqrt2

theorem dist_affine (ρ : ℝ) (x y : Pt) :
    dist2 (affine ρ x) (affine ρ y) = (ratio ρ)^2 * dist2 x y := by
  simp only [affine,dist2]
  ring

theorem affine_inj (hr : 0 < ρ) : Function.Injective (affine ρ) := by
  intro x y h
  simp only [affine,Prod.mk.injEq,add_left_inj] at h
  exact Prod.ext (mul_left_cancel₀ (ratio_pos hr).ne' h.1) (mul_left_cancel₀ (ratio_pos hr).ne' h.2)

theorem normalize_card (hr : 0 < ρ) (S : Finset Pt) : (normalize ρ S).card = S.card :=
  card_image_of_injective _ (affine_inj hr)

theorem normalize_inj (hr : 0 < ρ) : Function.Injective (normalize ρ) := by
  intro S K h
  ext x
  have he : affine ρ x ∈ normalize ρ S ↔ affine ρ x ∈ normalize ρ K := by rw [h]
  simpa only [normalize,mem_image,(affine_inj hr).eq_iff,exists_eq_right] using he

theorem Scale.coord (h : Scale w ρ) {x : ℝ} (hx : 0 ≤ x ∧ x ≤ w) :
    ρ ≤ ratio ρ*x + ρ ∧ ratio ρ*x + ρ ≤ 1-ρ := by
  have hh := ratio_pos h.pos
  exact ⟨le_add_of_nonneg_left (mul_nonneg hh.le hx.1),
    by linarith only [mul_le_mul_of_nonneg_left hx.2 hh.le,h.side]⟩

theorem Scale.feasible (h : Scale w ρ) (hs : SoundAt w S) :
    Physical.Packing ρ (tuple (normalize ρ S)) := by
  constructor
  · intro p b
    obtain ⟨x,hx,he⟩ := mem_image.mp p.property
    cases b
    · change ρ ≤ p.val.1 ∧ p.val.1 ≤ 1-ρ
      rw [← he]
      exact h.coord (hs.box _ hx).1
    · change ρ ≤ p.val.2 ∧ p.val.2 ≤ 1-ρ
      rw [← he]
      exact h.coord (hs.box _ hx).2
  · intro p q hpq
    obtain ⟨x,hx,he⟩ := mem_image.mp p.property
    obtain ⟨y,hy,hf⟩ := mem_image.mp q.property
    have hn : x ≠ y := fun e => hpq (Subtype.ext (he.symm.trans
      ((congrArg (affine ρ) e).trans hf)))
    rw [dist_tuple,← he,← hf,dist_affine,gap_affine]
    exact mul_le_mul_of_nonneg_left (hs.sep _ hx _ hy hn) (sq_nonneg _)

end Jammed.Plane.Refinement
