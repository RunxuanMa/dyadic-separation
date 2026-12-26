import Jammed.ExpandedGraftBase
import Jammed.AlphabetClear

/-! # From a diamond of unit bars to the square cavity coordinates -/

noncomputable section
namespace Jammed.Plane.Refinement
open Finset

def rotate (x : Pt) : Pt := (2*(x.1+x.2),2*(x.1-x.2))
def turn (S : Finset Pt) : Finset Pt := S.image rotate

theorem rotate_inj : Function.Injective rotate := by
  intro x y h
  simp only [rotate,Prod.mk.injEq] at h
  exact Prod.ext (by linarith only [h]) (by linarith only [h])

theorem turn_inj : Function.Injective turn := by
  intro S U h
  ext x
  have he : rotate x ∈ turn S ↔ rotate x ∈ turn U := by rw [h]
  simpa only [turn,mem_image,rotate_inj.eq_iff,exists_eq_right] using he

theorem turn_card (S : Finset Pt) : (turn S).card = S.card :=
  card_image_of_injective _ rotate_inj

theorem rotate_add (x y : Pt) : rotate (x+y) = rotate x + rotate y := by
  ext <;> simp [rotate] <;> ring

theorem rotate_sub (x y : Pt) : rotate (x-y) = rotate x - rotate y := by
  ext <;> simp [rotate] <;> ring

theorem rotate_dot (x y : Pt) : dot x (rotate y) = dot (rotate x) y := by
  simp only [rotate,dot]
  ring

theorem rotate_dist (x y : Pt) : dist2 (rotate x) (rotate y) = 8*dist2 x y := by
  simp only [rotate,dist2]
  ring

theorem rotate_rim (i : ℕ) (hi : i < 12) :
    rotate (Angular.rimPoint ((13-i)%12)) = B i := by
  interval_cases i <;> ext <;>
    norm_num [rotate,Angular.rimPoint,Angular.halfSide,Angular.corner,H,B,rim,point,ev] <;> ring

variable {S : Finset Pt} {t : ℝ} {h : ℕ} {c : Fin h → Pt}

theorem SoundUV.turn_sep (hs : SoundUV t S) : Alphabet.Separated (turn S) := by
  intro x hx y hy hn
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
  rw [rotate_dist]
  linarith only [hs.sep p hp q hq (fun e => hn (congrArg rotate e))]

theorem SitesUV.turn_rim (hc : SitesUV S c) (i : Fin h) (j : Alphabet.Index) :
    rotate (c i) + Alphabet.rimAt j ∈ turn S := by
  rw [Alphabet.rimAt,← rotate_rim _ j.isLt,← rotate_add]
  exact mem_image_of_mem _ (hc.rim i _ (Nat.mod_lt _ (by decide)))

/-- Separation from the complete rim turns the required radial bound
into the stronger clearance hypothesis for all nonrim neighbors. -/
theorem SitesUV.turn_sites (hc : SitesUV S c) (hs : SoundUV t S) :
    Alphabet.Sites (turn S) (rotate ∘ c) := by
  refine ⟨hs.turn_sep,hc.turn_rim,?_,?_⟩
  · intro i p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    simp only [Function.comp_apply]
    by_cases hh : ∃ j, rotate (c i) + Alphabet.rimAt j = rotate q
    · exact .inl hh
    right
    let x := rotate q - rotate (c i)
    have he : rotate (c i) + x = rotate q := add_sub_cancel _ _
    have hx : dist2 (rotate (c i)) (rotate q) = dot x x := by
      conv => lhs; rhs; rw [← he]
      rw [dist_comm,← Alphabet.dist_zero]
      simpa only [add_zero] using dist_translate (rotate (c i)) x 0
    have h8 : 8 < dot x x := by
      rw [← hx,rotate_dist]
      have hl := hc.clear i q hq
      unfold H at hl
      linarith only [hl,r_pos]
    have hr (j : Alphabet.Index) : 8 ≤ dist2 x (Alphabet.rimAt j) := by
      rw [← dist_translate (rotate (c i)),he]
      exact hs.turn_sep _ hp _ (hc.turn_rim i j) (fun e => hh ⟨j,e.symm⟩)
    have ht (j : Alphabet.Index) : Alphabet.tipAt j ≠ x := by
      intro h
      rw [← h,Alphabet.tip_norm] at h8
      exact lt_irrefl _ h8
    have hg := Alphabet.outer_gap h8.le ht hr
    unfold Alphabet.T at hg
    rw [hx]
    linarith only [hg,r_pos]
  · intro i j hn
    rw [Function.comp_apply,Function.comp_apply,rotate_dist]
    have hl := hc.apart i j hn
    have hH : 3 < H := by unfold H; linarith only [r_lo]
    linarith only [hl,pow_lt_pow_left₀ hH (by norm_num : (0:ℝ) ≤ 3) (by decide : 2 ≠ 0)]

end Jammed.Plane.Refinement
