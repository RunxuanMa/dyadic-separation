import Jammed.ExpandedGraftScale

/-! # Transport of the rigidity criterion through the affine map -/

noncomputable section
namespace Jammed.Plane.Refinement
open Finset

variable {S : Finset Pt} {ρ w : ℝ} {n : ℕ}

private def lifted (ρ : ℝ) (x : Pt) (hx : x ∈ S) : normalize ρ S :=
  ⟨affine ρ x,mem_image_of_mem _ hx⟩

private def induced (v : normalize ρ S → Bool → ℝ) (x : Pt) : Pt :=
  if hx : x ∈ S then (v (lifted ρ x hx) false,v (lifted ρ x hx) true) else 0

private theorem induced_val (v : normalize ρ S → Bool → ℝ) {x : Pt} (hx : x ∈ S) :
    induced v x = (v (lifted ρ x hx) false,v (lifted ρ x hx) true) := dif_pos hx

private theorem as_play (h : Scale w ρ) {v : normalize ρ S → Bool → ℝ}
    (hv : Motion (1-2*ρ) ((2*ρ)^2) (Physical.center ρ (tuple (normalize ρ S))) v) :
    PlayAt w S (induced v) := by
  constructor
  · intro x hx y hy hd
    let a := lifted ρ x hx
    let b := lifted ρ y hy
    have hn : a ≠ b := by
      intro e
      have hxy := affine_inj h.pos (show affine ρ x = affine ρ y from congrArg Subtype.val e)
      simp [dist2,hxy] at hd
    have he : DistSq (Physical.center ρ (tuple (normalize ρ S))) a b = (2*ρ)^2 := by
      rw [Physical.center_dist,dist_tuple]
      exact (dist_affine ρ x y).trans (by rw [hd,gap_affine])
    have hp := hv.pair a b hn he
    rw [rate_tuple] at hp
    apply nonneg_of_mul_nonneg_right _ (ratio_pos h.pos)
    rw [induced_val _ hx,induced_val _ hy]
    have e : dot (a.val-b.val) ((v a false,v a true) - (v b false,v b true)) =
        ratio ρ * dot (x-y) ((v a false,v a true) - (v b false,v b true)) := by
      simp only [a,b,lifted,affine,dot,Prod.fst_sub,Prod.snd_sub]
      ring
    exact e ▸ hp
  · intro x hx hx'
    rw [induced_val _ hx]
    exact hv.lo (lifted ρ x hx) false (by simp [Physical.center,tuple,lifted,affine,hx'])
  · intro x hx hx'
    rw [induced_val _ hx]
    exact hv.hi (lifted ρ x hx) false (by simp [Physical.center,tuple,lifted,affine,hx',h.side])
  · intro x hx hx'
    rw [induced_val _ hx]
    exact hv.lo (lifted ρ x hx) true (by simp [Physical.center,tuple,lifted,affine,hx'])
  · intro x hx hx'
    rw [induced_val _ hx]
    exact hv.hi (lifted ρ x hx) true (by simp [Physical.center,tuple,lifted,affine,hx',h.side])

theorem Scale.rigid (h : Scale w ρ) (hs : SoundAt w S) :
    Rigid (1-2*ρ) ((2*ρ)^2) (Physical.center ρ (tuple (normalize ρ S))) := by
  intro v hv p a
  obtain ⟨x,hx,e⟩ := mem_image.mp p.property
  have hz := hs.pin _ (as_play h hv) x hx
  rw [induced_val _ hx,show lifted ρ x hx = p from Subtype.ext e] at hz
  cases a
  · exact congrArg Prod.fst hz
  · exact congrArg Prod.snd hz

theorem Scale.jam (h : Scale w ρ) (hs : SoundAt w S) (hn : 0 < n) (hc : S.card = n) :
    Jam n ρ (normalize ρ S) := by
  have he : (normalize ρ S).card = n := (normalize_card h.pos _).trans hc
  have hp := h.feasible hs
  have hr := h.rigid hs
  haveI : Nonempty ↥(normalize ρ S) := (card_pos.mp (by omega)).to_subtype
  exact ⟨he,hp,(Physical.strictMaximum_iff hp h.pos.le h.lt).mpr hr,hr.isolated⟩

end Jammed.Plane.Refinement
