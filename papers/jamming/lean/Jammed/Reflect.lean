import Jammed.ReflectContact
import Jammed.ReflectField

/-! # Reflection lemma for a fixed square

The symmetry assumption concerns only the set of sites. Neither a
labelling nor an a priori extension of the velocity is required.
-/

noncomputable section
namespace Jammed.Plane.Reflect
open Refinement Scalar

variable {t : ℝ} {S : Pt → Prop} {K : Finset Pt} {V : Pt → Pt} {x y : Pt}

theorem field_strut (ht : 0 < t) (hs : Symmetric t S) (hk : Cut t S K)
    (hb : Boundary t K) (hv : PlayUV t K V)
    (hx : S x) (hy : S y) (hd : dot (y-x) (y-x) = 1) :
    0 ≤ dot (y-x) (field t V y - field t V x) := by
  have px := hk.image ht hs hx
  have py := hk.image ht hs hy
  have gaps (z : Pt) (hz : inward t z ∈ K) :
      Gap t (fold t (X z)) ∧ Gap t (fold t (Y z)) := by
    rw [← X_inward, ← Y_inward]
    exact ⟨hb.gapX _ hz, hb.gapY _ hz⟩
  obtain ⟨h₁,h₂⟩ := gaps x px
  obtain ⟨h₃,h₄⟩ := gaps y py
  obtain ⟨hx',hy'⟩ := axes_close hd
  obtain ⟨ax,vx⟩ := contact ht h₁ h₃ hx' (X (V (inward t x))) (X (V (inward t y)))
  obtain ⟨ay,vy⟩ := contact ht h₂ h₄ hy' (Y (V (inward t x))) (Y (V (inward t y)))
  have unit : dist2 (inward t x) (inward t y) = 1 := by
    have h := axes_dist (inward t x) (inward t y)
    rw [X_inward, X_inward, Y_inward, Y_inward, ax, ay] at h
    have he := axes_dot x y x y
    rw [hd] at he
    linarith only [h,he]
  have hp := (clip_strut (fun z hz => ((hk z).mp hz).2) hv px py unit).1
  have e := axes_dot x y (field t V x) (field t V y)
  have f := axes_dot (inward t x) (inward t y) (clip t V (inward t x)) (clip t V (inward t y))
  rw [X_field, X_field, Y_field, Y_field, vx, vy] at e
  simp only [X_clip, Y_clip, X_inward, Y_inward] at f
  linarith only [e,f,hp]

/-- The periodic extension is obtained by folding each wall coordinate
and transporting the projected velocity with its local reflection signs. -/
theorem lift (ht : 0 < t) (hs : Symmetric t S) (hk : Cut t S K)
    (hb : Boundary t K) (hv : PlayUV t K V) : ∃ W, Extension t S K V W := by
  refine ⟨field t V, field_periodX ht V, field_periodY ht V,
    fun _ _ hx hy hd => field_strut ht hs hk hb hv hx hy hd,
    field_positive ht V, field_negative ht V, ?_⟩
  intro hz
  apply clip_fixed (fun z h => ((hk z).mp h).2) hb hv
  intro z h
  obtain ⟨hs',he⟩ := (hk z).mp h
  rw [← field_cut ht V he]
  exact hz hs'

end Jammed.Plane.Reflect
