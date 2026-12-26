import Jammed.AlphabetTips

/-! # Positive spanning at the hub

The twelve directions need neither angles nor a convex hull library.
If all tips are in a closed half-plane, a tip with minimal transverse
projection cannot have a successor in its open positive half-circle.
-/

noncomputable section
namespace Jammed.Plane.Alphabet
open Finset

def Span (U : Finset Index) : Prop :=
  ∀ u : Pt, (∀ i ∈ U, dot (tipAt i) u ≤ 0) → u = 0

theorem span_reach {U : Finset Index} (hs : Span U) : Reach U := by
  constructor
  · by_contra h
    have he := hs (1,0) (fun i hi => (h ⟨i,hi⟩).elim)
    norm_num at he
  · intro i _
    by_contra! h
    have he : J (tipAt i) = 0 := by
      apply hs
      intro j hj
      rw [show dot (tipAt j) (J (tipAt i)) = cross (tipAt i) (tipAt j)
        by simp [J,dot,cross]; ring]
      exact le_of_not_gt fun hpos => h j hj ((ahead_iff i j).mp hpos)
    apply tip_ne i
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    simp only [J,Prod.fst_zero,Prod.snd_zero,neg_eq_zero] at h₁ h₂
    exact Prod.ext h₂ h₁

private theorem transverse (u x y : Pt) :
    (dot x x + dot x y)*cross u y - (dot y y + dot x y)*cross u x =
      cross x y * (dot x u + dot y u) := by
  unfold dot cross
  ring

theorem reach_span {U : Finset Index} (hr : Reach U) : Span U := by
  intro u hu
  obtain ⟨i,hi,hmin⟩ := exists_min_image U (fun j => cross u (tipAt j)) hr.1
  obtain ⟨j,hj,hij⟩ := hr.2 i hi
  have hc := (ahead_iff i j).mpr hij
  have hb : 0 ≤ 8 + dot (tipAt i) (tipAt j) := by
    have h := norm_nonneg (tipAt i + tipAt j)
    rw [show dot (tipAt i + tipAt j) (tipAt i + tipAt j) =
        dot (tipAt i) (tipAt i) + dot (tipAt j) (tipAt j) + 2*dot (tipAt i) (tipAt j)
        by simp [dot]; ring,tip_norm,tip_norm] at h
    linarith only [h]
  have he := transverse u (tipAt i) (tipAt j)
  rw [tip_norm,tip_norm,← mul_sub] at he
  have hl := mul_nonneg hb (sub_nonneg.mpr (hmin _ hj))
  rw [he] at hl
  have hpair := nonneg_of_mul_nonneg_right hl hc
  exact pin hc.ne' (by linarith only [hpair,hu _ hj,hu _ hi])
    (by linarith only [hpair,hu _ hj,hu _ hi])

theorem span_iff (U : Finset Index) : Span U ↔ Reach U := ⟨span_reach,reach_span⟩

/-- The two fixed outer struts give an inward velocity inequality with
equality only at zero. Neither a hub nor other tips are needed. -/
theorem radial {S : Finset Pt} {v : Velocity} (hc : Contact (total S) v)
    (hf : ∀ i, v (rimAt i) = 0) {i : Index} (hi : tipAt i ∈ S) :
    dot (tipAt i) (v (tipAt i)) ≤ 0 ∧
    (0 ≤ dot (tipAt i) (v (tipAt i)) → v (tipAt i) = 0) := by
  obtain ⟨_,h₁,h₂,h₃,h₄⟩ := tip_geometry i.isLt
  have h (j : Index) (hd : dist2 (rimAt j) (tipAt i) = 8) :
      dot (rimAt j-tipAt i) (v (tipAt i)) ≤ 0 := by
    have hp := hc _ (mem_union_right _ (shell_mem j)) _ (mem_union_left _ hi) hd
    rw [hf j] at hp
    simp only [dot,Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero] at hp ⊢
    linarith only [hp]
  exact outward h₃ h₄ (h i h₁) (h (after i) h₂)

end Jammed.Plane.Alphabet
