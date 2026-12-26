import Jammed.ExpandedGraftRotate

/-! # Rigidity after independent insertion, for an arbitrary square side -/

noncomputable section
namespace Jammed.Plane.Refinement
open Finset Jammed.Population

structure PlayAt (w : ℝ) (S : Finset Pt) (v : Velocity) : Prop where
  strut : Contact S v
  loX : ∀ x ∈ S, x.1 = 0 → 0 ≤ (v x).1
  hiX : ∀ x ∈ S, x.1 = w → (v x).1 ≤ 0
  loY : ∀ x ∈ S, x.2 = 0 → 0 ≤ (v x).2
  hiY : ∀ x ∈ S, x.2 = w → (v x).2 ≤ 0

structure SoundAt (w : ℝ) (S : Finset Pt) : Prop where
  box : Alphabet.Boxed w S
  sep : Alphabet.Separated S
  pin : ∀ v, PlayAt w S v → ∀ x ∈ S, v x = 0

variable {S : Finset Pt} {t w : ℝ} {h : ℕ} {c : Fin h → Pt} {v : Velocity}

private theorem sum_rotate (p : Pt) : (rotate p).1+(rotate p).2 = 4*p.1 := by
  unfold rotate
  dsimp
  ring

private theorem diff_rotate (p : Pt) : (rotate p).1-(rotate p).2 = 4*p.2 := by
  unfold rotate
  dsimp
  ring

theorem PlayAt.as_uv (hv : PlayAt (4*t) (turn S) v) :
    PlayUV t S (fun p => rotate (v (rotate p))) := by
  have hm (x) (hx : x ∈ S) : rotate x ∈ turn S := mem_image_of_mem _ hx
  constructor
  · intro x hx y hy he
    rw [← rotate_sub,rotate_dot,rotate_sub]
    exact hv.strut _ (hm y hy) _ (hm x hx)
      (by rw [rotate_dist,dist_comm,he,mul_one])
  · intro x hx he
    rw [sum_rotate]
    exact mul_nonneg (by norm_num) (hv.loX _ (hm x hx) (by simp [rotate,he]))
  · intro x hx he
    rw [sum_rotate]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (hv.hiX _ (hm x hx) (by simp [rotate,he]; ring))
  · intro x hx he
    rw [diff_rotate]
    exact mul_nonneg (by norm_num) (hv.loY _ (hm x hx) (by simp [rotate,he]))
  · intro x hx he
    rw [diff_rotate]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (hv.hiY _ (hm x hx) (by simp [rotate,he]; ring))

theorem SoundUV.turn_sound (hs : SoundUV t S) : SoundAt (4*t) (turn S) := by
  refine ⟨?_,hs.turn_sep,?_⟩
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    have hh := hs.box _ hx
    unfold BoxUV at hh
    simp only [rotate]
    constructor <;> constructor <;> linarith only [hh]
  · intro v hv p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact rotate_inj ((hs.pin _ hv.as_uv _ hx).trans (show (0:Pt) = rotate 0 by
      ext <;> simp [rotate]))

theorem SoundAt.graft (hs : SoundAt w S) (hc : Alphabet.Sites S c)
    (f : Fin h → Gaps.Filling) : SoundAt w (Alphabet.graft S c f) := by
  refine ⟨hc.graft_box hs.box f,hc.graft_sep f,?_⟩
  intro v hv
  have hi : S ⊆ Alphabet.graft S c f := subset_union_left
  have hsub : PlayAt w S v := ⟨fun x hx y hy => hv.strut x (hi hx) y (hi hy),
    fun x hx => hv.loX x (hi hx),fun x hx => hv.hiX x (hi hx),
    fun x hx => hv.loY x (hi hx),fun x hx => hv.hiY x (hi hx)⟩
  have hz := hs.pin v hsub
  intro p hp
  rcases Alphabet.mem_graft.mp hp with hp | ⟨i,hi'⟩
  · exact hz _ hp
  · have hr : Cage (Alphabet.graft S c f) v (c i) :=
      fun j hj => ⟨hi (hc.rim i ⟨j,hj⟩),hz _ (hc.rim i ⟨j,hj⟩)⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi'
    exact Alphabet.lock_letter (f i) hv.strut hr
      (fun y hy => Alphabet.mem_graft.mpr (.inr ⟨i,mem_image_of_mem _ hy⟩)) x hx

end Jammed.Plane.Refinement
