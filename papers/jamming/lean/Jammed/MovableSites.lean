import Jammed.MovableMaximum
import Jammed.ExpandedGraft

/-! # Free hubs in empty dodecagons
-/

noncomputable section
namespace Jammed.Plane.Movable
open Finset Filter Jammed.Population

open Refinement

variable {a b h t : ℕ} {w ρ : ℝ} {K : Finset Pt} {c : Fin h → Pt}

/-- Reserve t empty sockets, place t hollow sixes in place of t wheels,
and keep the other b-t wheels. The t removed hubs restore the requested
population when placed at the distinguished empty sockets. -/
theorem letters (ht : t ≤ b) (hs : a+b+t ≤ h) :
    ∃ f : Fin h → Gaps.Filling, ∃ e : Fin t → Fin h, Function.Injective e ∧
      (∀ i, Gaps.weight (f (e i)) = 0) ∧
      (∑ i, Gaps.weight (f i)) + t = 4*a+7*b := by
  obtain ⟨p⟩ : Nonempty (Gaps.Pattern 2) := Fintype.card_pos_iff.mp
    (by rw [Gaps.card_three]; decide)
  obtain ⟨q⟩ : Nonempty (Gaps.Pattern 5) := Fintype.card_pos_iff.mp
    (by rw [Gaps.card_six]; decide)
  let z := h-(a+b+t)
  let w₀ : Gaps.Filling := .inl ()
  let w₄ : Gaps.Filling := .inr (.inl p)
  let w₆ : Gaps.Filling := .inr (.inr (.inr (.inr (.inl q))))
  let w₇ : Gaps.Filling := .inr (.inr (.inr (.inr (.inr q))))
  rw [show h = t+(a+((b-t)+(t+z))) by unfold z; omega]
  let f : Fin (t+(a+((b-t)+(t+z)))) → Gaps.Filling :=
    Fin.append (fun _ : Fin t => w₀) (Fin.append (fun _ : Fin a => w₄)
      (Fin.append (fun _ : Fin (b-t) => w₇)
        (Fin.append (fun _ : Fin t => w₆) (fun _ : Fin z => w₀))))
  refine ⟨f,Fin.castAdd _,?_,?_,?_⟩
  · intro i j he
    exact Fin.ext (congrArg (fun u : Fin (t+(a+((b-t)+(t+z)))) => u.val) he)
  · intro i
    simp only [f, Fin.append_left, w₀, Gaps.weight]
  · simp only [f,Fin.sum_univ_add,Fin.append_left,Fin.append_right,w₀,w₄,w₆,w₇,
      Gaps.weight, sum_const, card_fin, smul_eq_mul]
    omega

private theorem clear_core (hc : Alphabet.Sites K c) {i : Fin h}
    {f : Fin h → Gaps.Filling} (hi : Gaps.weight (f i) = 0) {x : Pt}
    (hx : x ∈ Alphabet.graft K c f) : 20 ≤ dist2 (c i) x := by
  rcases Alphabet.mem_graft.mp hx with hK|⟨j,hj⟩
  · rcases hc.clear i x hK with ⟨a,rfl⟩|ht
    · have he := dist_translate (c i) (Alphabet.rimAt a) 0
      rw [add_zero,Alphabet.dist_zero,Alphabet.rim_norm,dist_comm] at he
      rw [he]
      unfold Alphabet.T
      linarith only [r_lo]
    · linarith only [ht]
  · have hne : i ≠ j := by
      rintro rfl
      have he : Alphabet.realize (f i) = ∅ :=
        card_eq_zero.mp ((Alphabet.realize_card _).trans hi)
      simp [Alphabet.blockAt,he] at hj
    have h' := Alphabet.block_near hj
    rw [dist_comm] at h'
    linarith only [hc.apart i j hne,h',two_steps (c i) x (c j)]

private theorem room_coord (sc : Scale w ρ) {x : ℝ} (ha : 2 ≤ x) (hb : x+2 ≤ w) :
    2*ρ ≤ ratio ρ*x+ρ ∧ ratio ρ*x+ρ ≤ 1-2*ρ := by
  have hq : 1 ≤ Real.sqrt 2 := by nlinarith only [sqrt2,sqrt2_pos]
  have he : ρ ≤ 2*ratio ρ := by
    unfold ratio
    linarith only [mul_le_mul_of_nonneg_left hq sc.pos.le]
  have hr := (ratio_pos sc.pos).le
  exact ⟨by linarith only [he,mul_le_mul_of_nonneg_left ha hr],
    by linarith only [he,mul_le_mul_of_nonneg_left hb hr,sc.side]⟩

private theorem walls (sc : Scale w ρ) (hs : SoundAt w K)
    (hc : Alphabet.Sites K c) (i : Fin h) :
    (2*ρ ≤ (affine ρ (c i)).1 ∧ (affine ρ (c i)).1 ≤ 1-2*ρ) ∧
    (2*ρ ≤ (affine ρ (c i)).2 ∧ (affine ρ (c i)).2 ≤ 1-2*ρ) := by
  have h₀ := (hs.box _ (hc.rim i 0)).1.2
  have h₃ := (hs.box _ (hc.rim i 3)).2.2
  have h₆ := (hs.box _ (hc.rim i 6)).1.1
  have h₉ := (hs.box _ (hc.rim i 9)).2.1
  norm_num [Alphabet.rimAt,B,Jammed.Plane.rim,point,ev] at h₀ h₃ h₆ h₉
  exact ⟨room_coord sc (by linarith only [h₆,r_lo]) (by linarith only [h₀,r_lo]),
    room_coord sc (by linarith only [h₉,r_lo]) (by linarith only [h₃,r_lo])⟩

theorem socket_reserve (sc : Scale w ρ) (hs : SoundAt w K)
    (hc : Alphabet.Sites K c) {f : Fin h → Gaps.Filling} {e : Fin t → Fin h}
    (he : Function.Injective e) (hz : ∀ i, Gaps.weight (f (e i)) = 0) :
    Reserve ρ (normalize ρ (Alphabet.graft K c f)) (affine ρ ∘ c ∘ e) := by
  refine ⟨fun i => walls sc hs hc (e i),?_,?_⟩
  · intro i x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    simp only [Function.comp_apply,dist_affine]
    have hl := mul_le_mul_of_nonneg_left (clear_core hc (hz i) hp) (sq_nonneg (ratio ρ))
    linarith only [hl,gap_affine ρ]
  · intro i j hij
    simp only [Function.comp_apply,dist_affine]
    have hl := mul_le_mul_of_nonneg_left (hc.apart _ _ (he.ne hij)).le (sq_nonneg (ratio ρ))
    linarith only [hl,gap_affine ρ]

end Jammed.Plane.Movable
