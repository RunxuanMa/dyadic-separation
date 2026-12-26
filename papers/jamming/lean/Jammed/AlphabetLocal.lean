import Jammed.AlphabetDisk

/-! # A one-particle test forcing a counterclockwise contact

At a nonzero point p the velocity Jp - p satisfies every outer contact.
In the absence of the hub, an inner contact that prevents this velocity
must be counterclockwise from p. This avoids any assumption on the
number of touching rim disks.
-/

noncomputable section
namespace Jammed.Plane.Alphabet

def Annular (p : Pt) : Prop := 20/3 ≤ dot p p ∧ dot p p ≤ 8

structure Link (p q : Pt) : Prop where
  left : Annular p
  right : Annular q
  gap : dist2 p q = 8
  orient : 0 < cross p q

theorem annular {S : Finset Pt} (hs : Feasible S) (hl : Local S) (hz : 0 ∉ S)
    {p : Pt} (hp : p ∈ S) : Annular p :=
  ⟨annulus hs hl hp (by rintro rfl; contradiction),inner hs hp⟩

private theorem motion (p q : Pt) :
    dot (p-q) (J p-p) = -cross p q - dot p p + dot p q := by
  simp [J,dot,cross]
  ring

private theorem outer_motion {p : Pt} (hp : dot p p ≤ 8)
    (i : Index) (h : dist2 p (rimAt i) = 8) :
    0 ≤ dot (p-rimAt i) (J p-p) := by
  rw [motion]
  have hl : 4*r ≤ dot p (rimAt i) - dot p p := by
    rw [dist_expand,rim_norm] at h
    unfold T at h
    linarith only [hp,h]
  have hs : (dot p (rimAt i) - dot p p)^2 + (cross p (rimAt i))^2 = 8 * dot p p := by
    rw [dist_expand] at h
    linear_combination polar p (rimAt i) + (dot p p)*h
  have hsq := pow_le_pow_left₀ (by linarith only [r_pos]) hl 2
  have he : (4*r)^2 = 48 := by linear_combination 16*r_sq
  have hu : cross p (rimAt i) ≤ 4 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [hs,hsq,he,hp]
  linarith only [hl,hu,r_lo]

theorem contact_dot {p q : Pt} (hp : Annular p) (hq : Annular q)
    (hd : dist2 p q = 8) : 8/3 ≤ dot p q ∧ dot p q ≤ 4 := by
  rw [dist_expand] at hd
  exact ⟨by linarith only [hd,hp.1,hq.1],by linarith only [hd,hp.2,hq.2]⟩

private theorem clockwise_motion {p q : Pt} (hp : Annular p) (hq : Annular q)
    (hd : dist2 p q = 8) (ho : cross p q ≤ 0) : 0 ≤ dot (p-q) (J p-p) := by
  obtain ⟨hl,hu⟩ := contact_dot hp hq hd
  have hm := mul_le_mul hp.1 hq.1 (by norm_num) (norm_nonneg p)
  have hsq := pow_le_pow_left₀ (by linarith only [hl]) hu 2
  have hcross : 16/3 ≤ -cross p q := by
    apply le_of_sq_le_sq _ (neg_nonneg.mpr ho)
    rw [neg_sq]
    linarith only [hm,hsq,polar p q]
  rw [motion]
  linarith only [hcross,hp.2,hl]

theorem successor {S : Finset Pt} (hs : Feasible S) (hl : Local S) (hz : 0 ∉ S)
    {p : Pt} (hp : p ∈ S) : ∃ q ∈ S, Link p q := by
  have ha := annular hs hl hz hp
  by_contra! h
  have hu : J p - p = 0 := by
    apply hl _ hp _ _ (outer_motion ha.2)
    intro q hq hd
    have hb := annular hs hl hz hq
    exact clockwise_motion ha hb hd (le_of_not_gt fun hpos =>
      h q hq ⟨ha,hb,hd,hpos⟩)
  have he : dot p (J p - p) = -dot p p := by simp [dot,J]; ring
  rw [hu] at he
  simp [dot] at he
  have hb := ha.1
  unfold dot at hb
  linarith only [he,hb]

end Jammed.Plane.Alphabet
