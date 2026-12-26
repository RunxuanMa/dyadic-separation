import Jammed.AlphabetRim

/-! # The free part of the circumdisk

The extremal support bound gives a quadratic with roots 8 and 2T
in the squared radius. Equality at the inner root identifies exact tips.
No discretization of the free centers is assumed.
-/

noncomputable section
namespace Jammed.Plane.Alphabet

private theorem radius_bound {d x : ℝ} (hd : 0 ≤ d) (hx : x ≤ T)
    (hs : (T-2)*x ≤ d^2) (ha : 2*d ≤ x+T-8) :
    x ≤ 8 ∧ (x = 8 → d = T/2) := by
  have hsq := pow_le_pow_left₀ (show 0 ≤ 2*d by positivity) ha 2
  have hh : (x-8)*(2*T-x) ≤ 0 := by
    linear_combination 4*hs + hsq + T_sq
  have ht : 0 < 2*T-x := by linarith only [T_pos,hx]
  refine ⟨sub_nonpos.mp (nonpos_of_mul_nonpos_left hh ht),?_⟩
  rintro rfl
  have he : 2*d = T := by
    apply le_antisymm (by linarith only [ha])
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hs,T_sq]
  linarith only [he]

theorem free_disk {p : Pt} (hp : dot p p ≤ T)
    (hr : ∀ i, 8 ≤ dist2 p (rimAt i)) :
    dot p p ≤ 8 ∧ (dot p p = 8 → ∃ i, tipAt i = p) := by
  obtain ⟨i,hd,hs⟩ := support p
  have h := hr i
  rw [dist_comm,dist_expand,rim_norm] at h
  obtain ⟨hb,he⟩ := radius_bound hd hp hs (by linarith only [h])
  refine ⟨hb,?_⟩
  intro hp'
  have hd' := he hp'
  have hz := polar (rimAt i) p
  rw [rim_norm,hp',hd'] at hz
  have hz' : (cross (rimAt i) p - 4)*(cross (rimAt i) p + 4) = 0 := by
    linear_combination hz - T_sq/4
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := basis i
  have hpos : 0 < dot (rimAt i) (rimAt i) := h₁.symm ▸ T_pos
  rcases mul_eq_zero.mp hz' with h' | h'
  · exact ⟨i,recover hpos (h₂.trans hd'.symm) (by linarith only [h₄,h'])⟩
  · exact ⟨before i,recover hpos (h₃.trans hd'.symm) (by linarith only [h₅,h'])⟩

theorem inner {S : Finset Pt} (hs : Feasible S) {p : Pt} (hp : p ∈ S) :
    dot p p ≤ 8 := (free_disk (hs.bound p hp) (hs.rim p hp)).1

/-- A rim contact puts a center in a narrow annulus. A rational bound
is enough for the six-step argument below. -/
theorem annulus_of_rim {p : Pt} {i : Index} (hi : dist2 p (rimAt i) = 8) :
    20/3 ≤ dot p p := by
  rw [dist_expand,rim_norm] at hi
  have hz := polar p (rimAt i)
  rw [rim_norm] at hz
  have hs : (T-8-dot p p)^2 ≤ 32*dot p p := by
    linear_combination (dot p p + T - 8 + 2*dot p (rimAt i))*hi +
      4*hz + 4*(sq_nonneg (cross p (rimAt i)))
  by_contra! h
  have hl : 44/3 < T-8-dot p p := by unfold T; linarith only [r_lower,h]
  have hl' := pow_lt_pow_left₀ hl (by norm_num : (0:ℝ) ≤ 44/3) (by decide : 2 ≠ 0)
  linarith only [hl',hs,h]

/-- Without any rim contact, a noncentral point can move radially out. -/
theorem touches {S : Finset Pt} (hs : Feasible S) (hl : Local S)
    {p : Pt} (hp : p ∈ S) (hp' : p ≠ 0) : ∃ i, dist2 p (rimAt i) = 8 := by
  by_contra! h
  apply hp'
  apply hl p hp p _ (fun i hi => (h i hi).elim)
  intro q hq hd
  rw [dist_expand] at hd
  rw [show dot (p-q) p = dot p p - dot p q by simp [dot]; ring]
  linarith only [hd,inner hs hq,norm_nonneg p]

theorem annulus {S : Finset Pt} (hs : Feasible S) (hl : Local S)
    {p : Pt} (hp : p ∈ S) (hp' : p ≠ 0) : 20/3 ≤ dot p p := by
  obtain ⟨_,hi⟩ := touches hs hl hp hp'
  exact annulus_of_rim hi

end Jammed.Plane.Alphabet
