import Jammed.AngularTriangleStress
import Jammed.AngularWeak

/-! # Flux cancellation in a triangular strip of arbitrary length

There is one more triangle on the long side than on the short side.
Both orientations of a strip and a single triangle are covered.
-/

noncomputable section
namespace Jammed.Plane.Angular

def stripFlux (n : ℕ) (p q : Line) (d f : Pt) :=
  trail (n+1) p d + flux (p (n+1)) (q n) (f-d) -
    trail n q d - flux (p 0) (q 0) f

private theorem strip_succ (n : ℕ) (p q : Line) (d f : Pt) :
    stripFlux (n+1) p q d f = stripFlux n p q d f +
      tri (p (n+1)) (p (n+2)) (q (n+1)) d f -
      tri (q n) (q (n+1)) (p (n+1)) d (d-f) := by
  have h₁ : d-f-d = -f := by rw [sub_right_comm, sub_self, zero_sub]
  have h₂ : flux (q n) (p (n+1)) (d-f) = -flux (p (n+1)) (q n) (f-d) := by
    rw [← neg_sub f d, flux_reverse]
  unfold stripFlux tri
  rw [trail_succ (n+1), trail_succ n q, h₁, h₂, flux_reverse]
  ring

variable {n : ℕ} {p q : Line} {d f : Pt} {c : ℝ}

theorem StripStruts.tight (h : StripStruts n p q d f) (ht : Turn d f c) :
    Tight (c * stripFlux n p q d f) (Strip n p q d f) := by
  induction n with
  | zero =>
    have he := ht.tight (h.base 0 le_rfl) (h.left 0 le_rfl) (h.right 0 le_rfl)
    have e : stripFlux 0 p q d f = tri (p 0) (p 1) (q 0) d f := by
      unfold stripFlux tri
      rw [trail_succ 0]
      simp [trail, total_zero]
    rw [e]
    apply he.map
    rintro ⟨⟨h₀,h₁⟩,h₂⟩
    constructor
    · intro i hi
      rwa [Nat.eq_zero_of_le_zero hi]
    · intro i hi
      omega
    · intro i hi
      rwa [Nat.eq_zero_of_le_zero hi]
    · intro i hi
      rwa [Nat.eq_zero_of_le_zero hi]
  | succ n ih =>
    have h₀ : StripStruts n p q d f :=
      ⟨fun i hi => h.base i (by omega), fun i hi => h.top i (by omega),
        fun i hi => h.left i (by omega), fun i hi => h.right i (by omega)⟩
    have ta := ht.tight (h.base (n+1) le_rfl) (h.left (n+1) le_rfl) (h.right (n+1) le_rfl)
    have tb := ht.flip.tight (h.top n (by omega))
      (by rw [← neg_sub f d]; exact (h.right n (by omega)).reverse)
      (by rw [sub_right_comm, sub_self, zero_sub]; exact (h.left _ le_rfl).reverse)
    rw [strip_succ, mul_sub, mul_add, sub_eq_add_neg, ← neg_mul]
    apply (((ih h₀).add ta).add tb).map
    rintro ⟨⟨g,⟨⟨ha,hb⟩,hc⟩⟩,⟨⟨hd,_⟩,_⟩⟩
    constructor
    · intro i hi
      rcases Nat.eq_or_lt_of_le hi with eq | lt
      · rwa [eq]
      · exact g.base _ (by omega)
    · intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with eq | lt
      · rwa [eq]
      · exact g.top i lt
    · intro i hi
      rcases Nat.eq_or_lt_of_le hi with eq | lt
      · rwa [eq]
      · exact g.left _ (by omega)
    · intro i hi
      rcases Nat.eq_or_lt_of_le hi with eq | lt
      · rwa [eq]
      · exact g.right _ (by omega)

theorem StripStruts.pos (h : StripStruts n p q d f) (ht : Turn d f r) :
    Tight (stripFlux n p q d f) (Strip n p q d f) :=
  (h.tight ht).unscale r_pos

theorem StripStruts.neg (h : StripStruts n p q d f) (ht : Turn d f (-r)) :
    Tight (-stripFlux n p q d f) (Strip n p q d f) := by
  have he := h.tight ht
  rw [neg_mul, ← mul_neg] at he
  exact he.unscale r_pos

end Jammed.Plane.Angular
