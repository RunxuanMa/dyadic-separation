import Jammed.Frame

/-! # Realisation of the twelve fixed neighbours at every legal socket -/

namespace Jammed.Plane

def Legal (m : ℕ) (s : Socket) : Prop :=
  s.2.1 < m ∧ s.2.2 < m ∧ (s.1 = true → 0 < s.2.1 ∧ 0 < s.2.2)

def rimSource (w : Bool) : List (ℕ × ℕ × ℕ) :=
  if w then
    [(0,0,3),(0,0,2),(0,0,1),(0,0,0),(1,0,7),(1,0,6),
     (1,0,5),(1,1,12),(1,1,11),(0,1,18),(0,1,17),(0,1,16)]
  else
    [(0,0,9),(0,0,11),(0,0,12),(0,0,14),(0,0,16),(0,0,17),
     (0,0,19),(0,0,1),(0,0,2),(0,0,4),(0,0,6),(0,0,7)]

def push (i j : ℕ) : ZP := (zmul (i,0) sideZ, zmul (j,0) sideZ)

theorem rim_table (w : Bool) {i : ℕ} (hi : i < 12) :
    ∃ a b k : ℕ, a ≤ w.toNat ∧ b ≤ w.toNat ∧ k < 20 ∧
    xy k = add (push a b) (add (xy (hub w)) (rim i)) := by
  have ht : (List.range 12).all (fun l => (rimSource w).any fun x =>
      decide (x.1 ≤ w.toNat ∧ x.2.1 ≤ w.toNat ∧ x.2.2 < 20 ∧
        xy x.2.2 = add (push x.1 x.2.1) (add (xy (hub w)) (rim l)))) = true := by
    cases w <;> decide +kernel
  obtain ⟨⟨a,b,k⟩,_,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp ht i (List.mem_range.mpr hi))
  exact ⟨a,b,k,of_decide_eq_true h⟩

theorem push_eval (i j : ℕ) : point (push i j) = shift i j := by
  simp [push,point,shift,W,show ∀ n : ℕ, ev (n,0) = n by intro; simp [ev]]

theorem shift_add (i j a b : ℕ) :
    shift i j + shift a b = shift (i+a) (j+b) := by
  ext <;> simp [shift,add_mul]

theorem rim_hit {s : Socket} {m i : ℕ} (h : Legal m s) (hi : i < 12) :
    ∃ a < m, ∃ b < m, ∃ k < 20, atTile a b k = origin s + B i := by
  obtain ⟨a,b,k,ha,hb,hk,he⟩ := rim_table s.1 hi
  obtain ⟨hu,hv,hw⟩ := h
  have hab : a ≤ s.2.1 ∧ b ≤ s.2.2 := by
    cases e : s.1
    · simp [e] at ha hb
      simp [ha,hb]
    · simp [e] at ha hb
      exact ⟨ha.trans (hw e).1,hb.trans (hw e).2⟩
  refine ⟨s.2.1-a,by omega,s.2.2-b,by omega,k,hk,?_⟩
  unfold atTile origin loc B P
  simp only [atTile,P,he,point_add,push_eval,← add_assoc,shift_add,
    Nat.sub_add_cancel hab.1,Nat.sub_add_cancel hab.2]

theorem legal_cage {s : Socket} {m : ℕ} {S : Finset Pt} {v : Velocity} (h : Legal m s)
    (hm : ∀ q ∈ frame m, loc q ∈ S)
    (hp : ∀ a < m, ∀ b < m, ∀ k < 20, v (atTile a b k) = 0) :
    Cage S v (origin s) := by
  intro i hi
  obtain ⟨a,ha,b,hb,k,hk,he⟩ := rim_hit h hi
  obtain ⟨q,hq,hf⟩ := is_frame_point ha hb hk
  rw [← he]
  exact ⟨hf ▸ hm _ hq,hp _ ha _ hb _ hk⟩

end Jammed.Plane
