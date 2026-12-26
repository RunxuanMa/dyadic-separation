import Jammed.GeneralCountingFull

/-! # Encoding shorter words without enlarging the alphabet

In a nonempty represented table the first letter records occupancy at
offset zero. The all-false letter cannot occur in that position. Reverse
the word, then fill trailing slots with this unused marker.
-/

noncomputable section
namespace Jammed.Counting
open Finset
open scoped Classical

variable {A I : Type*} [Fintype A] [Fintype I] {r : ℝ} {x : I → A → ℝ}
  {k l n : ℕ} {f : Fin (k+1) → Letter A} {g : Fin (l+1) → Letter A}

def blank (A : Type*) [Fintype A] : Letter A :=
  (fun _ => False, fun _ => False, fun _ => False, fun _ => False)

private theorem decode_head {K B L : Type*} [Zero K] [Add K]
    (δ : B → K) (w : Fin (k+1) → Label B L) : ∃ z, (z, w 0) ∈ decode δ (k+1) w := by
  rw [decode_step]
  exact ⟨_, mem_insert_self _ _⟩

theorem Represents.first_ne_blank (h : Represents r x f) : f 0 ≠ blank A := by
  obtain ⟨u, _, _, hd⟩ := h
  have hm : ∃ z, (z, f 0) ∈ univ.image (entry (move A) u (marks r x u)) := by
    rw [← hd]
    exact decode_head (move A) f
  obtain ⟨z, hz⟩ := hm
  obtain ⟨i, _, hi⟩ := mem_image.mp hz
  have hn : 0 ≤ span A := by unfold span; omega
  let b : Offset A := fun _ => ⟨0, neg_nonpos.mpr hn, hn⟩
  have he : (f 0).1 b := by
    rw [← show (entry (move A) u (marks r x u) i).2 = f 0 from congrArg Prod.snd hi]
    refine ⟨i, ?_⟩
    funext a
    exact add_zero _
  intro hf
  rw [hf] at he
  exact he

def pad (n : ℕ) {k : ℕ} (f : Fin (k+1) → Letter A) (i : Fin n) : Letter A :=
  if i.val ≤ k then f ⟨k - i.val, by omega⟩ else blank A

theorem pad_width (hk : k < n) (hl : l < n) (hf : f 0 ≠ blank A) (hg : g 0 ≠ blank A)
    (he : pad n f = pad n g) : k = l := by
  rcases lt_trichotomy k l with ht | ht | ht
  · have h := congrFun he ⟨l, hl⟩
    simp only [pad, if_neg ht.not_ge, if_pos le_rfl, Nat.sub_self] at h
    exact (hg h.symm).elim
  · exact ht
  · have h := congrFun he ⟨k, hk⟩
    simp only [pad, if_neg ht.not_ge, if_pos le_rfl, Nat.sub_self] at h
    exact (hf h).elim

theorem pad_inj (hk : k < n) : Function.Injective (pad (A := A) n (k := k)) := by
  intro f g he
  funext i
  have h := congrFun he ⟨k-i.val, by omega⟩
  simp only [pad, if_pos (Nat.sub_le k i.val)] at h
  have hi : (⟨k-(k-i.val), by omega⟩ : Fin (k+1)) = i := Fin.ext (by dsimp; omega)
  rw [hi] at h
  exact h

end Jammed.Counting
