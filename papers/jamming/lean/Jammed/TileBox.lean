import Jammed.Keys
import Jammed.Rim

/-! # Boundary conditions of the actual finite packing -/

namespace Jammed.Plane

def InBox (m : ℕ) (p : Pt) : Prop :=
  (0 ≤ p.1 ∧ p.1 ≤ m*W) ∧ (0 ≤ p.2 ∧ p.2 ≤ m*W)

def AllLegal (m : ℕ) (T : Finset Socket) := ∀ s ∈ T, Legal m s

theorem extent {i m : ℕ} {x : ℝ} (hi : i < m) (hx : x ≤ W) :
    i*W + x ≤ m*W := by
  have ht : (i:ℝ)+1 ≤ m := by exact_mod_cast hi
  linarith only [hx,mul_le_mul_of_nonneg_right ht (by linarith [W_gt] : 0 ≤ W)]

theorem box_local {i j m k : ℕ} (hi : i < m) (hj : j < m)
    (hk : (k < 27 ∨ 40 ≤ k) ∧ k < 46) : InBox m (atTile i j k) := by
  have ht : (List.range 46).all (fun a =>
      decide (27 ≤ a ∧ a < 40) ||
      (zle (0,0) (xy a).1 && zle (xy a).1 sideZ &&
       zle (0,0) (xy a).2 && zle (xy a).2 sideZ)) = true := by decide +kernel
  have hh := List.all_eq_true.mp ht k (List.mem_range.mpr hk.2)
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hh
  have he := hh.resolve_left (by omega)
  have h₁ := zle_sound he.1.1.1
  have h₂ := zle_sound he.1.1.2
  have h₃ := zle_sound he.1.2
  have h₄ := zle_sound he.2
  rw [ev_zero] at h₁ h₃
  have hp : 0 ≤ W := by linarith [W_gt]
  exact ⟨⟨add_nonneg (mul_nonneg (Nat.cast_nonneg _) hp) h₁,extent hi h₂⟩,
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) hp) h₃,extent hj h₄⟩

theorem box_vertex {i j m k : ℕ} (hi : i < m) (hj : j < m)
    (hip : 0 < i) (hjp : 0 < j) (hk : k ∈ anchors) : InBox m (atTile i j k) := by
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := outer hk
  have hn (n : ℕ) (hp : 0 < n) : 3 ≤ n*W := by
    have hl : (1:ℝ) ≤ n := by exact_mod_cast hp
    linarith only [mul_le_mul_of_nonneg_right hl (by linarith [W_gt] : 0 ≤ W),W_gt]
  simp only [InBox,atTile,shift,Prod.fst_add,Prod.snd_add]
  exact ⟨⟨by linarith [hn _ hip],extent hi (by linarith)⟩,
    by linarith [hn _ hjp],extent hj (by linarith)⟩

theorem packing_box {m : ℕ} {T : Finset Socket} {f : Policy} (h : AllLegal m T)
    {p : Pt} (hp : p ∈ packing m T f) : InBox m p := by
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
  rcases mem_keys.mp hq with e | ⟨s,hs,hb⟩
  · obtain ⟨i,hi,j,hj,k,hk,he⟩ := frame_to_tile e
    rw [he]
    exact box_local hi hj (by omega)
  · obtain ⟨hi,hj,hw⟩ := h _ hs
    obtain ⟨he,hl⟩ := mem_block.mp hb
    have ht := letter_spec hl
    unfold loc
    rw [he]
    cases e : s.1
    · have hu : anchors.all (fun t => decide (t < 46)) = true := by decide +kernel
      exact box_local hi hj ⟨ht.2.2 e,of_decide_eq_true (List.all_eq_true.mp hu _ ht.1)⟩
    · exact box_vertex hi hj (hw e).1 (hw e).2 ht.1

noncomputable def readField (v : Velocity) (i j k : ℕ) := v (atTile i j k)

theorem read_seams (v : Velocity) : Seams (readField v) := by
  constructor
  · intro i j
    exact ⟨congrArg v (pairX i j).1,congrArg v (pairX i j).2⟩
  · intro i j
    exact ⟨congrArg v (pairY i j).1,congrArg v (pairY i j).2⟩

theorem read_walls {m : ℕ} {T : Finset Socket} {f : Policy} {v : Velocity}
    (h : Play m (packing m T f) v) : Walls m (readField v) := by
  have hw (i j k : ℕ) (hi : i ≤ m) (hj : j < m) (hk : k ∈ west) :
      atTile i j k ∈ packing m T f := from_frame T f
    (k := ((i,j),k)) (mem_frame.mpr (.inr (.inl ⟨⟨hi,hj⟩,hk⟩)))
  have hs (i j k : ℕ) (hi : i < m) (hj : j ≤ m) (hk : k ∈ south) :
      atTile i j k ∈ packing m T f := from_frame T f
    (k := ((i,j),k)) (mem_frame.mpr (.inr (.inr ⟨⟨hi,hj⟩,hk⟩)))
  constructor
  · intro j hj
    exact ⟨h.loX _ (hw 0 j 0 (Nat.zero_le _) hj (by decide))
        (by simp [atTile,shift,P,point,xy]),
      h.loX _ (hw 0 j 18 (Nat.zero_le _) hj (by decide))
        (by simp [atTile,shift,P,point,xy])⟩
  · intro j hj
    exact ⟨h.hiX _ (hw m j 0 le_rfl hj (by decide)) (by simp [atTile,shift,P,point,xy]),
      h.hiX _ (hw m j 18 le_rfl hj (by decide)) (by simp [atTile,shift,P,point,xy])⟩
  · intro i hi
    exact ⟨h.loY _ (hs i 0 3 hi (Nat.zero_le _) (by decide))
        (by simp [atTile,shift,P,point,xy]),
      h.loY _ (hs i 0 5 hi (Nat.zero_le _) (by decide))
        (by simp [atTile,shift,P,point,xy])⟩
  · intro i hi
    exact ⟨h.hiY _ (hs i m 3 hi le_rfl (by decide)) (by simp [atTile,shift,P,point,xy]),
      h.hiY _ (hs i m 5 hi le_rfl (by decide)) (by simp [atTile,shift,P,point,xy])⟩

end Jammed.Plane
