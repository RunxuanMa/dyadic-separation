import Balance
import SquareWitness

/-! The common four-atom spacing is strictly interior. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

variable {j : ℕ} {l : ℤ}

lemma base_mono (hj : 3 ≤ j) {v w : ℝ} (hv : -3 ≤ v) (hw : v ≤ w) :
    base j v ≤ base j w := by
  have hc : 0 < C j := by linarith [(C_range hj).1]
  have hh : 0 ≤ (P j:ℝ) + C j*(v+w) := by
    have hp := (sizes hj).2.2
    nlinarith [mul_le_mul_of_nonneg_left (show -6 ≤ v+w by linarith) hc.le,
      (C_range hj).2]
  unfold base
  linarith [mul_nonneg (sub_nonneg.mpr hw) hh]

lemma Params.horizontal (p : Params j) (hj : 3 ≤ j) (hd : Duplicate (P j) (X j) l)
    (m n : ℤ) :
    p.u ≤ base j (inc (fourWave j p.A l) m (X j) + inc (fourWave j p.A l) n (X j)) := by
  have ha := p.amp.1
  have hh (i : ℤ) : low j p.A (X j) ≤ inc (fourWave j p.A l) i (X j) := by
    rcases fourWave_long hj hd p.A i (.inr rfl) with h|h <;> linarith
  rw [← p.row]
  exact base_mono hj (by linarith [(low_range hj ha p.amp.2).1])
    (by linarith [hh m,hh n])

lemma Params.slant (p : Params j) (hj : 3 ≤ j) (hd : Duplicate (P j) (X j) l)
    (m n : ℤ) :
    p.u ≤ edge j p.t (inc (fourWave j p.A l) m 1) (inc (fourWave j p.A l) n (Y j)) := by
  have hy := fourWave_long hj hd p.A n (.inl rfl)
  rcases fourWave_slant hj hd p.A m with h|h
  · rw [h]
    rcases hy with hy|hy
    · rw [hy]; exact p.first.ge
    · rw [hy]; exact p.second.ge
  rw [h]
  apply le_trans _ (edge_weak hj _ _ _)
  have hp := (sizes hj).2.2
  have ht : 4461/100 ≤ p.t ∧ p.t ≤ 4465/100 := p.tilt
  have hx : 9 ≤ drift j p.A + p.A := by
    linarith [p.amp.1,(drift_range hj p.amp.1 p.amp.2).1]
  have hv : inc (fourWave j p.A l) n (Y j) ≤ 20 := by
    have hq := low_add j p.A
    have h₁ := (low_range hj p.amp.1 p.amp.2).2
    have h₂ := (drift_range hj p.amp.1 p.amp.2).1
    rcases hy with hy|hy <;> linarith [p.amp.2]
  have hw := mul_le_mul_of_nonneg_left hv (show 0 ≤ p.t by linarith [ht.1])
  nlinarith [p.level.2,ht.1,ht.2]

theorem Params.pattern (p : Params j) (hj : 3 ≤ j) (hd : Duplicate (P j) (X j) l) :
    Pattern j p.t p.u (fourWave j p.A l) := by
  obtain ⟨ha,hb⟩ := p.amp
  obtain ⟨hl,hu⟩ := p.level
  refine ⟨tilt_bounds p.tilt, ⟨by linarith,by linarith⟩, fourWave_per _ _ _,
    fourWave_odd hj _ _, ?_, p.horizontal hj hd, fun m n _ => p.slant hj hd m n⟩
  intro m
  have h := fourWave_bound hj (A := p.A) (by linarith) (by linarith) l m
  linarith

open Geometry Jump

def Params.points (p : Params j) (l : ℤ) := pack j p.t (fourWave j p.A l)

theorem Params.fits (p : Params j) (hj : 3 ≤ j) (hd : Duplicate (P j) (X j) l) :
    p.points l ∈ levelAt N B (spacing j p.u) :=
  pack_fits hj (p.pattern hj hd)

theorem Params.interior (p : Params j) (hj : 3 ≤ j) :
    0 < spacing j p.u ∧ Room (population j) (spacing j p.u) :=
  Grid.interior hj (by linarith [p.level.1]) p.level.2

/-- All duplicated pairs share a common strictly interior spacing. -/
theorem common_level (hj : 3 ≤ j) :
    ∃ p : Params j, (0 < spacing j p.u ∧ Room (population j) (spacing j p.u)) ∧
      ∀ l, Duplicate (P j) (X j) l → p.points l ∈ levelAt N B (spacing j p.u) :=
  ⟨chosen hj,(chosen hj).interior hj,fun _ hd => (chosen hj).fits hj hd⟩

theorem sample_duplicate (hj : 3 ≤ j) :
    Duplicate (P j) (X j) (P j/8) := by
  have hp := (geom_bounds hj).2.2
  have hz := ratio_bounds hj
  unfold P X at *
  refine ⟨0,_,rfl,?_⟩
  omega

lemma increment_zero (hj : 3 ≤ j) (hd : Duplicate (P j) (X j) l) (A : ℝ) :
    inc (fourWave j A l) 0 1 = drift j A := by
  have hp := (geom_bounds hj).2.2
  have hz := transition_range hj
  obtain ⟨r,g,hg,hg₁,hg₂,hg₃,hg₄⟩ := hd
  have hc := remainder_step hg₁ (show g < P j/2 by omega) (0-l-1)
  have hm : (0+l)%(P j/2) = (0-l-1+g)%(P j/2) := by
    rw [show 0+l = 0-l-1+g+r*(P j/2) by linarith, Int.add_mul_emod_self_right]
  have hh : 1 < P j/2 := by omega
  have ho : teeth (P j/2) l 0 = 0 := by
    have h := teeth_odd (show 0 < P j/2 by omega) l 0
    rw [neg_zero] at h
    omega
  unfold teeth tooth at ho
  have ha := remainder_step (by decide : (0:ℤ) < 1) hh (0-l-1)
  have hb := remainder_step (by decide : (0:ℤ) < 1) hh (0+l)
  have h₀ := Int.emod_nonneg (0-l-1+1) (show P j/2 ≠ 0 by omega)
  have h₁ := Int.emod_nonneg (0+l+1) (show P j/2 ≠ 0 by omega)
  have he : teeth (P j/2) l (0+1) - teeth (P j/2) l 0 = -4 := by
    rw [teeth_diff (P j/2) 1]
    omega
  rw [fourWave_inc, he, Int.cast_neg, Int.cast_ofNat]
  unfold drift
  ring

theorem Params.corner_edge (p : Params j) (hj : 3 ≤ j) (hd : Duplicate (P j) (X j) l) :
    distSq j p.t (fourWave j p.A l) 0 0 1 1 = threshold j p.u := by
  let f := fourWave j p.A l
  have h :
      edge j p.t (inc f 0 1) (inc f 0 (Y j)) = p.u := by
    dsimp [f]
    rw [increment_zero hj hd]
    rcases fourWave_long hj hd p.A 0 (.inl rfl) with h|h
    · rw [h]; exact p.first
    · rw [h]; exact p.second
  have hi := edge_identity hj p.t (inc f 0 1) (inc f 0 (Y j)) p.u
  rw [h,sub_self,mul_zero] at hi
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left
    (ne_of_gt (by linarith [(sizes hj).2.2] : (0:ℝ) < P j)))
  change distSq j p.t f 0 0 (0+1) (0+1) = _
  unfold distSq px py dx dy
  rw [show -((0:ℤ)+1) = -0-1 by ring, forward, backward, neg_zero,
      show phase j 0 0 = 0 by simp [phase]]
  unfold inc at he
  push_cast at he ⊢
  convert he using 1
  ring

theorem Params.attains (p : Params j) (hj : 3 ≤ j) (hd : Duplicate (P j) (X j) l) :
    ∃ i m : Fin (population j), i ≠ m ∧ ‖p.points l i - p.points l m‖ = spacing j p.u := by
  obtain ⟨hw,hv⟩ := large_coordinates hj
  let a : Site j := (⟨0,by omega⟩,⟨0,by omega⟩)
  let b : Site j := (⟨0,by omega⟩,⟨1,by omega⟩)
  obtain ⟨i,hi⟩ := (number j).surjective b
  obtain ⟨m,hm⟩ := (number j).surjective a
  have h₀ : Grid.row a = 0 := rfl
  have h₁ : Grid.row b = 1 := rfl
  have h₂ : col a = 0 := rfl
  have h₃ : col b = 1 := rfl
  refine ⟨i,m,?_,?_⟩
  · rintro rfl
    rw [hi] at hm
    rw [hm] at h₁
    omega
  unfold points pack spacing
  rw [hi,hm]
  have ht := (threshold_range hj (p.pattern hj hd).target.1 (p.pattern hj hd).target.2).1
  have hs := side_pos hj
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [distance_formula, h₀,h₁,h₂,h₃,p.corner_edge hj hd,div_pow,Real.sq_sqrt ht.le]

end Separation.Square.InfiniteJumps.Grid
