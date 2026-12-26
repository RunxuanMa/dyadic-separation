import Separation.JumpSize

/-! # Reinserting sites in an empty disk

One may put back sites with strict slack after passing to a right trace on
the retained labels. The second lemma bounds the jump by the displacement of
any such construction.
-/
noncomputable section
namespace Separation.Square.Jump
open Geometry Distance Filter Topology Finset
open scoped Classical
variable {n : ℕ} {t : ℝ} {x y : Fin n → Plane}

theorem reinsert_trace (ht : 0 < t) (S : Fin n → Prop) (hy : ∀ i, Inside (y i))
    (hsep : ∀ i j, i ≠ j → ¬(S i ∧ S j) → t < ‖y i-y j‖)
    (htr : (fun i : Subtype S => y i.val) ∈ Trace N B (t^2)) :
    y ∈ Trace N B (t^2) := by
  let u : Subtype S → Plane := fun i => y i.val
  let g (v : Subtype S → Plane) (i : Fin n) := if hi : S i then v ⟨i,hi⟩ else y i
  have he : g u = y := by ext i; simp [g,u]
  have hc : Continuous g := by
    apply continuous_pi
    intro i
    by_cases hi : S i
    · simp only [g,dif_pos hi]
      exact continuous_apply _
    simp only [g,dif_neg hi]
    exact continuous_const
  have hclose : ∀ᶠ v in 𝓝 u, ∀ i j, i ≠ j → ¬(S i ∧ S j) → t < ‖g v i-g v j‖ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i ≠ j ∧ ¬(S i ∧ S j)
    · have hc' : Continuous (fun v => ‖g v i-g v j‖) :=
        (((continuous_apply i).comp hc).sub ((continuous_apply j).comp hc)).norm
      have hlim : Tendsto (fun v => ‖g v i-g v j‖) (𝓝 u) (𝓝 ‖y i-y j‖) := by
        simpa only [he] using (hc'.tendsto u)
      exact (hlim.eventually_const_lt (hsep i j h.1 h.2)).mono (fun _ h _ _ => h)
    exact Eventually.of_forall fun _ hi hj => (h ⟨hi,hj⟩).elim
  have hfreq := (mem_closure_iff_frequently.mp htr).and_eventually hclose
  rw [← he]
  apply isClosed_iff_frequently.mp ((isClosed_trace N B (t^2)).preimage hc) u
  refine hfreq.mono ?_
  rintro v ⟨⟨a,ha,hv⟩,hguard⟩
  apply strict_trace ht
  · intro i
    by_cases hi : S i
    · simpa only [g,dif_pos hi] using inside_iff.mpr (hv.2 ⟨i,hi⟩)
    simpa only [g,dif_neg hi] using hy i
  intro i j hij
  by_cases h : S i ∧ S j
  · have hd := hv.1 ⟨i,h.1⟩ ⟨j,h.2⟩ (fun e => hij (congrArg Subtype.val e))
    simp only [g,dif_pos h.1,dif_pos h.2]
    nlinarith only [hd,ha,ht,norm_nonneg (v ⟨i,h.1⟩-v ⟨j,h.2⟩)]
  exact hguard i j hij h

lemma drop_le_move (hx : Old (allPairs (Fin n)) N B t x)
    (hy : y ∈ Trace N B (t^2)) :
    drop n t ≤ ((n:ℝ)-1) * ∑ i, ‖x i-y i‖ := by
  have hc := (square_compact (Fin n)).of_isClosed_subset (isClosed_level N B (t^2) 0)
    (level_subset_zero t)
  have hle := (attained (allPairs (Fin n)) (isCompact_trace N B _ hc) ⟨y,hy⟩).2 y hy
  have hs := score_change x y
  rw [Fintype.card_fin,hx.2] at hs
  unfold drop value right
  linarith only [hle,hs]

end Separation.Square.Jump
