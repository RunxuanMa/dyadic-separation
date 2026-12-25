import Separation.TwelveAtlas

/-!
# Deletion depth is constant on a square orbit

Transport a feasible perturbation by the same square isometry and labelling
as its base point. Comparing the resulting openings with the upper estimate
for the other representative determines the exponent in both directions.
-/

noncomputable section
namespace Separation.Square.Twelve
open Geometry Distance

variable {X Y : Sites}

theorem score_invariant (he : orbit X = orbit Y) : score edges X = score edges Y := by
  obtain ⟨g,_,e,eq⟩ := (show Same X Y from Quotient.exact he)
  rw [score_all,score_all]
  rw [← Equiv.sum_comp e (fun i => ∑ j, ‖Y i-Y j‖)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp e (fun j => ‖Y (e i)-Y j‖)]
  simp only [← dist_eq_norm,eq,g.dist_eq]

/-- Every perturbation can be transported within the same radius.
The isometry need not fix the origin. -/
private theorem transport {a h : ℝ} {Z : Sites} (he : orbit X = orbit Y)
    (hz : RealFeas N B a Z h) :
    ∃ W : Sites, RealFeas N B a W h ∧ dist Y W ≤ dist X Z := by
  obtain ⟨g,hg,e,eq⟩ := (show Same X Y from Quotient.exact he)
  refine ⟨fun i => g (Z (e.symm i)),⟨?_,?_⟩,?_⟩
  · intro i j hij
    rw [← dist_eq_norm,g.dist_eq,dist_eq_norm]
    exact hz.1 _ _ (e.symm.injective.ne hij)
  · intro i
    exact inside_iff.mp ((hg _).mpr (inside_iff.mpr (hz.2 (e.symm i))))
  · apply (dist_pi_le_iff dist_nonneg).mpr
    intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    simp only [eq,Equiv.symm_apply_apply,g.dist_eq]
    exact dist_le_pi_dist X Z j

theorem trace_invariant {a : ℝ} (he : orbit X = orbit Y) (hx : X ∈ Trace N B a) :
    Y ∈ Trace N B a := by
  apply Metric.mem_closure_iff.mpr
  intro r hr
  obtain ⟨Z,⟨h,hp,hz⟩,hd⟩ := Metric.mem_closure_iff.mp hx r hr
  obtain ⟨W,hw,hd'⟩ := transport he hz
  exact ⟨W,⟨h,hp,hw⟩,hd'.trans_lt hd⟩

theorem winners_invariant {s : ℝ} (he : orbit X = orbit Y)
    (hx : X ∈ Winners edges N B (s^2)) : Y ∈ Winners edges N B (s^2) :=
  ⟨trace_invariant he hx.1,(score_invariant he).symm.trans hx.2⟩

private theorem order_le {a : ℝ} {m n : ℕ} (he : orbit X = orbit Y)
    (hx : RealExactOrder X N B a m) (hy : RealExactOrder Y N B a n) : n ≤ m := by
  obtain ⟨c,hc,δ,hδ,lo⟩ := hx.2
  obtain ⟨C,hC,hi⟩ := hy.1
  by_contra! hn
  obtain ⟨r,hr,hd⟩ := exists_between (lt_min hδ (lt_min one_pos (div_pos hc hC)))
  simp only [lt_min_iff] at hd
  obtain ⟨z,hz,hf⟩ := lo r hr hd.1
  obtain ⟨W,hw,hw'⟩ := transport he hf
  have hdw : ‖W-Y‖ ≤ r := by
    rw [dist_comm,dist_eq_norm,dist_comm X,dist_eq_norm,add_sub_cancel_left] at hw'
    exact hw'.trans hz
  have hf' : RealFeas N B a (Y+(W-Y)) (c*r^(2^m : ℕ)) := by simpa using hw
  have he' : 2^m+1 ≤ (2^n : ℕ) :=
    Nat.succ_le_of_lt (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) hn)
  have hl : c*r^(2^m : ℕ) ≤ C*r^(2^m+1 : ℕ) := calc
    _ ≤ C*‖W-Y‖^(2^n : ℕ) := hi _ _ (hdw.trans hd.2.1.le) (by positivity) hf'
    _ ≤ C*r^(2^n : ℕ) := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hdw _) hC.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hd.2.1.le he') hC.le
  rw [pow_succ] at hl
  have ht := mul_lt_mul_of_pos_right ((lt_div_iff₀ hC).mp hd.2.2) (pow_pos hr (2^m : ℕ))
  linarith only [ht,hl]

private theorem winner_order {s : ℝ} (hs : 0 < s) (hx : X ∈ Winners edges N B (s^2)) :
    RealExactOrder X N B (s^2) (rounds N B (s^2) X) := by
  obtain ⟨hf,hc⟩ := (mem_trace_iff _ _ _ _).mp hx.1
  exact real_exact_order _ _ _ _ hf (trace_contact hs hx) hc

/-- Both the winning property and the actual number of deletion rounds
transfer from one representative of the orbit to every other one. -/
theorem rounds_invariant {s : ℝ} (hs : 0 < s) {X Y : Sites}
    (he : orbit X = orbit Y) (hx : X ∈ Winners edges N B (s^2)) :
    rounds N B (s^2) X = rounds N B (s^2) Y := by
  have x := winner_order hs hx
  have y := winner_order hs (winners_invariant he hx)
  exact le_antisymm (order_le he.symm y x) (order_le he x y)

end Separation.Square.Twelve
