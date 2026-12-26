import CappedCost

/-! First variation comparison at the four discrete crossings. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {s : Stairs j} {B b D ε : ℝ}
variable {i l : ℤ}
variable {R n : ℤ} {C : ℝ}

lemma cut_parts (p : Params j) (hf : Cyclic (P j) f) (hj : 3 ≤ j)
    (b : ℝ) (s : Stairs j) {g : ℤ → ℝ} (hg : Cyclic (P j) g) :
    ∑ i ∈ residues (P j), density p f i * g i =
    p.A * (∑ i ∈ residues (P j), s.wt i * g i) +
      ∑ i ∈ residues (P j), remMass p f b s i * (g (i-1)-g i) := by
  rw [← summation_parts (p_pos j) (remMass_per hj p hf b s) hg,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [remMass_step p f b s,Stairs.wt]; ring

lemma FourCuts.capped_sum (hc : FourCuts p f b s R) (hf : Cyclic (P j) f)
    (ha : 0 ≤ C) (ht : ∀ i, aboveMin p i ≤ ε*P j)
    (hu : ∀ i, |cappedCost p C (i-1)-cappedCost p C i| ≤ ε) (he : 0 < ε) (n : ℤ) :
    p.A * fourSum s (cappedCost p C) n ≤ expense p f + 2*ε*R := by
  have hh := hc.cap_error ha ht he
  rw [cut_parts p hf hc.spaced.size b s (capped_per p C)] at hh
  have hv := mul_le_mul_of_nonneg_left
    (hc.spaced.four_le n (capped_per p C) (capped_nn p ha)) (amp_pos p).le
  have hs : |∑ i ∈ residues (P j), remMass p f b s i *
      (cappedCost p C (i-1)-cappedCost p C i)| ≤ ε*R := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hc.rem he.le)
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hu i) (abs_nonneg _)
  linarith [abs_le.mp hs]

def CutEstimate (p : Params j) (f : ℤ → ℝ) (s : Stairs j) (C : ℝ) :=
  (∀ n, aboveMin p (s.cut n) ≤ C+1) ∧
  ∀ n, p.A * fourSum s (aboveMin p) n ≤ expense p f + 1/100

theorem cut_estimate (ha : 0 ≤ C) (hr : 1 ≤ R) :
    ∀ᶠ j in atTop, ∀ (p : Params j) (f : ℤ → ℝ) (b : ℝ) (s : Stairs j),
    Cyclic (P j) f → FourCuts p f b s R → expense p f ≤ C → CutEstimate p f s C := by
  let ε := 1/(200*(R:ℝ))
  have hr' : (0:ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have he : 0 < ε := by unfold ε; positivity
  have he' : 2*ε*R=1/100 := by unfold ε; field_simp; ring
  filter_upwards [capped_small (C+1) he,aboveMin_small he] with j hu ht
  intro p f b s hf h hc
  have hs (n : ℤ) : p.A*fourSum s (cappedCost p (C+1)) n ≤ expense p f + 1/100 :=
    (h.capped_sum hf (by linarith : 0 ≤ C+1) (ht p) (hu p) he n).trans (by rw [he'])
  have hn := capped_nn p (by linarith : 0 ≤ C+1)
  have hl (n : ℤ) : aboveMin p (s.cut n) ≤ C+1 := by
    have hh := hs n
    unfold fourSum at hh
    have hy : 1 ≤ p.A := by linarith [p.amp.1]
    have hv : cappedCost p (C+1) (s.cut n) < C+1 := by
      linarith [le_mul_of_one_le_left (hn (s.cut n)) hy,
        mul_nonneg (amp_pos p).le (hn (s.cut (n+1))),mul_nonneg (amp_pos p).le (hn (s.cut (n+2))),
        mul_nonneg (amp_pos p).le (hn (s.cut (n+3)))]
    exact ((min_lt_iff.mp hv).resolve_right (lt_irrefl _)).le
  refine ⟨hl,fun n => ?_⟩
  simpa only [fourSum,cappedCost,min_eq_left (hl _)] using hs n

end Separation.Square.InfiniteJumps.Grid
