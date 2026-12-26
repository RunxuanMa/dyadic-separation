import SpikePoint

/-! Summing the two endpoint variations bounds the normalization times the period. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {s : Stairs j} {B b D ε : ℝ}
variable {i l : ℤ}

lemma walkVar_sum (hf : Cyclic (P j) f) (a : ℤ) (hl : 0 < l) :
    ∑ i ∈ residues (P j), walkVar f l (i+a) = (l:ℝ)*phaseTV j f :=
  segment_sum (hf.diff 1).absolute a hl

lemma Scale.spike_total (h : Scale p B f b s D) {M T : ℝ} {d J : ℤ}
    (hd : 0 ≤ d) (hj : 1 ≤ J) (hs : Samples j J) (hm : D ≤ M)
    (hc : ∀ i, Interior s d i → |remMass p f b s i| ≤ M)
    (ht : 0 ≤ T) (hu : ∀ i, spike p f D i ≤ T) :
    phaseMass j (spike p f D) ≤ 40*((J:ℝ)+1)*M + 16*T*(d+(J:ℝ)+1) := by
  have hl : 0 < J+1 := by omega
  have hh := sum_le_sum (s := residues (P j)) (fun i _ => h.spike_point hd hj hs hc ht hu i)
  have hw := walkVar_sum (h.trunc_per M) 0 hl
  simp only [add_zero] at hw
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_add_distrib,hw,
    walkVar_sum (h.trunc_per M) _ hl,sum_shift (p_pos j) (band_per s _),
    show ∑ i ∈ residues (P j), bandMass s (d+J+1) i = 8*((d+J+1:ℤ):ℝ) from band_sum s _] at hh
  apply hh.trans
  simp only [Int.cast_add,Int.cast_one]
  linarith [mul_le_mul_of_nonneg_left (h.trunc_variation hm)
    (by have h' : (1:ℝ) ≤ J := by exact_mod_cast hj
        linarith : 0 ≤ (J:ℝ)+1)]

lemma Scale.spike_coarse (h : Scale p B f b s D) {J : ℤ} (hj : 1 ≤ J) (hs : Samples j J) :
    phaseMass j (spike p f D) ≤ 520*((J:ℝ)+1) := by
  have hu (i : ℤ) : spike p f D i ≤ 20 :=
    max_le (by linarith [(h.window_range i).1,h.nn]) (by norm_num)
  apply (h.spike_total (d := 0) le_rfl hj hs (by linarith [h.small] : D ≤ 5)
    (fun i _ => h.cap i) (by norm_num) hu).trans
  rw [Int.cast_zero]; linarith

theorem bounded_scale (B : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ (p : Params j)
    (f : ℤ → ℝ) (b : ℝ) (s : Stairs j) (D : ℝ), Scale p B f b s D → D ≤ scaleLimit →
    D*P j ≤ C := by
  obtain ⟨J,hj,hs⟩ := samples_exist
  have ht : (1:ℝ) ≤ J := by exact_mod_cast hj
  refine ⟨520*((J:ℝ)+1)/fraction,div_nonneg (by linarith) fraction_pos.le,?_⟩
  filter_upwards [hs,spike_large_eventually B] with j ha hh
  intro p f b s D h hd
  rw [le_div_iff₀ fraction_pos]
  linarith [hh p f b s D h hd,h.spike_coarse hj ha]

end Separation.Square.InfiniteJumps.Grid
