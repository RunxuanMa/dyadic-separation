import SampleReturn

/-! Total residual away from the four immediate transition neighborhoods. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {s : Stairs j} {B b D ε : ℝ}
variable {i l : ℤ}

lemma segment_sum (hf : Cyclic (P j) f) (a : ℤ) (hl : 0 < l) :
    ∑ i ∈ residues (P j), segment (i+a) l f = l*phaseMass j f := by
  unfold segment
  rw [sum_comm]
  simp only [add_assoc,sum_shift (p_pos j) hf,sum_const,nsmul_eq_mul,res_card hl,phaseMass]

lemma segment_pos (hf : ∀ i, 0 ≤ f i) (m l : ℤ) : 0 ≤ segment m l f :=
  sum_nonneg fun _ _ => hf _

lemma segment_one (hf : ∀ i, 0 ≤ f i) {m : ℤ} (hl : m ≤ i) (hu : i < m+l) :
    f i ≤ segment m l f := by
  simpa only [add_sub_cancel] using single_le_sum (f := fun r => f (m+r))
    (fun _ _ => hf _) (show i-m ∈ residues l from mem_res.mpr (by omega))

def tailMass (p : Params j) (f : ℤ → ℝ) (b : ℝ) (s : Stairs j) (D : ℝ) (i : ℤ) :=
  4*D + 2*segment (i+(-4)) 9 (quad j (sampleCost p f b s D))

namespace Scale
variable (h : Scale p B f b s D)
include h

lemma tail_sum : phaseMass j (tailMass p f b s D) ≤ 3000*D*P j := by
  have hp := real_period j
  unfold phaseMass tailMass
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,res_card (p_pos j),← mul_sum,
    segment_sum (quad_per h.sample_per) _ (by decide),quad_sum h.sample_per,Int.cast_ofNat]
  linarith [h.sample_total,mul_nonneg h.nn hp.le]

lemma tail_per : Cyclic (P j) (tailMass p f b s D) := by
  intro i l hi
  unfold tailMass segment
  congr 2
  refine sum_congr rfl fun r _ => quad_per h.sample_per _ _ ?_
  rwa [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]

lemma quad_sample_nn (i : ℤ) : 0 ≤ quad j (sampleCost p f b s D) i := by
  have hd := h.nn
  unfold quad sampleCost lossFall deficit
  have := real_period j
  positivity

lemma tail_nn (i : ℤ) : 0 ≤ tailMass p f b s D i :=
  add_nonneg (mul_nonneg (by norm_num) h.nn)
    (mul_nonneg (by norm_num) (segment_pos h.quad_sample_nn _ _))

lemma tail_bound (hi : Interior s 4 i) : |remMass p f b s i| ≤ tailMass p f b s D i := by
  obtain ⟨x,hx,hx',ha⟩ := h.spaced.short_hit (i-4)
  obtain ⟨y,hy,hy',hb⟩ := h.spaced.short_hit i
  have ht := h.spaced.len; have := h.spaced.many
  have he (l : ℤ) (hl : i-4 ≤ l) (hu : l ≤ i+4) : s.q l = s.q i := by
    simpa using hi.level (u := l-i) (by omega)
  have h₁ := h.drop (i := x) (l := i) (by omega) (by omega) (he x hx (by omega))
  have h₂ := h.drop (i := i) (l := y) hy (by omega) (he y (by omega) hy').symm
  have hh (l : ℤ) (hl : i-4 ≤ l) (hu : l ≤ i+4) :=
    segment_one h.quad_sample_nn (i := l) (m := i+(-4)) (l := 9) (by omega) (by omega)
  unfold tailMass; rw [abs_le]
  exact ⟨by linarith [hh x hx (by omega),(abs_le.mp (h.sample_return ha)).1],
    by linarith [hh y (by omega) hy',(abs_le.mp (h.sample_return hb)).2]⟩
end Scale

end Separation.Square.InfiniteJumps.Grid
