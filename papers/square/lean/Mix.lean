import Probe

/-! Uniform quantitative mixing for the conjugate phase and slowly varying weights. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter

def stepPair (j : ℕ) (r s : ℤ) := (r = 1 ∧ s = Y j) ∨ (r = X j ∧ s = X j)

variable {j B : ℕ} {ε S : ℝ} {r s : ℤ} {w g : ℤ → ℝ}

lemma stepPair.conjugate (hs : stepPair j r s) : P j ∣ s - Y j*r := by
  rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp
  refine ⟨-(2*(L j:ℤ)*H j),?_⟩
  rw [← diag_step]; linarith [involution j]

lemma stepPair.cover (hs : stepPair j r s) (h : Cover j B (ε/4))
    (hb : 2*(B:ℝ) ≤ ε/4*P j) (t t' : ℤ) :
    ∃ d z u : ℤ, t' = t+d*s+P j*z+u ∧ |d| ≤ B ∧ 0 ≤ u ∧ (u:ℝ) ≤ ε/2*P j := by
  obtain ⟨d,z,u,he,hd,hu,hu'⟩ := h (t+B) t'
  have hd' : (d:ℝ) ≤ B := by exact_mod_cast (le_trans (le_abs_self d) hd)
  rw [abs_le] at hd
  rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨d,z,u+B+d,?_,abs_le.mpr hd,by omega,?_⟩
    · rw [← diag_step] at he; linarith
    · simp only [Int.cast_add,Int.cast_natCast] at hb hu' ⊢; linarith [Nat.cast_nonneg (α := ℝ) B]
  refine ⟨d,z,u+B,by linarith,abs_le.mpr hd,by omega,?_⟩
  simp only [Int.cast_add,Int.cast_natCast] at hb hu' ⊢; linarith [Nat.cast_nonneg (α := ℝ) B]

def MixedAt (j : ℕ) (w : ℤ → ℝ) (S ε : ℝ) : Prop :=
  ∀ g : ℤ → ℝ, Cyclic (P j) g →
    |(P j:ℝ)*(∑ i ∈ residues (P j), w i*g (Y j*i)) - phaseMass j w * phaseMass j g| ≤
      phaseTV j g * (ε*(P j:ℝ)*S)

lemma probe_swing (hs : stepPair j r s) (h : Cover j B (ε/4))
    (hb : 2*(B:ℝ) ≤ ε/4*P j) (hw : ∀ i, 0 ≤ w i) (hp : Cyclic (P j) w)
    (hm : phaseMass j w ≤ S) (hd : (B:ℝ)*phaseDrift j w r ≤ ε/2*S) (t t' : ℤ) :
    probe j w t' - probe j w t ≤ ε*(P j:ℝ)*S := by
  obtain ⟨d,z,u,he,hd',hu,hu'⟩ := hs.cover h hb t t'
  have hz : (0:ℝ) ≤ P j := by exact_mod_cast (p_pos j).le
  have ha := iterate_shift _ _ _ (probe_translate hp hs.conjugate) t d
  have hl := probe_le hw j (t+d*s+P j*z) hu
  have he' : probe j w (t+d*s+P j*z) = probe j w (t+d*s) :=
    probe_cyclic j w _ _ ⟨z,by ring⟩
  rw [← he,he'] at hl
  have hv : 0 ≤ phaseDrift j w r := sum_nonneg fun _ _ => abs_nonneg _
  have hn : 0 ≤ phaseMass j w := sum_nonneg fun _ _ => hw _
  have h₀ := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (show |(d:ℝ)| ≤ B by exact_mod_cast hd') hv).trans hd) hz
  linarith [(abs_le.mp ha).2,mul_le_mul hm hu' (show (0:ℝ) ≤ u by exact_mod_cast hu)
    (hn.trans hm)]

theorem mix_eventually (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ j in atTop, ∀ (r s : ℤ) (w : ℤ → ℝ) (S : ℝ),
      stepPair j r s → (∀ i, 0 ≤ w i) → Cyclic (P j) w → phaseMass j w ≤ S →
      phaseDrift j w r ≤ η*S → MixedAt j w S ε := by
  obtain ⟨B,h⟩ := phase_cover (show 0 < ε/4 by positivity)
  refine ⟨(ε/2)/((B:ℝ)+1),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 3,h,
    absorb_period (2*(B:ℝ)) (show 0 < ε/4 by positivity)] with j hj hc hb
  intro r s w S hs hw hp hm hd g hg
  have h₀ : (B:ℝ)*phaseDrift j w r ≤ ε/2*S := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hd
    linarith [show 0 ≤ phaseDrift j w r from sum_nonneg fun _ _ => abs_nonneg _]
  have hh := probe_swing hs hc hb hw hp hm h₀
  rw [← probe_identity hj hg,phaseTV,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hh i 0],hh 0 i⟩) (abs_nonneg _)

end Separation.Square.InfiniteJumps.Grid
