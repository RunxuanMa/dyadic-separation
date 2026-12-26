import Jammed.Surd
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Positivity

/-! # A one-sided arithmetic mesh for the extended arrays

The positive root H = 2 + √3 and its reciprocal α = 2 - √3 give an
integer recurrence. The numerator of each rational approximant to α
is its own inverse modulo the denominator. Thus each strip of the
rational mesh has an explicit one-sided representative.
-/

noncomputable section
namespace Jammed.Plane.Refinement

def alpha : ℝ := 2-r
def width (m p : ℕ) : ℝ := m + alpha*p

theorem alpha_pos : 0 < alpha := sub_pos.mpr r_hi
theorem alpha_lt_one : alpha < 1 := by unfold alpha; linarith only [r_lo]

/-- Consecutive denominators in the recurrence with initial terms 0,1. -/
structure Pell (e D : ℕ) : Prop where
  pos : 0 < D
  le : e ≤ D
  eq : e^2 + D^2 = 4*e*D + 1

theorem Pell.next {e D : ℕ} (h : Pell e D) : Pell D (4*D-e) := by
  have he := h.le
  have hd := h.pos
  have hsum : 4*D-e+e = 4*D := by omega
  refine ⟨by omega,by omega,?_⟩
  nlinarith only [h.eq,congrArg (fun a => a * e) hsum,congrArg (fun a => a * (4*D-e)) hsum]

private theorem scale_nat (K : ℕ) (hk : 1 ≤ K) :
    ∃ e D : ℕ, Pell e D ∧ D ≤ K ∧ K < 4*D := by
  induction K with
  | zero => omega
  | succ k ih =>
    by_cases hzero : k = 0
    · subst k
      exact ⟨0,1,⟨by decide,by decide,by decide⟩,by decide,by decide⟩
    obtain ⟨e,D,h,h₁,h₂⟩ := ih (by omega)
    by_cases hlt : k+1 < 4*D
    · exact ⟨e,D,h,by omega,hlt⟩
    have he := h.le
    have hd := h.pos
    exact ⟨D,4*D-e,h.next,by omega,by omega⟩

theorem scale {t : ℝ} (ht : 1 ≤ t) :
    ∃ e D : ℕ, Pell e D ∧ (D:ℝ) ≤ t ∧ t < 4*D := by
  have hn : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht)
  obtain ⟨e,D,h,h₁,h₂⟩ := scale_nat _ hn
  refine ⟨e,D,h,(Nat.cast_le.mpr h₁).trans (Nat.floor_le (by linarith only [ht])),?_⟩
  exact (Nat.lt_floor_add_one t).trans_le (by exact_mod_cast h₂)

/-- The rational approximation is from below and its residual after
multiplication by D is at most 1 / D. -/
theorem Pell.error {e D : ℕ} (h : Pell e D) :
    0 < (D:ℝ)*alpha-e ∧ ((D:ℝ)*alpha-e)*D ≤ 1 := by
  have he : (e:ℝ) ≤ D := by exact_mod_cast h.le
  have hd : 0 < (D:ℝ) := by exact_mod_cast h.pos
  have hn : (e:ℝ)^2 + (D:ℝ)^2 = 4*(e:ℝ)*D + 1 := by exact_mod_cast h.eq
  have ht : (D:ℝ) ≤ D*(2+r)-e := by linarith only [he,mul_pos hd r_pos]
  have hmul : ((D:ℝ)*alpha-e)*(D*(2+r)-e) = 1 := by
    unfold alpha
    linear_combination hn - (D:ℝ)^2 * r_sq
  have hpos := pos_of_mul_pos_left (hmul.symm ▸ zero_lt_one :
    0 < ((D:ℝ)*alpha-e)*(D*(2+r)-e)) (hd.le.trans ht)
  exact ⟨hpos,(mul_le_mul_of_nonneg_left ht hpos.le).trans_eq hmul⟩

theorem Pell.inverse {e D : ℕ} (h : Pell e D) : e*e ≡ 1 [MOD D] := by
  have he : e*e + D*D = 1 + 4*e*D := by linarith only [h.eq]
  unfold Nat.ModEq
  rw [← Nat.add_mul_mod_self_right (e*e) D D,he,Nat.add_mul_mod_self_right]

/-- The strip indexed by k is realized with p below the denominator.
The bound k ≥ D² ensures a nonnegative first coordinate. -/
theorem Pell.strip {e D : ℕ} (h : Pell e D) {k : ℕ} (hk : D^2 ≤ k) :
    ∃ m p : ℕ, p < D ∧ (k:ℝ) ≤ D*width m p ∧ D*width m p < (k:ℝ)+1 := by
  let p := (e*k)%D
  have hp : p < D := Nat.mod_lt _ h.pos
  have hcon : e*p ≡ k [MOD D] := by
    calc
      e*p ≡ e*(e*k) [MOD D] := (Nat.mod_modEq (e*k) D).mul_left e
      _ = e*e*k := (mul_assoc e e k).symm
      _ ≡ 1*k [MOD D] := h.inverse.mul_right k
      _ = k := one_mul k
  have hle : e*p ≤ k := (Nat.mul_le_mul h.le hp.le).trans (by rwa [← sq])
  obtain ⟨m,hm⟩ := (Nat.modEq_iff_dvd' hle).mp hcon
  have hsum : (k:ℝ) = D*(m:ℝ) + e*p := by
    exact_mod_cast show k = D*m + e*p by omega
  have hp' : (p:ℝ) < D := by exact_mod_cast hp
  obtain ⟨h₁,h₂⟩ := h.error
  have hsmall := (mul_lt_mul_of_pos_left hp' h₁).trans_le h₂
  have hlarge := mul_nonneg h₁.le (Nat.cast_nonneg p)
  refine ⟨m,p,hp,?_,?_⟩ <;> unfold width <;> linarith only [hsum,hsmall,hlarge]

end Jammed.Plane.Refinement
