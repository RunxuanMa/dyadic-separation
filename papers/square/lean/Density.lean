import Residues

/-! Representation of any odd periodic displacement by the four-wave trials. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset
variable {j : ℕ} {f : ℤ → ℝ}

def density (p : Params j) (f : ℤ → ℝ) (i : ℤ) := (f (i+1)-f i) + 4*p.A*rate j

lemma density_sum (hj : 3 ≤ j) (p : Params j) (hf : Cyclic (P j) f) :
    ∑ i ∈ residues (P j), density p f i = 4*p.A := by
  simp only [density,sum_add_distrib,sum_sub_distrib,sum_shift (p_pos j) hf 1,sub_self,
    zero_add,sum_const,nsmul_eq_mul,res_card (p_pos j)]
  linarith [congrArg (fun x => 4*p.A*x) (mul_rate hj)]

lemma wave_per (j : ℕ) (z : ℤ) : Cyclic (P j) (fun i => wave j (z-i)) := by
  rintro i l ⟨a,ha⟩
  dsimp
  have he : z-i = z-l+P j/2*(-2*a) := by
    linarith [congrArg (· * a) (twice_half j)]
  rw [he,wave_period]

lemma wave_step (hj : 3 ≤ j) (u : ℤ) :
    wave j (u+1) - wave j u = 2*rate j - if P j/2 ∣ u then 1 else 0 := by
  have hh : 1 < P j/2 := by have := geom_bounds hj; omega
  have hz : 0 < P j/2 := by omega
  have h := remainder_step (by decide : (0:ℤ) < 1) hh (u-1)
  rw [sub_add_cancel] at h
  have h₁ := Int.emod_nonneg (u-1) hz.ne'
  have h₂ := Int.emod_lt_of_pos (u-1) hz
  have h₃ := Int.emod_nonneg u hz.ne'
  unfold wave
  rw [add_sub_cancel_right]
  split
  next he =>
    rw [Int.dvd_iff_emod_eq_zero] at he
    have ht : tooth (P j/2) u = tooth (P j/2) (u-1) - 2 + P j := by
      have := twice_half j; unfold tooth; omega
    rw [ht,Int.cast_add,Int.cast_sub,Int.cast_ofNat]; linarith [mul_rate hj]
  next he =>
    rw [Int.dvd_iff_emod_eq_zero] at he
    have ht : tooth (P j/2) u = tooth (P j/2) (u-1)-2 := by unfold tooth; omega
    rw [ht,Int.cast_sub,Int.cast_ofNat]; ring

lemma wave_primitive (hj : 3 ≤ j) (hf : Cyclic (P j) f) (z : ℤ) :
    ∑ i ∈ residues (P j), (f (i+1)-f i)*wave j (z-i) =
    (∑ i ∈ residues (P j), f i)*(2*rate j) - (f z + f (z+P j/2)) := by
  rw [summation_parts (p_pos j) hf (wave_per j z),← sum_half hf,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [show z-(i-1)=z-i+1 by ring,wave_step hj]
  split <;> ring

lemma four_per_index (j : ℕ) (A : ℝ) (z : ℤ) :
    Cyclic (P j) (fun i => fourWave j A i z) := by
  rintro i l ⟨a,ha⟩
  dsimp only [fourWave,teeth,tooth]
  have h₁ : z-i-1 = z-l-1+P j/2*(-2*a) := by
    linarith [congrArg (· * a) (twice_half j)]
  have h₂ : z+i = z+l+P j/2*(2*a) := by
    linarith [congrArg (· * a) (twice_half j)]
  rw [h₁,h₂,Int.add_mul_emod_self_left,Int.add_mul_emod_self_left]

lemma four_sum_zero (hj : 3 ≤ j) (A : ℝ) (z : ℤ) :
    ∑ i ∈ residues (P j), fourWave j A i z = 0 := by
  have h := sum_shift (p_pos j) (wave_per j z) (2*z)
  simp only [show ∀ i, z-(i+2*z) = -z-i by intro i; ring] at h
  simp only [wave_eq hj,← mul_sum,sum_sub_distrib,h,sub_self,mul_zero]

theorem density_four (hj : 3 ≤ j) (p : Params j) (hf : Cyclic (P j) f)
    (ho : ∀ z, f (-z) = -f z) (z : ℤ) :
    ∑ i ∈ residues (P j), density p f i * fourWave j p.A i z =
      2*p.A*(f z + f (z+P j/2)) := by
  have he : f (-z+P j/2) = -f (z+P j/2) := by
    rw [← ho]; exact hf _ _ ⟨1,by linarith [twice_half j]⟩
  simp only [density,add_mul,sum_add_distrib,← mul_sum (s := residues (P j))
    (a := 4*p.A*rate j),four_sum_zero hj,mul_zero,add_zero]
  simp only [wave_eq hj,← mul_assoc,mul_sub,sum_sub_distrib]
  have h (u : ℤ) : ∑ i ∈ residues (P j), (f (i+1)-f i)*p.A*wave j (u-i) =
      p.A * ((∑ i ∈ residues (P j), f i)*(2*rate j) - (f u + f (u+P j/2))) := by
    rw [← wave_primitive hj hf,mul_sum]
    exact sum_congr rfl (fun i _ => by ring)
  rw [h,h,he,ho]; ring

end Separation.Square.InfiniteJumps.Grid
