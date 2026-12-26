import TailMass

/-! An inverse distance estimate and the total first moment at the four centers. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {s : Stairs j} {B b D ε : ℝ}
variable {i l : ℤ}

def bandMass (s : Stairs j) (r i : ℤ) := (s.q (i+r):ℝ)-s.q (i-r)

lemma band_per (s : Stairs j) (r : ℤ) : Cyclic (P j) (bandMass s r) := by
  rintro i l ⟨z,hz⟩
  unfold bandMass
  rw [show i=l+P j*z by linarith,add_right_comm,add_sub_right_comm,s.period,s.period]
  push_cast; ring

lemma band_sum (s : Stairs j) (r : ℤ) : phaseMass j (bandMass s r) = 8*r := by
  have h := mul_left_cancel₀ (real_period j).ne' (s.diff_sum r (-r))
  simp only [← sub_eq_add_neg,Int.cast_neg] at h
  unfold phaseMass bandMass; linarith

lemma band_nn (s : Stairs j) (hl : 0 ≤ l) (i : ℤ) : 0 ≤ bandMass s l i :=
  sub_nonneg.mpr (by exact_mod_cast s.mono (show i-l ≤ i+l by omega))

lemma band_one (hl : 0 ≤ l) (hi : ¬ Interior s l i) : 1 ≤ bandMass s l i := by
  have ht := s.mono (show i-l ≤ i+l by omega)
  have hh : s.q (i-l) ≠ s.q (i+l) := fun he => hi (interior_of_equal hl he)
  unfold bandMass
  exact_mod_cast (show 1 ≤ s.q (i+l)-s.q (i-l) by omega)

namespace Scale
variable (h : Scale p B f b s D)
include h

lemma total_rem : ∑ i ∈ residues (P j), |remMass p f b s i| ≤ 3000*D*P j + 160 := by
  have hh (i : ℤ) : |remMass p f b s i| ≤ tailMass p f b s D i + 5*bandMass s 4 i := by
    by_cases hi : Interior s 4 i
    · linarith [h.tail_bound hi,band_nn s (by decide : (0:ℤ) ≤ 4) i]
    linarith [h.cap i,h.tail_nn i,band_one (by decide) hi]
  apply (sum_le_sum (fun i _ => hh i)).trans
  rw [sum_add_distrib,← mul_sum]
  have ht := h.tail_sum; have ha := band_sum s 4
  unfold phaseMass at ht ha
  rw [Int.cast_ofNat] at ha
  linarith

lemma tail_point (hl : 0 < l) (hu : l ≤ P j) (hi : Interior s (l+4) i) :
    (l:ℝ)*|remMass p f b s i| ≤ 3002*D*P j := by
  have he (r : ℤ) (hr : -l ≤ r ∧ r ≤ l) : |remMass p f b s (i+r)| ≤
      tailMass p f b s D (i+r) := h.tail_bound (hi.slide (by decide) (by omega))
  have hn (m : ℤ) : ∃ x, m ≤ x ∧ x < m+l ∧ (l:ℝ)*tailMass p f b s D x ≤ 3000*D*P j := by
    have hp := (segment_dom h.tail_per h.tail_nn m hu).trans h.tail_sum
    have ht : (0:ℝ) < l := by exact_mod_cast hl
    have ha : segment m l (tailMass p f b s D) ≤
        ∑ _ ∈ residues l, 3000*D*P j/l := by
      rw [sum_const,nsmul_eq_mul,res_card hl,mul_div_cancel₀ _ ht.ne']
      exact hp
    obtain ⟨a,ha',hh⟩ := exists_le_of_sum_le ⟨_,res_emod hl 0⟩ ha
    rw [mem_res] at ha'
    exact ⟨m+a,by omega,by omega,by rw [mul_comm]; exact (le_div_iff₀ ht).mp hh⟩
  obtain ⟨x,hx,hx',ha⟩ := hn (i-l)
  obtain ⟨y,hy,hy',hb⟩ := hn i
  have hc (a : ℤ) (hu : i-l ≤ a ∧ a ≤ i+l) :
      s.q a = s.q i ∧ |remMass p f b s a| ≤ tailMass p f b s D a := by
    simpa using And.intro (hi.level (u := a-i) (by omega)) (he (a-i) (by omega))
  obtain ⟨he₁,h₁⟩ := hc x (by omega)
  obtain ⟨he₂,h₂⟩ := hc y (by omega)
  have h₃ := h.drop (i := x) (l := i) (by omega) (by omega) he₁
  have h₄ := h.drop (i := i) (l := y) hy (by omega) he₂.symm
  have h₅ := mul_le_mul_of_nonneg_left (by exact_mod_cast hu : (l:ℝ) ≤ P j) h.nn
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  rw [← abs_of_pos hl',← abs_mul,abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_left (show -tailMass p f b s D x - 2*D ≤ remMass p f b s i
      by linarith [abs_le.mp h₁]) hl'.le]
  linarith [mul_le_mul_of_nonneg_left (show remMass p f b s i ≤ tailMass p f b s D y + 2*D
    by linarith [abs_le.mp h₂]) hl'.le]

end Scale

end Separation.Square.InfiniteJumps.Grid
