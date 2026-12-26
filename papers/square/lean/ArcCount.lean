import FourArc

/-! Exact count of level crossings with a protective margin around each endpoint. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {s : Stairs j} {B b D ε : ℝ}

def crossingCount (s : Stairs j) (i : ℤ) :=
  (s.q (i+overhang j+2*tick j):ℝ)-s.q (i-2*tick j)

lemma Stairs.diff_sum (s : Stairs j) (a b : ℤ) :
    (P j:ℝ)*∑ i ∈ residues (P j), ((s.q (i+a):ℝ)-s.q (i+b)) =
        (P j:ℝ)*(4*((a:ℝ)-b)) := by
  let u (i : ℤ) := (P j:ℝ)*(s.q i:ℝ)-4*i
  have hp : Cyclic (P j) u := by
    rintro i l ⟨z,hz⟩
    unfold u
    rw [show i=l+P j*z by linarith,s.period]
    push_cast; ring
  have he (i : ℤ) : (P j:ℝ)*((s.q (i+a):ℝ)-s.q (i+b)) =
      u (i+a)-u (i+b)+4*((a:ℝ)-b) := by
    unfold u; rw [Int.cast_add,Int.cast_add]; ring
  rw [mul_sum]
  simp only [he,sum_add_distrib,sum_sub_distrib,sum_shift (p_pos j) hp,sum_const,
    nsmul_eq_mul,res_card (p_pos j),sub_self,zero_add]

lemma WellSpaced.cross_mass (h : WellSpaced s) : phaseMass j (crossingCount s) ≤ (P j:ℝ)/2 := by
  have hs := mul_left_cancel₀ (real_period j).ne'
    (s.diff_sum (overhang j+2*tick j) (-(2*tick j)))
  have ht : 8*(overhang j + 4*tick j) ≤ P j := by
    have := h.over; have := h.len; omega
  have ht' : 8*((overhang j:ℝ) + 4*tick j) ≤ P j := by exact_mod_cast ht
  simp only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_neg,← sub_eq_add_neg,
    ← add_assoc] at hs
  unfold phaseMass crossingCount
  linarith

lemma WellSpaced.cross_nn (h : WellSpaced s) (i : ℤ) : 0 ≤ crossingCount s i := by
  have := h.over; have := h.many
  exact sub_nonneg.mpr (by exact_mod_cast s.mono (show i-2*tick j ≤ i+overhang j+2*tick j by omega))

lemma WellSpaced.arc_of_cross (h : WellSpaced s) {i : ℤ} (hi : crossingCount s i < 1) :
    OpenArc s i ∧ Interior s (tick j) i ∧ Interior s (tick j) (i+overhang j) ∧
    s.q (i+overhang j) = s.q i := by
  unfold crossingCount at hi
  have ht := h.over
  have hu := h.many
  have hh : s.q (i+overhang j+2*tick j)-s.q (i-2*tick j) < 1 := by exact_mod_cast hi
  have hl := s.mono (show i-2*tick j ≤ i+overhang j+2*tick j by omega)
  have he := show s.q (i+overhang j+2*tick j) = s.q (i-2*tick j) by omega
  have h₁ := (s.loc (i-2*tick j)).1
  have h₂ := (s.loc (i+overhang j+2*tick j)).2
  rw [he] at h₂
  refine ⟨?_,Interior.of_edges (n := s.q (i-2*tick j)) (by omega) (by omega) (by omega),
    Interior.of_edges (n := s.q (i-2*tick j)) (by omega) (by omega) (by omega),?_⟩
  · unfold OpenArc margin
    exact (s.between (by omega) (by omega) he).trans (s.between (by omega) (by omega) he).symm
  exact (s.between (by omega) (by omega) he).trans (s.between (by omega) (by omega) he).symm

end Separation.Square.InfiniteJumps.Grid
