import Jammed.VacancyBalance
import Jammed.GeneralIsolation

/-! # Geometric feasibility and full jamming of the vacancy family -/

noncomputable section
namespace Jammed.Vacancy
open Finset

variable {d m : ℕ} {D : Finset (Point d)} {p q : Point d} {i j : Fin d} {a b : ℤ}

abbrev Site (m : ℕ) (D : Finset (Point d)) := ↥(full d m \ D)

def centres (m : ℕ) (D : Finset (Point d)) (p : Site m D) (i : Fin d) : ℝ := (p.val i : ℝ)

private lemma parity_square (x : ℤ) : x^2 % 2 = x % 2 := by
  rw [sq, Int.mul_emod]
  rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with h | h <;> rw [h] <;> decide

theorem lattice_gap (hp : p ∈ full d m) (hq : q ∈ full d m) (hne : p ≠ q) :
    2 ≤ ∑ z, (p z - q z)^2 := by
  have hpar : (∑ z, (p z - q z)^2) % 2 = 0 := by
    rw [sum_int_mod]
    simp only [parity_square]
    rw [← sum_int_mod, sum_sub_distrib]
    have := (mem_full.mp hp).2
    have := (mem_full.mp hq).2
    omega
  have hpos : 0 < ∑ z, (p z - q z)^2 := by
    obtain ⟨z, hz⟩ := Function.ne_iff.mp hne
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨z, mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr hz)⟩
  omega

/-- No squared separation below two is possible, irrespective of the deletions. -/
theorem feasible (m : ℕ) (D : Finset (Point d)) :
    Jammed.Feasible m 2 (centres m D) := by
  constructor
  · intro p i
    have h := (mem_full.mp (mem_sdiff.mp p.property).1).1 i
    unfold centres
    exact_mod_cast h
  intro p q hpq
  have h := lattice_gap (mem_sdiff.mp p.property).1 (mem_sdiff.mp q.property).1
    (fun h => hpq (Subtype.ext h))
  unfold Jammed.DistSq centres
  exact_mod_cast h

private lemma displacement (p : Point d) (i j : Fin d) (a b : ℤ) (z : Fin d) :
    ((step p i j a b z : ℤ) : ℝ) - p z =
      (if z = i then (a:ℝ) else 0) + (if z = j then (b:ℝ) else 0) := by
  unfold step
  split_ifs <;> push_cast <;> ring

private lemma contact (hp : p ∈ full d m \ D) (hij : i ≠ j) (ha : sign a) (hb : sign b)
    (hq : step p i j a b ∈ full d m \ D) :
    Jammed.DistSq (centres m D) ⟨_,hq⟩ ⟨_,hp⟩ = 2 := by
  have h (z : Fin d) :
      (((step p i j a b z : ℤ) : ℝ) - p z)^2 =
        (if z = i then (1:ℝ) else 0) + (if z = j then (1:ℝ) else 0) := by
    rw [displacement]
    by_cases hzi : z = i
    · subst z
      rcases ha with rfl | rfl <;> simp [hij]
    by_cases hzj : z = j
    · subst z
      rcases hb with rfl | rfl <;> simp [hzi]
    simp [hzi,hzj]
  simp only [Jammed.DistSq, centres, h, sum_add_distrib]
  norm_num

private def extend (v : Site m D → Fin d → ℝ) : Velocity d :=
  fun p => if hp : p ∈ full d m \ D then v ⟨p,hp⟩ else 0

private lemma projection (v : Site m D → Fin d → ℝ)
    (hp : p ∈ full d m \ D) (hq : step p i j a b ∈ full d m \ D) :
    Jammed.PairRate (centres m D) v ⟨_,hq⟩ ⟨_,hp⟩ = rate (extend v) p i j a b := by
  simp only [Jammed.PairRate, centres, displacement, add_mul, ite_mul, zero_mul,
    sum_add_distrib, sum_ite_eq', mem_univ, if_true, rate, proj, extend, dif_pos hp, dif_pos hq]
  ring

private lemma restrict_rows {v : Site m D → Fin d → ℝ}
    (hv : Jammed.Motion m 2 (centres m D) v) : Rows m D (extend v) := by
  constructor
  · intro p _ i he
    unfold extend
    split
    · apply hv.lo
      simp [centres, he]
    exact le_rfl
  · intro p _ i he
    unfold extend
    split
    · apply hv.hi
      simp [centres, he]
    exact le_rfl
  intro p hp i j hij a b ha hb hq
  rw [← projection v hp hq]
  have he := contact hp hij ha hb hq
  apply hv.pair _ _ _ he
  intro hh
  rw [hh] at he
  simp [Jammed.DistSq] at he

/-- Full fixed-box rigidity in every dimension at least three, allowing any
independent set of vacancies outside the two-unit boundary margin. -/
theorem rigid (hd : 3 ≤ d) (hm : 1 ≤ m) (C : Independent m D) :
    Jammed.Rigid m 2 (centres m D) := by
  intro v hv p i
  have h := Rows.fixed hd hm C (restrict_rows hv) p.val p.property i
  simpa only [extend, dif_pos p.property] using h

theorem isolated (hd : 3 ≤ d) (hm : 1 ≤ m) (C : Independent m D) :
    Jammed.Isolated m 2 (centres m D) :=
  (rigid hd hm C).isolated

end Jammed.Vacancy
