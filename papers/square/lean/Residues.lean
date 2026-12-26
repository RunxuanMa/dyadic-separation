import Curvature

/-! Summation by parts and evaluation at the two lifts of a phase. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset

def residues (n : ℤ) := Icc 0 (n-1)

lemma mem_res {n i : ℤ} : i ∈ residues n ↔ 0 ≤ i ∧ i < n := by
  rw [residues,mem_Icc]; omega

lemma res_emod {n : ℤ} (hn : 0 < n) (i : ℤ) : i%n ∈ residues n :=
  mem_res.mpr ⟨Int.emod_nonneg _ hn.ne',Int.emod_lt_of_pos _ hn⟩

lemma res_card {n : ℤ} (hn : 0 < n) : ((residues n).card:ℝ) = n := by
  unfold residues
  rw [card_line (by omega),Int.cast_sub,Int.cast_one]; ring

lemma Cyclic.mod {p : ℤ} {f : ℤ → ℝ} (h : Cyclic p f) (i : ℤ) : f (i%p) = f i :=
  h _ _ ⟨-(i/p),by linarith [Int.emod_add_mul_ediv i p]⟩

lemma sum_shift {p : ℤ} (hp : 0 < p) {f : ℤ → ℝ} (hf : Cyclic p f) (a : ℤ) :
    ∑ i ∈ residues p, f (i+a) = ∑ i ∈ residues p, f i := by
  refine sum_bij' (fun i _ => (i+a)%p) (fun i _ => (i-a)%p)
    (fun i _ => res_emod hp _) (fun i _ => res_emod hp _) ?_ ?_ (fun i _ => (hf.mod _).symm)
  · intro i hi; rw [mem_res] at hi
    change ((i+a)%p-a)%p = i
    rw [show (i+a)%p-a = i+p*(-((i+a)/p)) by linarith [Int.emod_add_mul_ediv (i+a) p],
      Int.add_mul_emod_self_left,Int.emod_eq_of_lt hi.1 hi.2]
  · intro i hi; rw [mem_res] at hi
    change ((i-a)%p+a)%p = i
    rw [show (i-a)%p+a = i+p*(-((i-a)/p)) by linarith [Int.emod_add_mul_ediv (i-a) p],
      Int.add_mul_emod_self_left,Int.emod_eq_of_lt hi.1 hi.2]

lemma summation_parts {p : ℤ} (hp : 0 < p) {f g : ℤ → ℝ}
    (hf : Cyclic p f) (hg : Cyclic p g) :
    ∑ i ∈ residues p, (f (i+1)-f i)*g i =
      ∑ i ∈ residues p, f i*(g (i-1)-g i) := by
  have h : Cyclic p (fun i => f i * g (i-1)) := by
    intro i l hi
    dsimp
    rw [hf _ _ hi,hg (i-1) (l-1) (by rwa [sub_sub_sub_cancel_right])]
  have he := sum_shift hp h 1
  simp only [add_sub_cancel_right] at he
  simp only [sub_mul,mul_sub,sum_sub_distrib,he]

lemma sum_residue {p : ℤ} (hp : 0 < p) {f : ℤ → ℝ} (hf : Cyclic p f) (z : ℤ) :
    ∑ i ∈ residues p, (if p ∣ z-i then f i else 0) = f z := by
  rw [sum_eq_single_of_mem (z%p) (res_emod hp _)]
  · rw [if_pos (show p ∣ z-z%p from ⟨z/p,by linarith [Int.emod_add_mul_ediv z p]⟩),hf.mod]
  intro i hi hn
  rw [mem_res] at hi
  refine if_neg fun h => hn ?_
  exact (Int.emod_eq_of_lt hi.1 hi.2).symm.trans
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)).symm

variable {j : ℕ}

lemma p_pos (j : ℕ) : 0 < P j := by unfold P; exact_mod_cast period_pos j

lemma split_dvd (j : ℕ) (s : ℤ) :
    P j/2 ∣ s ↔ P j ∣ s ∨ P j ∣ s+P j/2 := by
  constructor
  · rintro ⟨a,ha⟩
    rcases Int.even_or_odd a with ⟨q,hq⟩|⟨q,hq⟩
    · left; exact ⟨q,by rw [ha,hq]; linarith [congrArg (· * q) (twice_half j)]⟩
    · right; refine ⟨q+1,?_⟩
      rw [ha,hq]; linarith [congrArg (· * q) (twice_half j),twice_half j]
  · rintro (⟨a,ha⟩|⟨a,ha⟩)
    · exact ⟨2*a,by linarith [congrArg (· * a) (twice_half j)]⟩
    · exact ⟨2*a-1,by linarith [congrArg (· * a) (twice_half j)]⟩

lemma half_not (j : ℕ) : ¬ P j ∣ P j/2 := by
  have := p_pos j
  have := twice_half j
  rw [Int.dvd_iff_emod_eq_zero,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

lemma sum_half {f : ℤ → ℝ} (hf : Cyclic (P j) f) (z : ℤ) :
    ∑ i ∈ residues (P j), (if P j/2 ∣ z-i then f i else 0) =
      f z + f (z+P j/2) := by
  rw [← sum_residue (p_pos j) hf z,← sum_residue (p_pos j) hf (z+P j/2),← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [split_dvd,show z+P j/2-i = z-i+P j/2 by ring]
  by_cases h : P j ∣ z-i
  · have h' : ¬ P j ∣ z-i+P j/2 := fun ha => half_not j ((dvd_add_right h).mp ha)
    simp [h,h']
  simp [h]

end Separation.Square.InfiniteJumps.Grid
