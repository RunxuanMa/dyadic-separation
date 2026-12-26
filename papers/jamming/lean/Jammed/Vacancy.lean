import Jammed.VacancyEight
import Jammed.GeneralCounting

/-! # Growth in every fixed dimension at least three

The lower bound counts strict local maxima modulo the full signed permutation
action. The upper bound uses the general word encoding. The radius count
allows either strict local maxima or weak local maxima, at exactly n balls.
-/

noncomputable section
namespace Jammed.Vacancy
open Filter

variable {d n : ℕ} {c r : ℝ}

/-- Equivalence under permutations and reflections of the coordinate axes. -/
def orbitRelation (d : ℕ) : Setoid (Configuration d) :=
  ⟨Equivalent, equivalent_equivalence d⟩

/-- Positive radius and unordered set of centres, with named walls. -/
def unordered (d n : ℕ) : Set (ℝ × Configuration d) :=
  {z | 0 < z.1 ∧ StrictSet n z.1 z.2}

/-- Positive radius and unordered set of centres, modulo cube symmetries. -/
def classes (d n : ℕ) : Set (ℝ × Quotient (orbitRelation d)) :=
  (fun z => (z.1, Quotient.mk (orbitRelation d) z.2)) '' unordered d n

def count (d n : ℕ) : ℕ := (classes d n).ncard

private lemma unordered_upper (hd : 0 < d) (hn : 0 < n) :
    (unordered d n).Finite ∧ (unordered d n).ncard ≤ Counting.base d ^ n := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  obtain ⟨hf,hu⟩ := Counting.full_bound (Fin d) hn
  rw [Fintype.card_fin] at hu
  let f (z : ℝ × Configuration d) := (z.1, (z.2 : Set (Fin d → ℝ)))
  have hm : Set.MapsTo f (unordered d n) (Counting.full (Fin d) n) := by
    rintro ⟨r,X⟩ ⟨hr,P,hX,hp,hj⟩
    refine ⟨hr,P,hp,hj,?_⟩
    change Set.range P = (X : Set (Fin d → ℝ))
    change Finset.univ.image P = X at hX
    rw [← hX]
    ext
    simp
  have hi : Set.InjOn f (unordered d n) := by
    intro a _ b _ h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext h₁ (Finset.coe_injective h₂)
  exact ⟨hf.of_injOn hm hi, (Set.ncard_le_ncard_of_injOn f hm hi hf).trans hu⟩

/-- A word of length n suffices even before taking the symmetry quotient. -/
theorem count_upper (hd : 0 < d) (hn : 0 < n) :
    (classes d n).Finite ∧ count d n ≤ Counting.base d ^ n := by
  obtain ⟨hf,hu⟩ := unordered_upper hd hn
  exact ⟨hf.image _, (Set.ncard_image_le hf).trans hu⟩

theorem ManyAt.count_lower (h : ManyAt d n r c) (hd : 0 < d) (hn : 0 < n) :
    Real.exp (c*n) ≤ count d n := by
  obtain ⟨hr,_,S,hS,hs,hc⟩ := h
  apply hc.trans
  apply Nat.cast_le.mpr
  rw [← Set.ncard_coe_finset S]
  let f (X : Configuration d) := (r, Quotient.mk (orbitRelation d) X)
  refine Set.ncard_le_ncard_of_injOn f ?_ ?_ (count_upper hd hn).1
  · intro X hX
    exact ⟨(r,X), ⟨hr, hs X hX⟩, rfl⟩
  · intro X hX Y hY he
    exact hS X hX Y hY (Quotient.exact (congrArg Prod.snd he))

/-- All positive weak local maximum values at exactly n balls. -/
def weak (d n : ℕ) : Set ℝ :=
  {r | 0 < r ∧ ∃ P : Fin n → Fin d → ℝ, Physical.Packing r P ∧ Physical.LocalMaximum r P}

theorem strict_subset_weak (d n : ℕ) : {r | Attained d n r} ⊆ weak d n := by
  rintro r ⟨hr,_,_,P,_,hp,hj⟩
  exact ⟨hr,P,hp,hj.localMaximum⟩

theorem weak_upper (hd : 0 < d) (hn : 0 < n) :
    (weak d n).Finite ∧ (weak d n).ncard ≤ Counting.base d ^ n := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  obtain ⟨hf,hu⟩ := Counting.weakRadii_bound (Fin d) n
  rw [Fintype.card_fin] at hu
  have hs : weak d n ⊆ Counting.weakRadii (Fin d) n := by
    rintro r ⟨hr,P,hp,hj⟩
    exact ⟨hr,Fin n,inferInstance,⟨⟨0,hn⟩⟩,(Fintype.card_fin n).le,P,hp,hj⟩
  exact ⟨hf.subset hs, (Set.ncard_le_ncard hs hf).trans hu⟩

/-- Simultaneous radius bounds at exactly n balls. The lower bound already
holds for interior strict maxima, the upper one even for weak maxima. -/
theorem radii_growth (hd : 3 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      (weak d n).Finite ∧
      c * (n:ℝ)^(1/(d:ℝ)) ≤ ({r | Attained d n r}.ncard:ℝ) ∧
      {r | Attained d n r}.ncard ≤ (weak d n).ncard ∧
      (weak d n).ncard ≤ Counting.base d ^ n := by
  obtain ⟨c,hc,hm⟩ := all_populations hd
  refine ⟨c,hc,?_⟩
  filter_upwards [hm, eventually_gt_atTop 0] with n h hn
  obtain ⟨M,hM,hgood⟩ := h
  obtain ⟨hf,hu⟩ := weak_upper (by omega : 0 < d) hn
  have hs := strict_subset_weak d n
  refine ⟨hf,hM.trans ?_,Set.ncard_le_ncard hs hf,hu⟩
  apply Nat.cast_le.mpr
  rw [← Set.ncard_coe_finset M]
  exact Set.ncard_le_ncard (fun r hr => (hgood r hr).attained) (hf.subset hs)

/-- In a fixed dimension at least three the total number of classes grows
exponentially in n, for all sufficiently large n. -/
theorem count_growth (hd : 3 ≤ d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      Real.exp (c*n) ≤ count d n ∧ (count d n:ℝ) ≤ Real.exp (C*n) := by
  obtain ⟨c,hc,hm⟩ := all_populations hd
  have hp : 0 < (Counting.base d:ℝ) := by unfold Counting.base; positivity
  refine ⟨c,Real.log (Counting.base d + 1),hc,Real.log_pos (by linarith),?_⟩
  filter_upwards [hm, eventually_gt_atTop 0] with n h hn
  obtain ⟨M,hM,hgood⟩ := h
  have hpos : 0 < c * (n:ℝ)^(1/(d:ℝ)) :=
    mul_pos hc (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
  have hnz : 0 < M.card := Nat.cast_pos (α := ℝ) |>.mp (hpos.trans_le hM)
  obtain ⟨r,hr⟩ := Finset.card_pos.mp hnz
  refine ⟨(hgood r hr).count_lower (by omega) hn,?_⟩
  rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by positivity)]
  have hc' := Nat.cast_le (α := ℝ) |>.mpr (count_upper (by omega : 0 < d) hn).2
  rw [Nat.cast_pow] at hc'
  exact hc'.trans (pow_le_pow_left₀ hp.le (le_add_of_nonneg_right zero_le_one) _)

end Jammed.Vacancy
