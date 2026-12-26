import Jammed.GeneralPlane
import Mathlib.Data.Fintype.Sum

/-! # A lower bound on the number of active rows

Each unordered pair is counted once. Wall contacts are distinguished by
the coordinate and the side. With n balls in dimension d a trivial
velocity cone requires at least nd+1 such inequalities.
-/

noncomputable section
namespace Jammed.WallGraph
open Finset Module
open scoped Classical

variable {I A : Type*} [Fintype I] [LinearOrder I] [Fintype A] {W q : ℝ} {x : I → A → ℝ}

abbrev Row (I A : Type*) := (I × I) ⊕ (I × Wall A)

def active (W q : ℝ) (x : I → A → ℝ) : Row I A → Prop
  | .inl e => e.1 < e.2 ∧ DistSq x e.1 e.2 = q
  | .inr e => x e.1 e.2.1 = side W e.2.2

def rows (W q : ℝ) (x : I → A → ℝ) : Finset (Row I A) := univ.filter (active W q x)

@[simp] theorem mem_rows (b : Row I A) : b ∈ rows W q x ↔ active W q x b := by
  simp [rows]

def evaluate (x v : I → A → ℝ) : Row I A → ℝ
  | .inl e => PairRate x v e.1 e.2
  | .inr e => if e.2.2 then -v e.1 e.2.1 else v e.1 e.2.1

def rates (W q : ℝ) (x : I → A → ℝ) : (I → A → ℝ) →ₗ[ℝ] (rows W q x → ℝ) where
  toFun v b := evaluate x v b.val
  map_add' v w := by
    funext b
    rcases b with ⟨e | e, _⟩
    · simp only [evaluate, PairRate, Pi.add_apply, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    · cases hb : e.2.2 <;> simp [evaluate, hb, add_comm]
  map_smul' c v := by
    funext b
    rcases b with ⟨e | e, _⟩
    · simp only [evaluate, PairRate, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    · cases hb : e.2.2 <;> simp [evaluate, hb]

theorem motion_of_nonneg {v : I → A → ℝ} (h : ∀ b, 0 ≤ rates W q x v b) :
    Motion W q x v := by
  constructor
  · intro i a he
    exact h ⟨.inr (i, a, false), (mem_rows _).mpr he⟩
  · intro i a he
    exact neg_nonneg.mp (h ⟨.inr (i, a, true), (mem_rows _).mpr he⟩)
  · intro i j hij he
    rcases lt_or_gt_of_ne hij with ht | ht
    · exact h ⟨.inl (i, j), (mem_rows _).mpr ⟨ht, he⟩⟩
    · rw [pairRate_swap]
      exact h ⟨.inl (j, i), (mem_rows _).mpr ⟨ht, (distSq_swap x j i).trans he⟩⟩

theorem rates_injective (hr : Rigid W q x) : Function.Injective (rates W q x) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  exact hr.eq_zero (motion_of_nonneg (fun b => (congrFun hv b).ge))

/-- A square matrix could realize the all-positive rate vector. -/
theorem rows_bound [Nonempty I] [Nonempty A] (hr : Rigid W q x) :
    Fintype.card I * Fintype.card A < (rows W q x).card := by
  have hi := rates_injective hr
  have hd : finrank ℝ (I → A → ℝ) = Fintype.card I * Fintype.card A := by
    rw [finrank_pi_fintype]
    simp
  have hc : finrank ℝ (rows W q x → ℝ) = (rows W q x).card := by
    rw [finrank_pi, Fintype.card_coe]
  have hle := LinearMap.finrank_le_finrank_of_injective hi
  rw [hd, hc] at hle
  refine hle.lt_of_ne ?_
  intro he
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hd.trans (he.trans hc.symm))).mp hi
  obtain ⟨v, hv⟩ := hs (fun _ => 1)
  have hz : v = 0 := hr.eq_zero (motion_of_nonneg (by rw [hv]; exact fun _ => zero_le_one))
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (rows W q x).card by
    rw [← he]
    exact Nat.mul_pos Fintype.card_pos Fintype.card_pos)
  rw [hz, map_zero] at hv
  exact zero_ne_one (congrFun hv ⟨b, hb⟩)

end Jammed.WallGraph
