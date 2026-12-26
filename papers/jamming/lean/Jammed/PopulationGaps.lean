import Jammed.PopulationSlots
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Fin.Basic

/-! # The centered tip patterns of a dodecagon

Keep a fixed numbering 0 through 11. A pattern records its selected tips
in increasing order, with each circular gap between two and five. It is
encoded by the closing gap g, the least selected index j < g and a word
of remaining gaps summing to 12 - g. This counts actual orientations
without dividing by a putative orbit size.
-/

noncomputable section
namespace Jammed.Population.Gaps
open Finset Slots Polynomial

/-- There are k+1 chosen indices. The final inequality wraps to index zero. -/
structure Pattern (k : ℕ) where
  pos : Fin (k+1) → Fin 12
  adjacent : ∀ i : Fin k, (pos i.castSucc).val + 2 ≤ (pos i.succ).val ∧
    (pos i.succ).val ≤ (pos i.castSucc).val + 5
  closing : (pos (Fin.last k)).val + 2 ≤ (pos 0).val + 12 ∧
    (pos 0).val + 12 ≤ (pos (Fin.last k)).val + 5

def step (g : Fin 4) : ℕ := g.val + 2

abbrev Code (k : ℕ) := Σ g : Fin 4, Fin (step g) × Word step k (12 - step g)

variable {k : ℕ}

private def partialSum (f : Fin k → Fin 4) (i : Fin (k+1)) : ℕ :=
  ∑ j : Fin k, if j.val < i.val then step (f j) else 0

private theorem prefix_zero (f : Fin k → Fin 4) : partialSum f 0 = 0 := by
  simp [partialSum]

private theorem prefix_last (f : Fin k → Fin 4) :
    partialSum f (Fin.last k) = ∑ i, step (f i) := by
  apply sum_congr rfl
  intro i _
  exact if_pos i.isLt

private theorem prefix_succ (f : Fin k → Fin 4) (i : Fin k) :
    partialSum f i.succ = partialSum f i.castSucc + step (f i) := by
  have one : (∑ j : Fin k, if i = j then step (f j) else 0) = step (f i) :=
    Fintype.sum_ite_eq i (fun j => step (f j))
  unfold partialSum
  rw [← one, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have hs : i.succ.val = i.val+1 := rfl
  have hc : i.castSucc.val = i.val := rfl
  split_ifs <;> omega

private theorem prefix_le (f : Fin k → Fin 4) (i : Fin (k+1)) :
    partialSum f i ≤ ∑ j, step (f j) := by
  apply sum_le_sum
  intro j _
  split <;> omega

private def gaps (p : Pattern k) (i : Fin k) : Fin 4 :=
  ⟨(p.pos i.succ).val - (p.pos i.castSucc).val - 2, by have h := p.adjacent i; omega⟩

private theorem telescope (p : Pattern k) (i : Fin (k+1)) :
    (p.pos 0).val + partialSum (gaps p) i = (p.pos i).val := by
  induction i using Fin.induction with
  | zero => rw [prefix_zero, add_zero]
  | succ j ih =>
    rw [prefix_succ, ← add_assoc, ih]
    have h := p.adjacent j
    unfold step gaps
    dsimp
    omega

private def wrap (p : Pattern k) : Fin 4 :=
  ⟨(p.pos 0).val + 12 - (p.pos (Fin.last k)).val - 2, by have h := p.closing; omega⟩

private def encode (p : Pattern k) : Code k :=
  ⟨wrap p, ⟨(p.pos 0).val, by
      have h := p.closing
      have ht := (p.pos (Fin.last k)).isLt
      unfold step wrap
      dsimp
      omega⟩,
    ⟨gaps p, by
      have h := telescope p (Fin.last k)
      rw [prefix_last] at h
      have hc := p.closing
      have hw : step (wrap p) = (p.pos 0).val + 12 - (p.pos (Fin.last k)).val := by
        unfold step wrap
        dsimp
        omega
      omega⟩⟩

private def decode (c : Code k) : Pattern k where
  pos i := ⟨c.2.1.val + partialSum c.2.2.val i, by
    have hp := prefix_le c.2.2.val i
    have h := c.2.2.property
    have hj := c.2.1.isLt
    have hg : step c.1 ≤ 5 := by unfold step; omega
    omega⟩
  adjacent i := by
    dsimp
    rw [prefix_succ]
    have h : 2 ≤ step (c.2.2.val i) ∧ step (c.2.2.val i) ≤ 5 := by unfold step; omega
    omega
  closing := by
    dsimp
    rw [prefix_zero, prefix_last]
    have hg : 2 ≤ step c.1 ∧ step c.1 ≤ 5 := by unfold step; omega
    have h := c.2.2.property
    omega

private theorem code_eq {c d : Code k} (h : c.1 = d.1) (hj : c.2.1.val = d.2.1.val)
    (hw : c.2.2.val = d.2.2.val) : c = d := by
  rcases c with ⟨g,j,f⟩
  rcases d with ⟨g',j',f'⟩
  dsimp at h hj hw
  subst g'
  rw [Fin.ext hj, Subtype.ext hw]

private theorem encode_decode (c : Code k) : encode (decode c) = c := by
  apply code_eq
  · apply Fin.ext
    change (wrap (decode c)).val = c.1.val
    unfold wrap decode
    dsimp
    rw [prefix_zero, prefix_last]
    have h := c.2.2.property
    have hx : step c.1 = c.1.val + 2 := rfl
    omega
  · change c.2.1.val + partialSum c.2.2.val 0 = c.2.1.val
    rw [prefix_zero,add_zero]
  · change gaps (decode c) = c.2.2.val
    funext i
    apply Fin.ext
    unfold gaps decode
    dsimp
    rw [prefix_succ]
    unfold step
    omega

private theorem pattern_eq (p q : Pattern k) (h : p.pos = q.pos) : p = q := by
  cases p
  cases q
  congr

private theorem decode_encode (p : Pattern k) : decode (encode p) = p := by
  have h : (decode (encode p)).pos = p.pos := by
    funext i
    exact Fin.ext (telescope p i)
  exact pattern_eq _ _ h

/-- The increasing list of tip positions records an unlabeled subset. -/
def tips (p : Pattern k) : Finset (Fin 12) := univ.image p.pos

theorem strictMono_pos (p : Pattern k) : StrictMono p.pos := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  have h := p.adjacent i
  exact Fin.lt_iff_val_lt_val.mpr (by omega)

theorem card_tips (p : Pattern k) : (tips p).card = k+1 := by
  rw [tips, card_image_of_injective _ (strictMono_pos p).injective, card_fin]

theorem tips_injective : Function.Injective (tips (k := k)) := by
  intro p q h
  apply pattern_eq
  have e := card_tips p
  exact (orderEmbOfFin_unique e (fun i => mem_image_of_mem _ (mem_univ i))
    (strictMono_pos p)).trans (orderEmbOfFin_unique e
      (fun i => by rw [h]; exact mem_image_of_mem _ (mem_univ i)) (strictMono_pos q)).symm

/-- Canonical coding. In particular the choice of a smallest index
eliminates the need to quotient by cyclic shifts of a gap word. -/
def coding (k : ℕ) : Pattern k ≃ Code k := ⟨encode, decode, decode_encode, encode_decode⟩

instance (k : ℕ) : Fintype (Pattern k) := Fintype.ofEquiv (Code k) (coding k).symm

/-- Count a list of k successive gaps by the sum of their lengths. -/
noncomputable def gapCount : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun d => if d = 0 then 1 else 0)
    (fun _ prev d =>
      (if 2 ≤ d then prev (d-2) else 0) + (if 3 ≤ d then prev (d-3) else 0) +
      (if 4 ≤ d then prev (d-4) else 0) + (if 5 ≤ d then prev (d-5) else 0))

private theorem gapCount_zero (d : ℕ) : gapCount 0 d = if d = 0 then 1 else 0 := rfl

private theorem gapCount_succ (k d : ℕ) :
    gapCount (k+1) d = (if 2 ≤ d then gapCount k (d-2) else 0) +
      (if 3 ≤ d then gapCount k (d-3) else 0) +
      (if 4 ≤ d then gapCount k (d-4) else 0) +
      (if 5 ≤ d then gapCount k (d-5) else 0) := rfl

private theorem coeff_count (k d : ℕ) : ((inventory step)^k).coeff d = gapCount k d := by
  induction k generalizing d with
  | zero => rw [pow_zero, coeff_one, gapCount_zero]
  | succ k ih =>
    have h : inventory step = X^2 + X^3 + X^4 + X^5 := by
      unfold inventory
      rw [Fin.sum_univ_four]
      rfl
    rw [pow_succ, gapCount_succ]
    conv_lhs => arg 1; rhs; rw [h]
    simp only [mul_add, coeff_add, coeff_mul_X_pow', ih]

/-- Each closing gap g admits g choices of the least tip. -/
theorem card_pattern (k : ℕ) : Fintype.card (Pattern k) =
    2 * gapCount k 10 + 3 * gapCount k 9 + 4 * gapCount k 8 + 5 * gapCount k 7 := by
  rw [Fintype.card_congr (coding k)]
  unfold Code
  rw [Fintype.card_sigma, Fin.sum_univ_four]
  simp only [Fintype.card_prod, Fintype.card_fin, card_word, coeff_count]
  rfl

theorem card_three : Fintype.card (Pattern 2) = 40 := by rw [card_pattern]; decide
theorem card_four : Fintype.card (Pattern 3) = 93 := by rw [card_pattern]; decide
theorem card_five : Fintype.card (Pattern 4) = 36 := by rw [card_pattern]; decide
theorem card_six : Fintype.card (Pattern 5) = 2 := by rw [card_pattern]; decide

/-- The closing gap and the k other gaps total twelve. -/
theorem size_bounds (p : Pattern k) : 3 ≤ k+1 ∧ k+1 ≤ 6 := by
  let c := encode p
  have hs := c.2.2.property
  have hg : 2 ≤ step c.1 ∧ step c.1 ≤ 5 := by unfold step; omega
  have hl : (∑ _ : Fin k, (2 : ℕ)) ≤ ∑ i, step (c.2.2.val i) := by
    apply sum_le_sum
    intro i _
    unfold step
    omega
  have hu : (∑ i, step (c.2.2.val i)) ≤ ∑ _ : Fin k, (5 : ℕ) := by
    apply sum_le_sum
    intro i _
    unfold step
    omega
  simp only [sum_const, card_fin, smul_eq_mul] at hl hu
  omega

/-- Empty, centered with three to five tips, hollow with six tips,
or centered with six tips. -/
abbrev Filling := Unit ⊕ Pattern 2 ⊕ Pattern 3 ⊕ Pattern 4 ⊕ Pattern 5 ⊕ Pattern 5

def weight : Filling → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 4
  | .inr (.inr (.inl _)) => 5
  | .inr (.inr (.inr (.inl _))) => 6
  | .inr (.inr (.inr (.inr (.inl _)))) => 6
  | .inr (.inr (.inr (.inr (.inr _)))) => 7

/-- Each filling is specified by center occupancy and an unlabelled tip set. -/
def state : Filling → Bool × Finset (Fin 12)
  | .inl _ => (false,∅)
  | .inr (.inl p) => (true,tips p)
  | .inr (.inr (.inl p)) => (true,tips p)
  | .inr (.inr (.inr (.inl p))) => (true,tips p)
  | .inr (.inr (.inr (.inr (.inl p)))) => (false,tips p)
  | .inr (.inr (.inr (.inr (.inr p)))) => (true,tips p)

theorem state_injective : Function.Injective state := by
  intro p q h
  have hc := congrArg (fun s => s.2.card) h
  rcases p with (_|p|p|p|p|p) <;> rcases q with (_|q|q|q|q|q) <;>
    simp [state, card_tips] at hc h ⊢ <;> exact tips_injective h

theorem weight_state (x : Filling) :
    weight x = (state x).2.card + (if (state x).1 then 1 else 0) := by
  rcases x with (_|p|p|p|p|p) <;> simp [weight, state, card_tips]

/-- Count the combinatorial types under the geometric gap criterion. -/
theorem inventory_filling :
    inventory weight = 1 + 40*X^4 + 93*X^5 + 38*X^6 + 2*X^7 := by
  simp [inventory, Fintype.sum_sum_type, weight, nsmul_eq_mul, card_three,
    card_four, card_five, card_six]
  ring

end Jammed.Population.Gaps
