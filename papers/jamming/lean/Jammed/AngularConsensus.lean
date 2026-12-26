import Jammed.AngularClosure

/-! # One diagonal and the patch-cover condition suffice

A complete diagonal of filled dodecagons determines both line invariants.
Each other filled wheel then solves a two-by-two system of determinant
one. Every patch is adjacent to at least one such wheel.
-/

noncomputable section
namespace Jammed.Plane.Angular

/-- Conditions on the full wheels in the reflected array. -/
structure Covering (full : Mask) : Prop where
  line : ∀ i, full i (1-i)
  cover : ∀ i j, full i j ∨ full (i+1) j ∨ full i (j+1) ∨ full (i+1) (j+1)

/-- No two diagonal neighbours among the odd sites are both open. -/
theorem covering_of_neighbours {full : Mask} (line : ∀ i, full i (1-i))
    (odd : ∀ i j, (i+j)%2 = 1 →
      (full i j ∨ full (i+1) (j+1)) ∧ (full i j ∨ full (i+1) (j-1))) :
    Covering full := by
  refine ⟨line, ?_⟩
  intro i j
  by_cases h : (i+j)%2 = 1
  · rcases (odd i j h).1 with hi | hi
    · exact Or.inl hi
    · exact Or.inr (Or.inr (Or.inr hi))
  · have hi := (odd i (j+1) (by omega)).2
    rw [add_sub_cancel_right] at hi
    exact Or.inr (hi.elim (fun ht => Or.inr (Or.inl ht)) Or.inl)

def Rates.Full (g : Rates) (i j : ℤ) := Alternates (g.atRim i j)
def Rates.pair (g : Rates) (i j : ℤ) : Pt := (g.α i j, g.β i j)

variable {g : Rates} {v : Rims} {i j : ℤ} {full : Mask}

theorem Rates.Full.west (h : g.Full i j) : g.pair (i-1) j = g.pair i j :=
  Prod.ext (h 4 (by decide)) (h 3 (by decide))

theorem Rates.Full.south (h : g.Full i j) : g.pair i (j-1) = g.pair i j :=
  Prod.ext (h 10 (by decide)) (h 9 (by decide))

theorem Rates.Full.southwest (h : g.Full i j) : g.pair (i-1) (j-1) = g.pair i j :=
  Prod.ext (h 6 (by decide)) (h 7 (by decide))

theorem Rates.Full.column (h : g.Full i j) :
    g.column i j = 2*g.α i j + r*g.β i j := by
  have h₁ : g.η i j = g.α i j := h 2 (by decide)
  have h₂ : g.α (i-1) j = g.α i j := h 4 (by decide)
  have h₃ : g.β (i-1) j = g.β i j := h 3 (by decide)
  rw [Rates.column, h₁, h₂, h₃]
  ring

theorem Rates.Full.row (h : g.Full i j) :
    g.row i j = r*g.α i j + 2*g.β i j := by
  have h₁ : g.ξ i j = g.β i j := h 11 (by decide)
  have h₂ : g.α i (j-1) = g.α i j := h 10 (by decide)
  have h₃ : g.β i (j-1) = g.β i j := h 9 (by decide)
  rw [Rates.row, h₁, h₂, h₃]
  ring

theorem Rates.diagonal (h : ∀ i, g.Full i (1-i)) (i : ℤ) :
    g.pair i (1-i) = g.pair 0 1 := by
  change g.pair i (1-i) = g.pair 0 (1-0)
  apply int_const (fun k => g.pair k (1-k)) _ i 0
  intro k
  have he := (h (k-1)).south
  rw [show 1-(k-1)-1 = 1-k by ring] at he
  exact (h k).west.symm.trans he

private theorem solve {a b A B : ℝ}
    (hc : 2*a + r*b = 2*A + r*B) (hd : r*a + 2*b = r*A + 2*B) :
    a = A ∧ b = B := by
  constructor
  · linear_combination 2 * hc - r * hd + (a-A) * r_sq
  · linear_combination 2 * hd - r * hc + (b-B) * r_sq

/-- The global angular conclusion uses only rim displacements and alternation
at the designated full wheels. It requires no periodicity or deformation test. -/
theorem Rates.Tracks.flat (h : g.Tracks v) (hc : Covering full)
    (hf : ∀ i j, full i j → g.Full i j) : g.Flat (g.α 0 1) (g.β 0 1) := by
  have line (i : ℤ) := hf i (1-i) (hc.line i)
  have diag (i : ℤ) := Rates.diagonal line i
  have c (i j : ℤ) : g.column i j = 2*g.α 0 1 + r*g.β 0 1 := by
    rw [h.column_const i j (1-i), (line i).column]
    exact congrArg (fun z : Pt => 2*z.1 + r*z.2) (diag i)
  have d (i j : ℤ) : g.row i j = r*g.α 0 1 + 2*g.β 0 1 := by
    have he : g.Full (1-j) j := by simpa using line (1-j)
    have hd : g.pair (1-j) j = g.pair 0 1 := by simpa using diag (1-j)
    rw [h.row_const i j (1-j), he.row]
    exact congrArg (fun z : Pt => r*z.1 + 2*z.2) hd
  have filled (i j : ℤ) (hi : full i j) : g.pair i j = g.pair 0 1 := by
    have e := solve ((hf i j hi).column.symm.trans (c i j))
      ((hf i j hi).row.symm.trans (d i j))
    exact Prod.ext e.1 e.2
  have all (i j : ℤ) : g.pair i j = g.pair 0 1 := by
    rcases hc.cover i j with hi | hi | hi | hi
    · exact filled i j hi
    · simpa using (hf _ _ hi).west.trans (filled _ _ hi)
    · simpa using (hf _ _ hi).south.trans (filled _ _ hi)
    · simpa using (hf _ _ hi).southwest.trans (filled _ _ hi)
  have ha (i j : ℤ) : g.α i j = g.α 0 1 := congrArg Prod.fst (all i j)
  have hb (i j : ℤ) : g.β i j = g.β 0 1 := congrArg Prod.snd (all i j)
  intro i j
  refine ⟨ha i j, hb i j, ?_, ?_⟩
  · have he := d i j
    rw [row, ha i j, hb i j, ha i (j-1), hb i (j-1)] at he
    linarith only [he]
  · have he := c i j
    rw [column, ha i j, hb i j, ha (i-1) j, hb (i-1) j] at he
    linarith only [he]

end Jammed.Plane.Angular
