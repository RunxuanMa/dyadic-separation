import Jammed.AngularRim

/-! # The two line invariants

Around a dodecagon the sum of all twelve velocity differences vanishes.
The two coordinate equations give a quantity constant along each column
and a second quantity constant along each row.
-/

noncomputable section
namespace Jammed.Plane.Angular

def Rates.column (g : Rates) (i j : ℤ) :=
  g.η i j + ((g.α i j + r*g.β i j) + (g.α (i-1) j + r*g.β (i-1) j))/2

def Rates.row (g : Rates) (i j : ℤ) :=
  g.ξ i j + ((r*g.α i j + g.β i j) + (r*g.α i (j-1) + g.β i (j-1)))/2

variable {g : Rates} {v : Rims}

theorem Rates.Tracks.column_step (h : g.Tracks v) (i j : ℤ) :
    g.column i j = g.column i (j-1) := by
  have h0 := (h i j 0 (by decide)).snd
  have h1 := (h i j 1 (by decide)).snd
  have h2 := (h i j 2 (by decide)).snd
  have h3 := (h i j 3 (by decide)).snd
  have h4 := (h i j 4 (by decide)).snd
  have h5 := (h i j 5 (by decide)).snd
  have h6 := (h i j 6 (by decide)).snd
  have h7 := (h i j 7 (by decide)).snd
  have h8 := (h i j 8 (by decide)).snd
  have h9 := (h i j 9 (by decide)).snd
  have h10 := (h i j 10 (by decide)).snd
  have h11 := (h i j 11 (by decide)).snd
  norm_num [next, dir, atRim] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  unfold column
  linear_combination h0 + h1 + h2 + h3 + h4 + h5 +
    h6 + h7 + h8 + h9 + h10 + h11

theorem Rates.Tracks.row_step (h : g.Tracks v) (i j : ℤ) :
    g.row i j = g.row (i-1) j := by
  have h0 := (h i j 0 (by decide)).fst
  have h1 := (h i j 1 (by decide)).fst
  have h2 := (h i j 2 (by decide)).fst
  have h3 := (h i j 3 (by decide)).fst
  have h4 := (h i j 4 (by decide)).fst
  have h5 := (h i j 5 (by decide)).fst
  have h6 := (h i j 6 (by decide)).fst
  have h7 := (h i j 7 (by decide)).fst
  have h8 := (h i j 8 (by decide)).fst
  have h9 := (h i j 9 (by decide)).fst
  have h10 := (h i j 10 (by decide)).fst
  have h11 := (h i j 11 (by decide)).fst
  norm_num [next, dir, atRim] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  unfold row
  linear_combination h0 + h1 + h2 + h3 + h4 + h5 +
    h6 + h7 + h8 + h9 + h10 + h11

theorem int_const {X : Type*} (f : ℤ → X) (h : ∀ i, f i = f (i-1)) (a b : ℤ) :
    f a = f b := by
  have h0 (i : ℤ) : f i = f 0 := by
    refine Int.induction_on i rfl ?_ ?_
    · intro n ih
      rw [h, add_sub_cancel_right]
      exact ih
    · intro n ih
      rw [← h]
      exact ih
  exact (h0 a).trans (h0 b).symm

theorem Rates.Tracks.column_const (h : g.Tracks v) (i j k : ℤ) :
    g.column i j = g.column i k :=
  int_const _ (h.column_step i) j k

theorem Rates.Tracks.row_const (h : g.Tracks v) (i j k : ℤ) :
    g.row i j = g.row k j :=
  int_const (fun l => g.row l j) (fun l => h.row_step l j) i k

end Jammed.Plane.Angular
