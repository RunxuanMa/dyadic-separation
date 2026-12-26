import Jammed.AngularConsensus

/-! # One positive diagonal period removes both rates

Measure centre-to-centre increments at rim vertex 1. Traversing the
horizontal and vertical sides of the grid patch gives two scalar steps.
On the main diagonal they separate into positive multiples of A+B and
A-B. No conjugation or integration of a bar field is required.
-/

noncomputable section
namespace Jammed.Plane.Angular

abbrev Gaps := ℤ → ℕ

/-- The bottom and left sides of each grid patch, each with s+1 unit bars. -/
structure Rates.Spans (g : Rates) (v : Rims) (s : Gaps) : Prop where
  horiz : ∀ i j, Edge (v i j 1) (v (i+1) j 4) ex ((s i + 1 : ℝ) * g.α i j)
  vert : ∀ i j, Edge (v i j 1) (v i (j+1) 10) ey ((s j + 1 : ℝ) * g.β i j)

/-- One matching pair of velocities suffices. In a reflected m by m
array the physical translations give this equality at n = 2m. -/
def Period (v : Rims) (n : ℕ) : Prop := v n n 1 = v 0 0 1

variable {v : Rims} {g : Rates} {s : Gaps} {A B : ℝ} {n : ℕ}

theorem Rates.Tracks.stepX (h : g.Tracks v) (hs : g.Spans v s) (hf : g.Flat A B) (i j : ℤ) :
    (v (i+1) j 1).1 = (v i j 1).1 ∧
    (v (i+1) j 1).2 - (v i j 1).2 = ((s i : ℝ)+2)*A + r*B := by
  have hx := hs.horiz i j
  rw [(hf i j).1] at hx
  have h₁ := h (i+1) j 1 (by decide)
  have h₂ := h (i+1) j 2 (by decide)
  have h₃ := h (i+1) j 3 (by decide)
  rw [hf.atRim _ _ (by decide)] at h₁ h₂ h₃
  norm_num [next, dir, ex] at hx h₁ h₂ h₃
  constructor
  · linear_combination hx.fst - h₁.fst - h₂.fst - h₃.fst
  · linear_combination hx.snd - h₁.snd - h₂.snd - h₃.snd

theorem Rates.Tracks.stepY (h : g.Tracks v) (hs : g.Spans v s) (hf : g.Flat A B) (i j : ℤ) :
    (v i (j+1) 1).1 - (v i j 1).1 = -(r*A + ((s j : ℝ)+2)*B) ∧
    (v i (j+1) 1).2 = (v i j 1).2 := by
  have hy := hs.vert i j
  rw [(hf i j).2.1] at hy
  have h₁ := h i (j+1) 10 (by decide)
  have h₂ := h i (j+1) 11 (by decide)
  have h₃ := h i (j+1) 0 (by decide)
  rw [hf.atRim _ _ (by decide)] at h₁ h₂ h₃
  norm_num [next, dir, ey] at hy h₁ h₂ h₃
  constructor
  · linear_combination hy.fst + h₁.fst + h₂.fst + h₃.fst
  · linear_combination hy.snd + h₁.snd + h₂.snd + h₃.snd

private theorem positive_steps (z : ℤ → ℝ) (w : ℝ) (hn : 0 < n) (hp : z n = z 0)
    (step : ∀ i, ∃ c : ℝ, 0 < c ∧ z (i+1) - z i = c*w) : w = 0 := by
  have sum (k : ℕ) : ∃ c : ℝ, 0 < c ∧ z ((k : ℤ)+1) - z 0 = c*w := by
    induction k with
    | zero => exact step 0
    | succ k ih =>
      obtain ⟨c, hc, he⟩ := ih
      obtain ⟨d, hd, hf⟩ := step (k+1)
      refine ⟨c+d, add_pos hc hd, ?_⟩
      rw [Nat.cast_succ]
      linear_combination he + hf
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨c, hc, he⟩ := sum k
  rw [Nat.cast_succ] at hp
  rw [hp, sub_self] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hc.ne'

theorem Rates.Tracks.zero (h : g.Tracks v) (hs : g.Spans v s) (hf : g.Flat A B)
    (hn : 0 < n) (hp : Period v n) : A = 0 ∧ B = 0 := by
  have add : A+B = 0 := by
    apply positive_steps (fun i => (v i i 1).2 - (v i i 1).1) _ hn
      (congrArg (fun z : Pt => z.2 - z.1) hp)
    intro i
    obtain ⟨h₁,h₂⟩ := h.stepX hs hf i i
    obtain ⟨h₃,h₄⟩ := h.stepY hs hf (i+1) i
    refine ⟨(s i : ℝ) + 2 + r, by linarith only [r_pos, Nat.cast_nonneg (α := ℝ) (s i)], ?_⟩
    linear_combination h₂ + h₄ - h₁ - h₃
  have sub : A-B = 0 := by
    apply positive_steps (fun i => (v i i 1).2 + (v i i 1).1) _ hn
      (congrArg (fun z : Pt => z.2 + z.1) hp)
    intro i
    obtain ⟨h₁,h₂⟩ := h.stepX hs hf i i
    obtain ⟨h₃,h₄⟩ := h.stepY hs hf (i+1) i
    refine ⟨(s i : ℝ) + 2 - r, by linarith only [r_hi, Nat.cast_nonneg (α := ℝ) (s i)], ?_⟩
    linear_combination h₂ + h₄ + h₁ + h₃
  constructor <;> linarith only [add, sub]

theorem Rates.Tracks.constant (h : g.Tracks v) (hs : g.Spans v s) (hf : g.Flat 0 0)
    (i j : ℤ) {k : ℕ} (hk : k < 12) : v i j k = v 0 0 1 := by
  have e (l : ℕ) (hl : l < 12) : v i j (next l) = v i j l := by
    have he := h i j l hl
    rw [hf.atRim _ _ hl, ite_self] at he
    exact he.zero
  have same (l : ℕ) (hl : l < 12) : v i j l = v i j 0 := by
    induction l with
    | zero => rfl
    | succ l ih =>
      have hstep := e l (by omega)
      rw [next, Nat.mod_eq_of_lt hl] at hstep
      exact hstep.trans (ih (by omega))
  have hx (a b : ℤ) : v (a+1) b 1 = v a b 1 := by
    obtain ⟨he, hg⟩ := h.stepX hs hf a b
    exact Prod.ext he (sub_eq_zero.mp (by simpa using hg))
  have hy (a b : ℤ) : v a (b+1) 1 = v a b 1 := by
    obtain ⟨he, hg⟩ := h.stepY hs hf a b
    exact Prod.ext (sub_eq_zero.mp (by simpa using he)) hg
  refine (same k hk).trans ((same 1 (by decide)).symm.trans ?_)
  apply Eq.trans (b := v 0 j 1)
  · apply int_const (fun t => v t j 1) _ i 0
    intro t
    simpa using hx (t-1) j
  · apply int_const (fun t => v 0 t 1) _ j 0
    intro t
    simpa using hy 0 (t-1)

/-- The core criterion for the extended array. -/
theorem angular_freeze {full : Mask} (ht : g.Tracks v) (hs : g.Spans v s)
    (hc : Covering full) (hf : ∀ i j, full i j → g.Full i j)
    (hn : 0 < n) (hp : Period v n) :
    g.Flat 0 0 ∧ ∀ i j k, k < 12 → v i j k = v 0 0 1 := by
  have h := ht.flat hc hf
  obtain ⟨h₁,h₂⟩ := ht.zero hs h hn hp
  rw [h₁,h₂] at h
  exact ⟨h, fun i j _ hk => ht.constant hs h i j hk⟩

end Jammed.Plane.Angular
