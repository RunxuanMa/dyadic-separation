import Jammed.VacancyBasic

/-! # Pinning the coordinate axes

Each jump of two lattice steps on an axis is braced by two neighbours on
different coordinate planes. The four sites used in the argument lie in
the protected boundary region.
-/

noncomputable section
namespace Jammed.Vacancy
open Finset

variable {d m : ℕ} {p : Point d} {i j z : Fin d}
  {D : Finset (Point d)} {v : Velocity d}

lemma another (hd : 2 ≤ d) (z : Fin d) : ∃ i : Fin d, i ≠ z := by
  have h : ({z} : Finset (Fin d)).card < (univ : Finset (Fin d)).card := by
    rw [card_singleton, card_univ, Fintype.card_fin]
    exact hd
  obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨i, by simpa using hi⟩

def onAxis (z : Fin d) (p : Point d) : Prop := ∀ i, i ≠ z → p i = 0

private def back (p : Point d) (z : Fin d) : Point d :=
  fun i => if i = z then p i - 2 else p i

private lemma back_eq (p : Point d) (hiz : i ≠ z) :
    step (step p i z 1 (-1)) i z (-1) (-1) = back p z := by
  funext a
  by_cases ha : a = z
  · subst a
    rw [step_right hiz, step_right hiz]
    simp [back]
    ring
  by_cases hi : a = i
  · subst a
    rw [step_left hiz, step_left hiz]
    simp [back, ha]
  rw [step_else hi ha, step_else hi ha]
  simp [back, ha]

private lemma brace_mem (C : Independent m D) (hp : p ∈ full d m)
    (hz : onAxis z p) (ht : 2 ≤ p z) (hiz : i ≠ z) :
    step p i z 1 (-1) ∈ full d m \ D := by
  have hh := (mem_full.mp hp).1 z
  have hi := hz i hiz
  rw [mem_sdiff, step_mem hp hiz pos_sign neg_sign]
  exact ⟨by omega, C.near_wall ⟨i, Or.inl hi⟩ _ _ hiz pos_sign neg_sign⟩

private lemma back_mem (C : Independent m D) (hp : p ∈ full d m)
    (hz : onAxis z p) (ht : 2 ≤ p z) (hiz : i ≠ z) :
    back p z ∈ full d m \ D := by
  have hq := (mem_sdiff.mp (brace_mem C hp hz ht hiz)).1
  have hh := (mem_full.mp hp).1 z
  rw [mem_sdiff, ← back_eq p hiz, step_mem hq hiz neg_sign neg_sign,
    step_left hiz, step_right hiz, hz i hiz]
  refine ⟨by omega, ?_⟩
  intro he
  have h := C.deep _ he i
  rw [step_left hiz, step_left hiz, hz i hiz] at h
  omega

private lemma brace_rate (C : Independent m D) (B : Bars m D v)
    (hp : p ∈ full d m \ D) (hz : onAxis z p) (ht : 2 ≤ p z)
    (prev : v (back p z) z = 0) (hiz : i ≠ z) :
    2 * v (step p i z 1 (-1)) i + v p z = 0 := by
  have hf := (mem_sdiff.mp hp).1
  have hq := brace_mem C hf hz ht hiz
  have hb := back_mem C hf hz ht hiz
  have hu := B.edge p hp i z hiz _ _ pos_sign neg_sign hq
  have hl := B.edge _ hq i z hiz _ _ neg_sign neg_sign (by rw [back_eq p hiz]; exact hb)
  have he := B.wall _ hf i (Or.inl (hz i hiz))
  have he' := B.wall _ (mem_sdiff.mp hb).1 i
    (Or.inl (by simp [back, hiz, hz i hiz]))
  simp only [rate, proj, Int.cast_one, Int.cast_neg, back_eq p hiz] at hu hl
  linarith only [hu, hl, prev, he, he']

private lemma axis_pin (hd : 3 ≤ d) (C : Independent m D) (B : Bars m D v)
    (hp : p ∈ full d m \ D) (hz : onAxis z p) (ht : 2 ≤ p z)
    (prev : v (back p z) z = 0) : v p z = 0 := by
  obtain ⟨i,hiz⟩ := another (by omega : 2 ≤ d) z
  obtain ⟨j,hji,hjz⟩ := third hd hiz
  have hf := (mem_sdiff.mp hp).1
  have hi := brace_mem C hf hz ht hiz
  have hj := brace_mem C hf hz ht hjz
  have he : step (step p i z 1 (-1)) i j (-1) 1 = step p j z 1 (-1) := by
    rw [step_swap p i z, step_side, step_swap p z j]
  have hu := B.edge _ hi i j hji.symm _ _ neg_sign pos_sign (by rw [he]; exact hj)
  have h₁ := B.wall _ (mem_sdiff.mp hi).1 j
    (Or.inl (by rw [step_else hji hjz, hz j hjz]))
  have h₂ := B.wall _ (mem_sdiff.mp hj).1 i
    (Or.inl (by rw [step_else hji.symm hiz, hz i hiz]))
  simp only [rate, proj, he, Int.cast_one, Int.cast_neg] at hu
  linarith only [hu, h₁, h₂, brace_rate C B hp hz ht prev hiz,
    brace_rate C B hp hz ht prev hjz]

/-- Every surviving site on a coordinate axis is fixed by the bar equations. -/
theorem axis_zero (hd : 3 ≤ d) (C : Independent m D) (B : Bars m D v)
    (hp : p ∈ full d m \ D) (hz : onAxis z p) : v p z = 0 := by
  have hf := (mem_sdiff.mp hp).1
  have hs : ∑ i, p i = p z :=
    sum_eq_single z (fun i _ h => hz i h) (by simp)
  have hpar := (mem_full.mp hf).2
  rw [hs] at hpar
  have h₀ := (mem_full.mp hf).1 z
  obtain ⟨n, hn⟩ : ∃ n : ℕ, p z = 2 * (n : ℤ) := by
    exact ⟨(p z).toNat / 2, by omega⟩
  clear hf hpar h₀ hs
  induction n generalizing p with
  | zero =>
    exact B.wall p (mem_sdiff.mp hp).1 z (Or.inl (by omega))
  | succ n ih =>
    have ht : 2 ≤ p z := by omega
    apply axis_pin hd C B hp hz ht
    obtain ⟨i,hiz⟩ := another (by omega : 2 ≤ d) z
    apply ih (p := back p z) (back_mem C (mem_sdiff.mp hp).1 hz ht hiz)
    · intro j hj
      simp [back, hj, hz j hj]
    simp [back]
    omega

end Jammed.Vacancy
