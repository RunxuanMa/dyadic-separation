import GapBound

/-! Plateau coordinates on the scale of a thousandth of one period. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {s : Stairs j} {i r n : ℤ} {ε : ℝ}

def tick (j : ℕ) := P j/1000

structure WellSpaced (s : Stairs j) : Prop where
  size : 3 ≤ j
  many : 1000 ≤ tick j
  len : 1000*tick j ≤ P j ∧ P j ≤ 1001*tick j
  wid : 275*tick j ≤ Y j ∧ Y j ≤ 277*tick j
  gap : ∀ n, 169*tick j ≤ s.cut (n+1)-s.cut n ∧ s.cut (n+1)-s.cut n ≤ Y j+tick j

lemma wellSpaced_of_gaps (hg : Gaps s ε) (he : ε ≤ 1/10000) (hj : 3 ≤ j)
    (hp : 1000000 ≤ P j) : WellSpaced s := by
  have hl : 1000*tick j ≤ P j ∧ P j ≤ 1001*tick j := by unfold tick; omega
  have hw : 275*P j ≤ 1000*Y j ∧ 1000*Y j ≤ 276*P j := by
    exact_mod_cast (by constructor <;> linarith [y_size hj] :
      275*(P j:ℝ) ≤ 1000*Y j ∧ 1000*(Y j:ℝ) ≤ 276*P j)
  refine ⟨hj,by unfold tick; omega,hl,by omega,?_⟩
  intro n
  have h₁ := (hg.separated hj (by linarith) n).1
  have h₂ : 10000*(s.cut (n+1)-s.cut n-Y j) ≤ P j := by
    exact_mod_cast (by linarith [hg n,mul_le_mul_of_nonneg_right he (real_period j).le] :
      10000*((s.cut (n+1):ℝ)-s.cut n-Y j) ≤ P j)
  omega

def Interior (s : Stairs j) (r i : ℤ) :=
  s.cut (s.q i - 1) + r < i ∧ i+r ≤ s.cut (s.q i)

lemma Stairs.loc (s : Stairs j) (i : ℤ) :
    s.cut (s.q i-1) < i ∧ i ≤ s.cut (s.q i) :=
  ⟨(s.lt_q _ _).mp (by omega),(s.q_le _ _).mp le_rfl⟩

lemma Stairs.on_level (s : Stairs j) (h₁ : s.cut (n-1) < i) (h₂ : i ≤ s.cut n) :
    s.q i = n := by
  have := (s.lt_q _ _).mpr h₁
  have := (s.q_le _ _).mpr h₂
  omega

lemma Interior.of_edges (hr : 0 ≤ r) (h₁ : s.cut (n-1)+r < i) (h₂ : i+r ≤ s.cut n) :
    Interior s r i := by
  unfold Interior
  rw [s.on_level (n := n) (by omega) (by omega)]
  exact ⟨h₁,h₂⟩

lemma Interior.level (h : Interior s r i) {u : ℤ} (hu : -r ≤ u ∧ u ≤ r) :
    s.q (i+u) = s.q i := by
  unfold Interior at h
  exact s.on_level (by omega) (by omega)

lemma Interior.slide (h : Interior s r i) {u r' : ℤ} (hr : 0 ≤ r')
    (hu : -r+r' ≤ u ∧ u ≤ r-r') : Interior s r' (i+u) := by
  unfold Interior at h ⊢
  rw [Interior.level h (by omega : -r ≤ u ∧ u ≤ r)]
  omega

lemma interior_period (s : Stairs j) (r i z : ℤ) :
    Interior s r (i+P j*z) ↔ Interior s r i := by
  unfold Interior
  rw [s.period,add_sub_right_comm,s.cut_period,s.cut_period]
  omega

end Separation.Square.InfiniteJumps.Grid
