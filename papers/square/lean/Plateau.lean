import Interior

/-! From mean rounding error to a uniform estimate inside the four plateaux. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {s : Stairs j} {B b D ε : ℝ}

lemma rem_drop (p : Params j) (hf : Cyclic (P j) f) (b : ℝ) (s : Stairs j)
    {i l : ℤ} (hi : i ≤ l) (hu : l ≤ i+P j) (hq : s.q i = s.q l) :
    remMass p f b s i - remMass p f b s l ≤ phaseMass j (dFall p f) := by
  rcases hi.eq_or_lt with h|h
  · rw [h,sub_self]; exact sum_nonneg fun _ _ => deficit_nn _
  have hh := prim_drop p hf i (show 0 < l-i by omega) (by omega)
  rw [add_sub_cancel] at hh
  unfold remMass; rw [hq]; linarith

lemma WellSpaced.some_core (h : WellSpaced s) (n : ℤ) :
    Interior s (tick j) (s.cut n-10*tick j) ∧ s.q (s.cut n-10*tick j) = n := by
  have hg := h.gap (n-1)
  rw [sub_add_cancel] at hg
  have := h.many
  exact ⟨Interior.of_edges (n := n) (by omega) (by omega) (by omega),s.on_level (by omega) (by omega)⟩

lemma Rounded.small_near (hr : Rounded p f b s ε) (h : Challenger p B f)
    (hw : WellSpaced s) (he : 0 < ε) (m : ℤ) :
    ∃ i, m ≤ i ∧ i < m+tick j ∧ |remMass p f b s i| ≤ 1001*ε := by
  have ht : 0 < tick j := by linarith [hw.many]
  have hs := (segment_dom (remMass_per h.size p h.per b s).absolute (fun _ => abs_nonneg _) m
    (by linarith [hw.len] : tick j ≤ P j)).trans hr.error
  have hu : ε*P j ≤ ∑ _ ∈ residues (tick j), (1001*ε) := by
    rw [sum_const,nsmul_eq_mul,res_card ht]
    have hh : (P j:ℝ) ≤ 1001*(tick j:ℝ) := by exact_mod_cast hw.len.2
    linarith [mul_le_mul_of_nonneg_left hh he.le]
  obtain ⟨a,ha,hh⟩ := exists_le_of_sum_le ⟨_,res_emod ht 0⟩ (hs.trans hu)
  rw [mem_res] at ha
  exact ⟨m+a,by omega,by omega,hh⟩

lemma Rounded.core_bound (hr : Rounded p f b s ε) (h : Challenger p B f)
    (hw : WellSpaced s) (he : 0 < ε) (hn : phaseMass j (dFall p f) ≤ ε)
    {i : ℤ} (hi : Interior s (tick j) i) : |remMass p f b s i| ≤ 1002*ε := by
  obtain ⟨x,hx,hx',h₁⟩ := hr.small_near h hw he (i-tick j)
  obtain ⟨y,hy,hy',h₂⟩ := hr.small_near h hw he i
  have ht := hw.len
  have heq (l : ℤ) (hl : i-tick j ≤ l) (hu : l ≤ i+tick j) : s.q l = s.q i := by
    simpa using hi.level (u := l-i) (by omega)
  have h₃ := rem_drop p h.per b s (i := x) (l := i) (by omega) (by omega) (heq x hx (by omega))
  have h₄ := rem_drop p h.per b s (i := i) (l := y) hy (by omega) (heq y (by omega) (by omega)).symm
  rw [abs_le]; constructor <;> linarith [abs_le.mp h₁,abs_le.mp h₂]

end Separation.Square.InfiniteJumps.Grid
