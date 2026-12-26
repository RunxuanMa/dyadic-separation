import CoreDiff

/-! A low window connects successive plateaux, removing independent additive constants. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {s : Stairs j} {B b D ε : ℝ}
variable {E M : ℝ} {v : ℤ → ℝ}

lemma WellSpaced.bridge (h : WellSpaced s) (n i : ℤ) (hl : s.cut (n-1)+10*tick j ≤ i)
    (hu : i < s.cut (n-1)+10*tick j+margin j) :
    Interior s (tick j) i ∧ s.q i = n ∧
    Interior s (tick j) (i+Y j) ∧ s.q (i+Y j) = n+1 := by
  have h₁ := h.gap (n-1)
  rw [sub_add_cancel] at h₁
  have h₂ := h.gap n
  have := h.many; have := h.wid
  unfold margin at hu
  have hx : s.cut n+tick j < i+Y j ∧ i+Y j+tick j ≤ s.cut (n+1) := by omega
  exact ⟨Interior.of_edges (n := n) (by omega) (by omega) (by omega),s.on_level (by omega) (by omega),
    Interior.of_edges (n := n+1) (by omega) (by rw [add_sub_cancel_right]; omega) hx.2,
    s.slab (by omega) (by omega)⟩

def centerVal (p : Params j) (f : ℤ → ℝ) (b : ℝ) (s : Stairs j) (n : ℤ) :=
  remMass p f b s (s.cut n-10*tick j)

namespace Scale
variable (h : Scale p B f b s D) (hm : D ≤ M) (hr : Feedback p f s (truncRem p f b s M) E)
include h
lemma center_per : Cyclic 4 (centerVal p f b s) := by
  rintro i l ⟨z,hz⟩
  unfold centerVal
  rw [show i=l+4*z by linarith,s.cut_period]
  exact h.per _ _ ⟨z,by ring⟩

include hm hr
lemma center_step (n : ℤ) :
    centerVal p f b s (n+1)-centerVal p f b s n ≤ 1000000*E := by
  obtain ⟨i,hl,hu,hq⟩ := h.spaced.local_sample (h.trunc_per M) hr.nonneg (h.low_contract hm hr)
    (s.cut (n-1)+10*tick j)
  obtain ⟨ha,he,hb,hf⟩ := h.spaced.bridge n i hl hu
  have ht : lowDiff s (truncRem p f b s M) (Y j) i ≤ 100000*E := by
    let v := truncRem p f b s M
    have hh : upLow s v i ≤ quad j (upLow s v) i := by
      unfold quad; linarith [upLow_nn s v (i+Y j),upLow_nn s v (i+2*Y j),upLow_nn s v (i+3*Y j)]
    exact (le_max_left _ _).trans (hh.trans hq)
  rw [lowDiff,if_pos (by omega : s.q (i+Y j) ≤ s.q i+1),inc,h.exact_core hm ha,
    h.exact_core hm hb] at ht
  obtain ⟨ha',he'⟩ := h.spaced.some_core n
  obtain ⟨hb',hf'⟩ := h.spaced.some_core (n+1)
  unfold centerVal
  linarith [h.core_diff hm hr ha' ha (he'.trans he.symm),
    h.core_diff hm hr hb hb' (hf.trans hf'.symm),hr.nonneg]

lemma center_bound (n : ℤ) : |centerVal p f b s n| ≤ 4000000*E := by
  have h₀ : centerVal p f b s 0 = 0 := h.zero
  have h₄ : centerVal p f b s 4 = 0 := (h.center_per 4 0 (by decide)).trans h₀
  have h₁ := h.center_step hm hr 0
  have h₂ := h.center_step hm hr 1
  have h₃ := h.center_step hm hr 2
  have h₅ := h.center_step hm hr 3
  norm_num at h₁ h₂ h₃ h₅
  rw [← h.center_per.mod n,abs_le]
  have hl := Int.emod_nonneg n (by decide : (4:ℤ) ≠ 0)
  have hu := Int.emod_lt_of_pos n (by decide : (0:ℤ) < 4)
  interval_cases n%4 <;> constructor <;> linarith [hr.nonneg]

lemma flat_core {i : ℤ} (hi : Interior s (tick j) i) : |remMass p f b s i| ≤ 5000000*E := by
  obtain ⟨ha,he⟩ := h.spaced.some_core (s.q i)
  have hv := h.center_bound hm hr (s.q i)
  unfold centerVal at hv
  rw [abs_le]; constructor <;> linarith [abs_le.mp hv,h.core_diff hm hr ha hi he,
    h.core_diff hm hr hi ha he.symm,hr.nonneg]
end Scale

end Separation.Square.InfiniteJumps.Grid
