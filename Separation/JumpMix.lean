import Separation.JumpMixBase
import Separation.JumpMixCycle

/-! # Short transfers in a partially occupied grid

A shift with at least the mean transfer mass can be split into at most
`2*m/k` shifts. Each short shift moves a point by at most `4*k/m` and one
of them transfers a proportion `k/(2*m)` of the original mean or more.
-/
noncomputable section
namespace Separation.Square.JumpWeights
open Finset Mix

theorem grid_mix {m k : ℕ} {η a : ℝ} {w : Cell m → ℝ}
    (hm : 0 < m) (hk : 0 < k) (hkm : k ≤ m) (hη : 0 < η)
    (ha : η ≤ a) (ha' : a ≤ 1-η) (hw : w ∈ feasible (prob (Cell m)) a) :
    ∃ e : Equiv.Perm (Cell m), (∀ i, ‖grid m (e i)-grid m i‖ ≤ 4*(k:ℝ)/m) ∧
      η^2*k/(2*(m:ℝ)) ≤ ∑ i, min (w i) (prob (Cell m) (e i)-w (e i)) := by
  haveI : NeZero m := ⟨hm.ne'⟩
  let f : Cell m → ℝ := fun s => overlap w (move s)
  obtain ⟨s,_,hs⟩ := exists_max_image univ f univ_nonempty
  have hl : η^2 ≤ f s := calc
    _ ≤ a*(1-a) := by
      rw [sq]
      exact mul_le_mul ha (by linarith) hη.le (hη.trans_le ha).le
    _ ≤ ∑ u, prob (Cell m) u * f u := overlap_mean hm hw move sum_moves
    _ ≤ ∑ u, prob (Cell m) u * f s := sum_le_sum fun u hu =>
      mul_le_mul_of_nonneg_left (hs u hu) (prob_nonneg _ _)
    _ = f s := by rw [← sum_mul,sum_prob hm,one_mul]
  have hf : ∀ u v, f (u+v) ≤ f u + f v :=
    fun u v => overlap_comp hw (move_add u v)
  let D := η^2*k/(2*(m:ℝ))
  by_contra h
  have hD (u : Cell m) (hu : ∀ i, (u i).val ≤ k) : f u < D :=
    lt_of_not_ge fun he => h ⟨move u,move_near u hu,he⟩
  have hlt := many_short f hf hD (m/k) s
    (fun i => (s i).isLt.le.trans (Nat.lt_mul_div_succ m hk).le)
  have hmk : (((m/k : ℕ):ℝ)+1)*k ≤ 2*(m:ℝ) := by
    have hmk' : (m/k+1)*k ≤ 2*m := by
      rw [Nat.add_mul,Nat.one_mul]
      have := Nat.div_mul_le_self m k
      omega
    exact_mod_cast hmk'
  apply hl.not_gt
  apply hlt.trans_le
  rw [show D = η^2*k/(2*(m:ℝ)) from rfl,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hmk (sq_nonneg η)]

end Separation.Square.JumpWeights
