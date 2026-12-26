import Separation.JumpUniform

/-! # A transfer estimate for permutations of uniformly weighted sites

The mass available for transfer along a composition of two permutations
is at most the sum of the two separate transfer masses. The average over
a family of permutations visiting each site once is at least `a*(1-a)`.
-/
noncomputable section
namespace Separation.Square.JumpWeights.Mix
open Finset
variable {m : ℕ} {a : ℝ} {w : Cell m → ℝ}

def overlap (w : Cell m → ℝ) (e : Equiv.Perm (Cell m)) : ℝ :=
  ∑ i, min (w i) (prob (Cell m) (e i)-w (e i))

private lemma min_triangle {x y z q : ℝ} (hy : 0 ≤ y)
    (hx' : x ≤ q) (hy' : y ≤ q) (hz' : z ≤ q) :
    min x (q-z) ≤ min x (q-y) + min y (q-z) := by
  simp only [min_def]
  split_ifs <;> linarith

theorem overlap_comp (hw : w ∈ feasible (prob (Cell m)) a)
    {e f g : Equiv.Perm (Cell m)} (he : ∀ i, g i = f (e i)) :
    overlap w g ≤ overlap w e + overlap w f := by
  let F (i j : Cell m) := min (w i) (prob (Cell m) j-w j)
  calc
    _ ≤ ∑ i, (F i (e i) + F (e i) (f (e i))) := by
      refine sum_le_sum fun i _ => ?_
      rw [he]
      exact min_triangle (hw.1.1 (e i))
        (hw.1.2 i) (hw.1.2 (e i)) (hw.1.2 (f (e i)))
    _ = _ := by
      rw [sum_add_distrib,Equiv.sum_comp e (fun i => F i (f i))]
      rfl

theorem overlap_mean (hm : 0 < m) (hw : w ∈ feasible (prob (Cell m)) a)
    (e : Cell m → Equiv.Perm (Cell m))
    (h : ∀ (i : Cell m) (f : Cell m → ℝ), ∑ s, f (e s i) = ∑ j, f j) :
    a*(1-a) ≤ ∑ s, prob (Cell m) s * overlap w (e s) := by
  let p := prob (Cell m)
  have hsum : ∑ j, (p j-w j) = 1-a := by rw [sum_sub_distrib,sum_prob hm,hw.2]
  have hp (i j : Cell m) : w i * (p j-w j) ≤ p j * min (w i) (p j-w j) := by
    rcases le_total (w i) (p j-w j) with h|h
    · rw [min_eq_left h,mul_comm]
      exact mul_le_mul_of_nonneg_right (sub_le_self _ (hw.1.1 j)) (hw.1.1 i)
    rw [min_eq_right h]
    exact mul_le_mul_of_nonneg_right (hw.1.2 i) (sub_nonneg.mpr (hw.1.2 j))
  calc
    _ = ∑ i, ∑ j, w i * (p j-w j) := by
      simp_rw [← mul_sum,hsum,← sum_mul,hw.2]
    _ ≤ ∑ i, ∑ j, p j * min (w i) (p j-w j) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => hp i j
    _ = _ := by
      unfold overlap
      simp_rw [mul_sum]
      rw [sum_comm (f := fun s i =>
        prob (Cell m) s * min (w i) (prob (Cell m) (e s i)-w (e s i)))]
      exact sum_congr rfl fun i _ => (h i (fun j => p j * min (w i) (p j-w j))).symm

variable {k : ℕ}

private lemma split_move {l : ℕ} (s : Cell m) (hs : ∀ i, (s i).val ≤ k*l+k) :
    ∃ u v : Cell m, s = u+v ∧ (∀ i, (u i).val ≤ k*l) ∧ ∀ i, (v i).val ≤ k := by
  let u : Cell m := fun i => ⟨(s i).val-k,by have := (s i).isLt;omega⟩
  let v : Cell m := fun i => ⟨min (s i).val k,by have := (s i).isLt;omega⟩
  refine ⟨u,v,?_,?_,?_⟩
  · funext i
    apply Fin.ext
    simp only [Pi.add_apply,Fin.val_add_eq_ite,u,v]
    split <;> omega
  · intro i
    change (s i).val-k ≤ k*l
    have := hs i
    omega
  exact fun _ => min_le_right _ _

lemma many_short (f : Cell m → ℝ) (hf : ∀ s d, f (s+d) ≤ f s + f d)
    {D : ℝ} (hD : ∀ s : Cell m, (∀ i, (s i).val ≤ k) → f s < D) (l : ℕ) (s : Cell m)
    (hs : ∀ i, (s i).val ≤ k*(l+1)) : f s < ((l:ℝ)+1)*D := by
  induction l generalizing s with
  | zero =>
    simpa using hD s (by simpa using hs)
  | succ l ih =>
    obtain ⟨u,v,rfl,hu,hv⟩ := split_move (k := k) (l := l+1) s
      (by simpa only [Nat.mul_succ k (l+1)] using hs)
    have h := (hf u v).trans_lt (add_lt_add (ih u hu) (hD v hv))
    rw [Nat.cast_succ]
    linarith only [h]

end Separation.Square.JumpWeights.Mix
