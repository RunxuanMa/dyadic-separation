import Separation.JumpRoundScore
import Separation.JumpSize

/-! # Comparison of the square optimum with a fractional packing problem

The comparison works with any maximum-cardinality strict packing. Sending an
arbitrary feasible tuple to this packing costs 12t to open it and t to match
its points on average. In the other direction the binary selection obtained
from the weighted optimizer is already a strict tuple in the square.
-/
noncomputable section
namespace Separation.Square.Jump
open Geometry Distance Finset JumpWeights
open scoped Classical
variable {n : ℕ} {t : ℝ} {P : Finset Plane}

private lemma move_into_pack (hn : 2 ≤ n) (ht : 0 < t)
    (hr : Room n t) (hp : Pack t P) (hmax : ∀ Q, Pack t Q → Q.card ≤ P.card)
    {x : Fin n → Plane} (hx : x ∈ levelAt N B t) :
    n ≤ P.card ∧
    score (allPairs (Fin n)) x ≤ (P.card:ℝ)^2 *
      optimum (fun i : P => i.val) (prob P) ((n:ℝ)/P.card) + 26*t*(n:ℝ)^2 := by
  obtain ⟨y,hy,hd,hdist⟩ := transport ht hx hr
  have hcard := fits ht hmax y hy hd
  obtain ⟨f,hf,hf'⟩ := representatives ht hp hmax hcard ∅ y (fun i _ => hy i)
    (fun i _ j _ => hd i j)
  rw [Fintype.card_fin] at hcard hdist
  refine ⟨hcard,?_⟩
  have hm : ∑ i, ‖x i-f i‖ ≤ 13*t*n := by
    calc
      _ ≤ ∑ i, (‖x i-y i‖+t) := sum_le_sum fun i _ =>
        (norm_sub_le_norm_sub_add_norm_sub _ (y i) _).trans
          (add_le_add_left ((hf' i).2 (notMem_empty _)) _)
      _ ≤ _ := by
        rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        linarith only [hdist]
  have hs := score_change x f
  rw [Fintype.card_fin] at hs
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hdiff := hs.trans (mul_le_mul_of_nonneg_left hm (by linarith))
  let g : Fin n → P := fun i => ⟨f i,(hf' i).1⟩
  have hinj : Function.Injective g := fun _ _ h => hf (congrArg Subtype.val h)
  obtain ⟨w,hw,he⟩ := score_binary (fun i : P => i.val) hinj
  change JumpEnergy.energy _ w = score (allPairs (Fin n)) f at he
  have hpos : 0 < (Fintype.card P:ℝ) := by
    rw [Fintype.card_coe]
    exact_mod_cast (show 0 < P.card by omega)
  have hu := normalized_upper (fun i : P => i.val) hpos hw
  rw [Fintype.card_coe,he] at hu
  linarith only [hu,hdiff,mul_nonneg ht.le (Nat.cast_nonneg (α := ℝ) n)]

private lemma compare_normalized {x y n k t : ℝ}
    (hn : 0 < n) (hk : 0 < k) (ht : 0 < t)
    (hu : x ≤ k^2*y + 26*t*n^2) (hl : k^2*y ≤ x + 2*n) :
    |x/n^2 - y/(n/k)^2| ≤ 26*t + 2/n := by
  rw [show y/(n/k)^2 = k^2*y/n^2 by field_simp,← sub_div,abs_div,abs_of_pos (sq_pos_of_pos hn)]
  apply (div_le_iff₀ (sq_pos_of_pos hn)).mpr
  rw [add_mul,show 2/n * n^2 = 2*n by field_simp]
  have hp : 0 ≤ 26*t*n^2 := by positivity
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem packing_error (hn : 2 ≤ n) (ht : 0 < t) (hr : Room n t)
    (hp : Pack t P) (hmax : ∀ Q, Pack t Q → Q.card ≤ P.card) :
    |2 * value n t / (n:ℝ)^2 -
        optimum (fun i : P => i.val) (prob P) ((n:ℝ)/P.card) / ((n:ℝ)/P.card)^2|
      ≤ 26*t + 2/(n:ℝ) := by
  have hc := (square_compact (Fin n)).of_isClosed_subset (isClosed_level N B (t^2) 0)
    (level_subset_zero t)
  have hne : (levelAt (V := Fin n) N B t).Nonempty := by
    obtain ⟨s,hs,w,hw⟩ := hr
    exact ⟨w,nested ht.le hs.le hw⟩
  obtain ⟨⟨x,hx,he⟩,hm⟩ := attained (allPairs (Fin n)) hc hne
  obtain ⟨hcard,hu⟩ := move_into_pack hn ht hr hp hmax hx
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hk : 0 < (P.card:ℝ) := by exact_mod_cast (show 0 < P.card by omega)
  have hpc : 0 < (Fintype.card P:ℝ) := by rwa [Fintype.card_coe]
  have hfit : n ≤ Fintype.card P := by rwa [Fintype.card_coe]
  obtain ⟨f,hf,hlo⟩ := normalized_lower (fun i : P => hp.1 i.val i.property) hfit hpc
  rw [Fintype.card_coe] at hlo
  have hy : (fun i : Fin n => (f i).val) ∈ Trace N B (t^2) :=
    strict_trace ht (fun i => hp.1 _ (f i).property)
      (fun i j hij => hp.2 _ (f i).property _ (f j).property
        (fun e => hij (hf (Subtype.ext e))))
  have hle := hm _ (trace_subset_level _ _ _ hy)
  rw [← he] at hle
  rw [show 2*value n t = score (allPairs (Fin n)) x by
    delta value
    rw [he,best,levelAt];ring]
  exact compare_normalized hn' hk ht hu (hlo.trans (add_le_add_right hle _))

end Separation.Square.Jump
