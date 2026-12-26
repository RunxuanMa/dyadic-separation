import Separation.JumpPotentialAxis

/-! # A uniform upper bound on the number of points in any narrow strip -/
noncomputable section
namespace Separation.Square.Jump.Frame
open Finset
open scoped Classical

private lemma bin_diff {u v r c : ℝ}
    (hu : 0 ≤ (u+c)*(200*r)) (hv : 0 ≤ (v+c)*(200*r))
    (he : ⌊(u+c)*(200*r)⌋₊ = ⌊(v+c)*(200*r)⌋₊) :
    (200*r)^2 * (u-v)^2 < 1 := by
  have h := half_cell hu hv he
  have hn := abs_nonneg ((u+c)*(200*r) - (v+c)*(200*r))
  have hi := (sq_lt_sq₀ hn (by norm_num : (0:ℝ) ≤ 1)).mpr h
  rw [sq_abs] at hi
  linarith only [hi]

private lemma bin_count {n : ℕ} (hn : 1000000000000 ≤ n) :
    ((⌊800*Real.sqrt n⌋₊+1:ℕ):ℝ) * ((⌊Real.sqrt n/25000⌋₊+1:ℕ):ℝ) ≤ (n:ℝ)/2 := by
  let r := Real.sqrt n
  have hr : 1000000 ≤ r := Real.le_sqrt_of_sq_le (by
    have hn' : (1000000000000:ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  have hr' : 0 ≤ r := Real.sqrt_nonneg _
  have h₁ : ((⌊800*r⌋₊+1:ℕ):ℝ) ≤ 801*r := by
    push_cast
    linarith only [hr, Nat.floor_le (by positivity : 0 ≤ 800*r)]
  have h₂ : ((⌊r/25000⌋₊+1:ℕ):ℝ) ≤ r/10000 := by
    push_cast
    linarith only [hr, Nat.floor_le (by positivity : 0 ≤ r/25000)]
  have h₃ : r^2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
  exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans
    (by linarith only [h₃, sq_nonneg r])

/-- In a frame centered at z, count cells intersected by the strip around
the line with direction d. Each cell holds at most one point. -/
theorem strip_bound {n : ℕ} {x : Fin n → Plane} {t : ℝ} {d z : Plane}
    (hn : 1000000000000 ≤ n) (ht : 1/100 ≤ t * Real.sqrt n)
    (hx : ∀ i, Inside (x i)) (hd : ∀ i j, i ≠ j → t ≤ ‖x i-x j‖)
    (hne : d ≠ 0) (hz : Inside z) :
    ((univ.filter (fun i => |perp d (x i-z)| ≤ 1/10000000)).card : ℝ) ≤ (n:ℝ)/2 := by
  let r := Real.sqrt n
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  let S := univ.filter (fun i => |perp d (x i-z)| ≤ 1/10000000)
  let u (i : S) := para d (x i.val-z)
  let v (i : S) := perp d (x i.val-z)
  have hu (i : S) : -2 ≤ u i ∧ u i ≤ 2 := abs_le.mp (para_bound hne (hx _) hz)
  have hv (i : S) : -(1/10000000) ≤ v i ∧ v i ≤ 1/10000000 :=
    abs_le.mp (mem_filter.mp i.property).2
  have hu' (i : S) : 0 ≤ (u i+2)*(200*r) :=
    mul_nonneg (by linarith only [(hu i).1]) (by positivity)
  have hv' (i : S) : 0 ≤ (v i+1/10000000)*(200*r) :=
    mul_nonneg (by linarith only [(hv i).1]) (by positivity)
  let cell (i : S) : Fin (⌊800*r⌋₊+1) × Fin (⌊r/25000⌋₊+1) :=
    (⟨⌊(u i+2)*(200*r)⌋₊, Nat.lt_succ_of_le (Nat.floor_mono
      (by linarith only [mul_le_mul_of_nonneg_right (hu i).2 hr]))⟩,
     ⟨⌊(v i+1/10000000)*(200*r)⌋₊, Nat.lt_succ_of_le (Nat.floor_mono
      (by linarith only [mul_le_mul_of_nonneg_right (hv i).2 hr]))⟩)
  have inj : Function.Injective cell := by
    intro i j he
    by_contra hij
    have h₁ := bin_diff (hu' i) (hu' j) (congrArg (fun p => p.1.val) he)
    have h₂ := bin_diff (hv' i) (hv' j) (congrArg (fun p => p.2.val) he)
    have hd' := hd i.val j.val (fun he' => hij (Subtype.ext he'))
    have hd'' : (2:ℝ) ≤ 200*r*‖x i.val-x j.val‖ := by
      change 1/100 ≤ t*r at ht
      linarith only [ht,mul_le_mul_of_nonneg_right hd' hr]
    have hg := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hd'' 2
    rw [mul_pow, ← distance hne _ _ z] at hg
    unfold u at h₁
    unfold v at h₂
    linarith only [h₁,h₂,hg]
  have h := Fintype.card_le_of_injective cell inj
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
  change (S.card : ℝ) ≤ _
  have hc : (S.card : ℝ) ≤ ((⌊800*r⌋₊+1:ℕ):ℝ) * ((⌊r/25000⌋₊+1:ℕ):ℝ) := by
    exact_mod_cast h
  exact hc.trans (bin_count hn)

end Separation.Square.Jump.Frame
