import Separation.JumpSize

/-! # Strict feasibility throughout the normalized dense regime -/
noncomputable section
namespace Separation.Square.Jump
open Geometry Filter Topology

def alpha := Real.sqrt 3 / 2
def unit (n : ℕ) := (Real.sqrt (alpha * n))⁻¹

lemma alpha_pos : 0 < alpha := by unfold alpha; positivity
lemma alpha_sq : alpha^2 = 3/4 := by
  unfold alpha
  rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  norm_num
lemma unit_pos {n : ℕ} (hn : 0 < n) : 0 < unit n := by
  have := alpha_pos
  unfold unit
  positivity

def node (i j : ℕ) : Plane := WithLp.toLp 2 ![(i:ℝ) + (j%2:ℕ)/2, (j:ℝ)*alpha]

private lemma apart {i j k l : ℕ} (h : i ≠ k ∨ j ≠ l) :
    1 ≤ ‖node i j-node k l‖^2 := by
  rw [norm_eq, PiLp.sub_apply,PiLp.sub_apply]
  change 1 ≤ ((i:ℝ) + (j%2:ℕ)/2 - ((k:ℝ) + (l%2:ℕ)/2))^2 +
    ((j:ℝ)*alpha-(l:ℝ)*alpha)^2
  rw [← sub_mul, mul_pow,alpha_sq]
  have step {a b : ℕ} : a < b → (a:ℝ)+1 ≤ b :=
    fun hh => by exact_mod_cast hh
  rcases eq_or_ne j l with rfl|hne
  · rw [add_sub_add_right_eq_sub,sub_self]
    rcases lt_or_gt_of_ne (h.resolve_right (by simp)) with hi|hi
    · nlinarith [step hi]
    · nlinarith [step hi]
  by_cases hpar : j%2 = l%2
  · rcases lt_or_gt_of_ne hne with hj|hj
    · have hj' : (j:ℝ)+2 ≤ l := by exact_mod_cast (by omega : j+2 ≤ l)
      nlinarith [sq_nonneg ((i:ℝ) + (j%2:ℕ)/2 - ((k:ℝ) + (l%2:ℕ)/2))]
    have hj' : (l:ℝ)+2 ≤ j := by exact_mod_cast (by omega : l+2 ≤ j)
    nlinarith [sq_nonneg ((i:ℝ) + (j%2:ℕ)/2 - ((k:ℝ) + (l%2:ℕ)/2))]
  have h1 : 1 ≤ ((j:ℝ)-l)^2 := by
    rcases lt_or_gt_of_ne hne with hj|hj <;> nlinarith [step hj]
  have h2 : 2*i + j%2 ≠ 2*k + l%2 := by omega
  rcases lt_or_gt_of_ne h2 with e|e <;> have he := step e <;> push_cast at he <;> nlinarith

private theorem lattice {m k : ℕ} {T : ℝ} (ht : 0 < T)
    (hm : (m:ℝ) ≤ T) (hk : (k:ℝ)*alpha ≤ T) :
    (fun p : Fin m × Fin k => T⁻¹ • node p.1.val p.2.val) ∈ levelAt N B T⁻¹ := by
  constructor
  · intro p q hpq
    have hne : p.1.val ≠ q.1.val ∨ p.2.val ≠ q.2.val := by
      by_contra! hh
      exact hpq (Prod.ext (Fin.ext hh.1) (Fin.ext hh.2))
    rw [add_zero,← smul_sub,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    exact le_mul_of_one_le_right (sq_nonneg _) (apart hne)
  intro p
  apply inside_iff.mp
  intro a
  have hi : (p.1.val:ℝ)+1 ≤ m := by exact_mod_cast p.1.isLt
  have hj : (p.2.val:ℝ) ≤ k := by exact_mod_cast p.2.isLt.le
  have ho : ((p.2.val%2:ℕ):ℝ) ≤ 1 := by exact_mod_cast (by omega : p.2.val%2 ≤ 1)
  have hp := alpha_pos
  change 0 ≤ (T⁻¹ • node p.1.val p.2.val) a ∧ (T⁻¹ • node p.1.val p.2.val) a ≤ 1
  rw [PiLp.smul_apply,smul_eq_mul,← div_eq_inv_mul,div_le_iff₀ ht]
  fin_cases a
  · change 0 ≤ ((p.1.val:ℝ)+(p.2.val%2:ℕ)/2)/T ∧
      (p.1.val:ℝ)+(p.2.val%2:ℕ)/2 ≤ 1*T
    exact ⟨by positivity,by linarith⟩
  change 0 ≤ (p.2.val:ℝ)*alpha/T ∧ (p.2.val:ℝ)*alpha ≤ 1*T
  exact ⟨by positivity, by simpa using (mul_le_mul_of_nonneg_right hj hp.le).trans hk⟩

/-- A nonasymptotic feasible spacing. Both floors are absorbed by a unit
margin in the reciprocal spacing. -/
theorem triangle_feasible (n : ℕ) :
    (levelAt (V := Fin n) N B (Real.sqrt (alpha*n)+1)⁻¹).Nonempty := by
  let x := Real.sqrt (alpha*n)
  have hp := alpha_pos
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have ha : alpha ≤ 1 := by nlinarith [alpha_sq]
  let m := ⌊x+1⌋₊
  let k := ⌊(x+1)/alpha⌋₊
  have hm : x ≤ m := by unfold m; linarith [Nat.lt_floor_add_one (x+1)]
  have hk : x ≤ k*alpha := by
    have hh := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one ((x+1)/alpha))
    unfold k
    linarith
  have hmk : (n:ℝ) ≤ m*(k:ℝ) := by
    apply le_of_mul_le_mul_left _ hp
    have h := mul_le_mul hm hk hx (Nat.cast_nonneg _)
    rw [← pow_two,show x^2 = alpha*n from Real.sq_sqrt (by positivity)] at h
    linarith
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n) (β := Fin m × Fin k)
    (by simp only [Fintype.card_fin,Fintype.card_prod];exact_mod_cast hmk)
  have hf := lattice (m := m) (k := k) (T := x+1) (by positivity)
    (Nat.floor_le (by positivity)) ((le_div_iff₀ hp).mp (Nat.floor_le (by positivity)))
  exact ⟨_,fun i j h => hf.1 (e i) (e j) (e.injective.ne h),fun i => hf.2 (e i)⟩

theorem eventually_room {b : ℝ} (hb : b < 1) :
    ∀ᶠ n : ℕ in atTop, Room n (b*unit n) := by
  have hp := alpha_pos
  have hv : 0 < 1-b := by linarith
  have h : Tendsto (fun n : ℕ => alpha*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hp
  filter_upwards [h.eventually (eventually_gt_atTop ((1/(1-b))^2)),eventually_gt_atTop 0]
    with n hx hn
  refine ⟨_,?_,triangle_feasible n⟩
  have ho : 0 < Real.sqrt (alpha*n) := by positivity
  have hl : 1/(1-b) ≤ Real.sqrt (alpha*n) := Real.le_sqrt_of_sq_le hx.le
  rw [unit,← div_eq_mul_inv,← one_div,div_lt_div_iff₀ ho (by positivity)]
  linarith [(div_le_iff₀ hv).mp hl]

end Separation.Square.Jump
