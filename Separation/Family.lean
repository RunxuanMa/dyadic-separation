import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# The all-depth family

This file checks three independent parts of the argument.
* The multiplicity count on a collapsed path and the resulting vertex score comparison.
* The discrete comparison and rigidity of the nearby maximizing branch.
* The exact normalized limit of the successive radicals at every positive depth.

The realization of the Gram matrix, the geometric score estimates and localization
are external to these results. In particular the score comparison uses scalar
inequalities supplied by the geometric argument.
-/

open Finset Filter
open scoped Topology

namespace Separation.Family

section Path

/-- A path of length d has occupancy numbers m 0, ..., m d. -/
def holes (m : ℕ → ℕ) (d : ℕ) : ℕ :=
  ∑ i ∈ range (d+1), if m i = 0 then 1 else 0

/-- Twice the number of unordered coincident pairs. -/
def collisions (m : ℕ → ℕ) (d : ℕ) : ℕ :=
  ∑ i ∈ range (d+1), m i * (m i - 1)

/-- Number of unordered pairs occupying adjacent vertices. -/
def neighbours (m : ℕ → ℕ) (d : ℕ) : ℕ :=
  ∑ i ∈ range d, m i * m (i+1)

theorem excess_eq_holes {m : ℕ → ℕ} {d : ℕ}
    (total : ∑ i ∈ range (d+1), m i = d+1) :
    ∑ i ∈ range (d+1), (m i - 1) = holes m d := by
  have eqn : (∑ i ∈ range (d+1), (m i - 1)) + (d+1) =
      (∑ i ∈ range (d+1), m i) + holes m d := by
    calc
      _ = (∑ i ∈ range (d+1), (m i - 1)) + (∑ _ ∈ range (d+1), (1 : ℕ)) := by simp
      _ = _ := by
        unfold holes
        rw [← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        split <;> omega
  omega

theorem occupancy_bounds {m : ℕ → ℕ} {d : ℕ}
    (total : ∑ i ∈ range (d+1), m i = d+1) :
    2 * holes m d ≤ collisions m d ∧ m d ≤ holes m d + 1 := by
  rw [← excess_eq_holes total]
  constructor
  · unfold collisions
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases h : 2 ≤ m i
    · exact Nat.mul_le_mul_right _ h
    · have : m i - 1 = 0 := by omega
      simp [this]
  · rw [sum_range_succ]
    omega

/-- The endpoint correction keeps track of the one edge lost at an endpoint. -/
theorem path_count (m : ℕ → ℕ) (d : ℕ) :
    d + (if m 0 = 0 then 1 else 0) + (if m d = 0 then 1 else 0) ≤
      neighbours m d + 2 * holes m d := by
  unfold holes neighbours
  induction d with
  | zero => rw [sum_range_succ, sum_range_zero, sum_range_zero]; omega
  | succ d ih =>
    rw [sum_range_succ (fun i => m i * m (i + 1)), sum_range_succ _ (d+1)]
    have h : 1 ≤ m d * m (d+1) + (if m d = 0 then 1 else 0) +
        (if m (d+1) = 0 then 1 else 0) := by
      by_cases e : m d = 0
      · simp [e]
      by_cases f : m (d+1) = 0
      · simp [f]
      have := Nat.mul_pos (Nat.pos_of_ne_zero e) (Nat.pos_of_ne_zero f)
      omega
    omega

/-- If the path has no hole then every vertex occurs exactly once. -/
theorem full_path {m : ℕ → ℕ} {d : ℕ}
    (total : ∑ i ∈ range (d+1), m i = d+1) (full : holes m d = 0)
    {i : ℕ} (hi : i ≤ d) : m i = 1 := by
  have mem : i ∈ range (d+1) := mem_range.mpr (by omega)
  have h : (m i - 1) ≤ holes m d := by
    rw [← excess_eq_holes total]
    exact single_le_sum (f := fun j => m j - 1) (fun _ _ => Nat.zero_le _) mem
  have p : (if m i = 0 then 1 else 0 : ℕ) ≤ holes m d :=
    single_le_sum (f := fun j => if m j = 0 then 1 else 0) (fun _ _ => Nat.zero_le _) mem
  split at p <;> omega

/-- Score lost in the collapse, relative to one point at every old vertex.
The two scores have the same baseline of sqrt(2) per unordered pair. -/
noncomputable def pathLoss (m : ℕ → ℕ) (d : ℕ) : ℝ :=
  Real.sqrt 2 * (collisions m d : ℝ) / 2 +
    (Real.sqrt 2 - 1) * ((neighbours m d : ℝ) - d)

theorem path_loss_bound {m : ℕ → ℕ} {d : ℕ}
    (total : ∑ i ∈ range (d+1), m i = d+1) :
    (2 - Real.sqrt 2) * (holes m d : ℝ) ≤ pathLoss m d := by
  have hc : (2 : ℝ) * holes m d ≤ collisions m d := by
    exact_mod_cast (occupancy_bounds total).1
  have hadj : d ≤ neighbours m d + 2 * holes m d := by
    have := path_count m d
    omega
  have ha : (d : ℝ) ≤ neighbours m d + 2 * (holes m d : ℝ) := by exact_mod_cast hadj
  have hp := Real.sqrt_nonneg 2
  have hr : 0 ≤ Real.sqrt 2 - 1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  unfold pathLoss
  linarith only [mul_le_mul_of_nonneg_left hc hp, mul_le_mul_of_nonneg_left ha hr]

/-- Reversing the collapse costs at most w/4 at epsilon = 1/(4d).
Here w is the number of copies of W. -/
theorem vertex_loss_bound {m : ℕ → ℕ} {d w : ℕ} {loss : ℝ}
    (total : ∑ i ∈ range (d+1), m i = d+1) (hw : w ≤ m d)
    (gain : pathLoss m d - w / 4 ≤ loss) (missing : 0 < holes m d) :
    (3 / 2 - Real.sqrt 2) * (holes m d : ℝ) ≤ loss ∧ 0 < loss := by
  have h : w ≤ 2 * holes m d := by
    have := (occupancy_bounds total).2
    omega
  have hw' : (w : ℝ) ≤ 2 * (holes m d : ℝ) := by exact_mod_cast h
  have bound : (3 / 2 - Real.sqrt 2) * (holes m d : ℝ) ≤ loss := by
    linarith only [hw', gain, path_loss_bound total]
  have pos : 0 < 3 / 2 - Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact ⟨bound, lt_of_lt_of_le (mul_pos pos (by exact_mod_cast missing)) bound⟩

noncomputable def gradient (d : ℕ) : ℝ :=
  if d = 2 then 1 / Real.sqrt 2 else (d + 1 : ℝ) / (2 * Real.sqrt 2)

theorem gradient_lower {d : ℕ} (hd : 2 ≤ d) : 1 / 2 ≤ gradient d := by
  have hs : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold gradient
  split <;> rw [le_div_iff₀ (by positivity)] <;> linarith

/-- A nonnegative score surplus over V forces exactly its old multiplicities,
provided the collapse estimate and the one-replacement tangent estimate hold. -/
theorem vertex_rigidity {m : ℕ → ℕ} {d w : ℕ} {loss ε : ℝ}
    (hd : 2 ≤ d) (total : ∑ i ∈ range (d+1), m i = d+1) (hw : w ≤ m d)
    (eps : 0 < ε) (size : (d : ℝ) * ε = 1/4)
    (gain : pathLoss m d - w / 4 ≤ loss)
    (tangent : holes m d = 0 → w = 1 →
      gradient d * ε - d * ε ^ 2 / 2 ≤ loss)
    (competitive : loss ≤ 0) :
    w = 0 ∧ ∀ i ≤ d, m i = 1 := by
  have full : holes m d = 0 := by
    by_contra h
    exact (not_lt.mpr competitive) (vertex_loss_bound total hw gain (Nat.pos_of_ne_zero h)).2
  have ones : ∀ i ≤ d, m i = 1 := fun _ hi => full_path total full hi
  refine ⟨?_, ones⟩
  by_contra h
  have one : w = 1 := by have := ones d le_rfl; omega
  have hsize := congrArg (fun t => t * ε) size
  dsimp at hsize
  linarith only [hsize, eps, tangent full one, competitive,
    mul_le_mul_of_nonneg_right (gradient_lower hd) eps.le]

end Path

section Comparison

/-- Scalar consequences of the contact estimates in the geometric proof.
The first deficit β 1 also includes the initial wall error α 1.
The small parameter σ bounds both the contact sums and the error coefficient. -/
structure ContactChain (d : ℕ) (a b β : ℕ → ℝ) (σ : ℝ) : Prop where
  small : 0 ≤ σ ∧ σ ≤ 1/2
  a0 : a 0 = 0
  b0 : b 0 = 0
  β0 : β 0 = 0
  nonneg : ∀ i ≤ d, 0 ≤ β i
  upper : ∀ i ≤ d, b i + a i ≤ σ
  pos : ∀ i < d, 0 < b (i+1) + a (i+1)
  comparison : ∀ i < d,
    (2 - (b i + a i)) * (b i - a i) + β (i+1) - σ * β i ≤
      (b (i+1) + a (i+1)) * (b (i+1) - a (i+1))

/-- The full error, excluding the leading displacement in the last slot. -/
noncomputable def errors (a b β : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ range j, ((b i - a i) + β (i+1))

namespace ContactChain

variable {d : ℕ} {a b β : ℕ → ℝ} {σ : ℝ}
variable (C : ContactChain d a b β σ)
include C

theorem step {i : ℕ} (hi : i < d) (prev : β i ≤ b i - a i) :
    0 ≤ b (i+1) - a (i+1) ∧
    b i - a i + β (i+1) ≤ σ * (b (i+1) - a (i+1)) := by
  have p : 0 ≤ b i - a i := (C.nonneg i hi.le).trans prev
  have q : 0 ≤ β (i+1) := C.nonneg _ hi
  have aux : 1 + σ ≤ 2 - (b i + a i) := by linarith [C.upper i hi.le, C.small.2]
  have h : b i - a i + β (i+1) ≤
      (b (i+1) + a (i+1)) * (b (i+1) - a (i+1)) := by
    linarith only [C.comparison i hi, mul_le_mul_of_nonneg_right aux p,
      mul_le_mul_of_nonneg_left prev C.small.1]
  have pos := C.pos i hi
  have hn : 0 ≤ b (i+1) - a (i+1) := by
    by_contra! neg
    exact (not_lt.mpr ((add_nonneg p q).trans h)) (mul_neg_of_pos_of_neg pos neg)
  exact ⟨hn, h.trans (mul_le_mul_of_nonneg_right (C.upper _ hi) hn)⟩

theorem dominates {j : ℕ} (hj : j ≤ d) : β j ≤ b j - a j := by
  induction j with
  | zero => simp [C.β0, C.b0, C.a0]
  | succ i ih =>
    have prev := ih (Nat.le_of_succ_le hj)
    obtain ⟨hn, h⟩ := C.step hj prev
    have p := (C.nonneg _ (Nat.le_of_succ_le hj)).trans prev
    linarith only [h, p, hn, mul_le_mul_of_nonneg_right C.small.2 hn]

theorem excess_nonneg {j : ℕ} (hj : j ≤ d) : 0 ≤ b j - a j :=
  (C.nonneg j hj).trans (C.dominates hj)

/-- Uniform in the number of scales. -/
theorem errors_bound {j : ℕ} (hj : j ≤ d) :
    errors a b β j ≤ 2 * σ * (b j - a j) := by
  induction j with
  | zero => simp [errors, C.b0, C.a0]
  | succ i ih =>
    have hi := Nat.le_of_succ_le hj
    have h := (C.step hj (C.dominates hi)).2
    have aux : 2 * σ ≤ 1 := by linarith [C.small.2]
    unfold errors at *
    rw [sum_range_succ]
    linarith only [ih hi, h, C.nonneg _ hj,
      mul_le_mul_of_nonneg_right aux (C.excess_nonneg hi)]

theorem terminal_rigidity {j : ℕ} (hj : j ≤ d) (eq : b j = a j) :
    ∀ i ≤ j, b i = a i ∧ β i = 0 := by
  induction j with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    simp [this, eq, C.β0]
  | succ j ih =>
    have h := (C.step hj (C.dominates (Nat.le_of_succ_le hj))).2
    rw [eq, sub_self, mul_zero] at h
    have hn := C.nonneg _ hj
    have hb := C.excess_nonneg (Nat.le_of_succ_le hj)
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl | lt
    · exact ⟨eq, by linarith⟩
    · exact ih (Nat.le_of_succ_le hj) (by linarith) i (Nat.le_of_lt_succ lt)

/-- Given a first-order score estimate, a competing score cannot exceed the
radical branch. Equality forces agreement in every displacement and deficit. -/
theorem optimality {L g score target : ℝ} (hL : 0 ≤ L)
    (strict : 2 * L * σ < g)
    (estimate : score - target ≤ -(g * (b d - a d)) + L * errors a b β d) :
    score ≤ target ∧ (target ≤ score → ∀ i ≤ d, b i = a i ∧ β i = 0) := by
  have h : score - target ≤ (2 * L * σ - g) * (b d - a d) := by
    linarith only [estimate, mul_le_mul_of_nonneg_left (C.errors_bound le_rfl) hL]
  have hn := C.excess_nonneg (j := d) le_rfl
  have hs := sub_neg.mpr strict
  refine ⟨sub_nonpos.mp (h.trans (mul_nonpos_of_nonpos_of_nonneg hs.le hn)), ?_⟩
  intro hge
  apply C.terminal_rigidity le_rfl
  by_contra ne
  have hp : 0 < b d - a d := lt_of_le_of_ne hn (Ne.symm (sub_ne_zero.mpr ne))
  exact (not_lt.mpr ((sub_nonneg.mpr hge).trans h)) (mul_neg_of_neg_of_pos hs hp)

end ContactChain
end Comparison

section Radicals

/-- Exact displacements in the proposed tuple. -/
noncomputable def radical : ℕ → ℝ → ℝ
  | 0, _ => 0
  | d+1, h => Real.sqrt (2*h + h^2 + 2*radical d h - (radical d h)^2)

/-- The scale h^(1/2^d). -/
noncomputable def scale : ℕ → ℝ → ℝ
  | 0, h => h
  | d+1, h => Real.sqrt (scale d h)

noncomputable def coefficient (d : ℕ) : ℝ :=
  (2 : ℝ) ^ (1 - (1/2 : ℝ)^d)

theorem scale_eq (d : ℕ) {h : ℝ} (hp : 0 < h) :
    scale d h = h ^ ((1/2 : ℝ)^d) := by
  induction d with
  | zero => simp [scale]
  | succ d ih =>
    rw [scale, ih, Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le, pow_succ]

theorem scale_pos (d : ℕ) {h : ℝ} (hp : 0 < h) : 0 < scale d h := by
  rw [scale_eq d hp]
  exact Real.rpow_pos_of_pos hp _

theorem coefficient_succ (d : ℕ) :
    coefficient (d+1) = Real.sqrt (2 * coefficient d) := by
  unfold coefficient
  have prod : (2 : ℝ) * (2 : ℝ) ^ (1 - (1/2 : ℝ)^d) =
      (2 : ℝ) ^ (1 + (1 - (1/2 : ℝ)^d)) := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  rw [prod, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  rw [pow_succ]
  ring

private theorem right_pos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h :=
  self_mem_nhdsWithin

private theorem right_zero : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem scale_zero (d : ℕ) : Tendsto (scale d) (𝓝[>] 0) (𝓝 0) := by
  induction d with
  | zero => exact right_zero
  | succ d ih =>
    simpa only [Real.sqrt_zero] using ih.sqrt

theorem radical_zero (d : ℕ) : Tendsto (radical d) (𝓝[>] 0) (𝓝 0) := by
  induction d with
  | zero => exact tendsto_const_nhds
  | succ d ih =>
    have h := (((right_zero.const_mul 2).add (right_zero.pow 2)).add
      (ih.const_mul 2)).sub (ih.pow 2)
    simpa using h.sqrt

theorem radical_nonneg (d : ℕ) (h : ℝ) : 0 ≤ radical d h := by
  cases d
  · exact le_rfl
  · exact Real.sqrt_nonneg _

/-- Each prescribed contact has the required squared length on a right neighbourhood. -/
theorem exact_contact (d : ℕ) : ∀ᶠ h : ℝ in 𝓝[>] 0,
    0 < radical (d+1) h ∧ (1 - radical d h)^2 + (radical (d+1) h)^2 = (1+h)^2 := by
  have bound := (radical_zero d).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  refine (right_pos.and bound).mono ?_
  intro h cond
  obtain ⟨hp, hb⟩ := cond
  change radical d h < 1 at hb
  have rad : 0 < 2*h + h^2 + 2*radical d h - (radical d h)^2 := by
    nlinarith [radical_nonneg d h]
  rw [radical, Real.sq_sqrt rad.le]
  exact ⟨Real.sqrt_pos.2 rad, by ring⟩

private theorem normalized_spacing (d : ℕ) :
    Tendsto (fun h : ℝ => (2*h+h^2) / scale d h) (𝓝[>] 0)
      (𝓝 (if d = 0 then 2 else 0)) := by
  induction d with
  | zero =>
    simp only [if_true]
    have lim : Tendsto (fun h : ℝ => 2 + h) (𝓝[>] 0) (𝓝 2) := by
      simpa using right_zero.const_add 2
    apply lim.congr'
    refine right_pos.mono ?_
    intro h hp
    change 2 + h = (2*h+h^2) / h
    field_simp
  | succ d ih =>
    have lim := ih.mul (scale_zero (d+1))
    rw [mul_zero] at lim
    simp only [Nat.succ_ne_zero, if_false]
    apply lim.congr'
    refine right_pos.mono ?_
    intro h hp
    change (2*h+h^2) / scale d h * scale (d+1) h = (2*h+h^2) / scale (d+1) h
    rw [eq_div_iff (ne_of_gt (scale_pos (d+1) hp)), mul_assoc, ← sq,
      show scale (d+1) h = Real.sqrt (scale d h) by rfl,
      Real.sq_sqrt (scale_pos d hp).le]
    exact div_mul_cancel₀ _ (ne_of_gt (scale_pos d hp))

private theorem radical_quotient (d : ℕ) {h : ℝ} (hp : 0 < h) :
    radical (d+1) h / scale (d+1) h =
      Real.sqrt ((2*h+h^2) / scale d h +
        (2 - radical d h) * (radical d h / scale d h)) := by
  rw [radical, scale, ← Real.sqrt_div' _ (scale_pos d hp).le]
  congr 1
  ring

/-- The exact normalized leading term of each radical. -/
theorem radical_limit (d : ℕ) :
    Tendsto (fun h : ℝ => radical (d+1) h / scale (d+1) h)
      (𝓝[>] 0) (𝓝 (coefficient (d+1))) := by
  induction d with
  | zero =>
    have lim := (normalized_spacing 0).sqrt
    rw [coefficient_succ, show coefficient 0 = 1 by simp [coefficient], mul_one]
    apply lim.congr'
    refine right_pos.mono ?_
    intro h hp
    exact ((radical_quotient 0 hp).trans (by simp [radical])).symm
  | succ d ih =>
    have lim := ((normalized_spacing (d+1)).add
      (((radical_zero (d+1)).const_sub 2).mul ih)).sqrt
    simp only [Nat.succ_ne_zero, if_false, zero_add, sub_zero] at lim
    rw [coefficient_succ (d+1)]
    apply lim.congr'
    exact right_pos.mono fun h hp => (radical_quotient (d+1) hp).symm

theorem dyadic_limit {d : ℕ} (hd : 0 < d) :
    Tendsto (fun h : ℝ => radical d h / h ^ ((1/2 : ℝ)^d))
      (𝓝[>] 0) (𝓝 ((2 : ℝ) ^ (1 - (1/2 : ℝ)^d))) := by
  cases d with
  | zero => omega
  | succ d =>
    apply (radical_limit d).congr'
    exact right_pos.mono fun h hp => by dsimp; rw [scale_eq _ hp]

/-- Passing from the displacement law to the score coefficient.
The sole analytic input is the stated quadratic Taylor bound along the branch. -/
theorem value_limit {d : ℕ} (hd : 0 < d) {loss : ℝ → ℝ} {L : ℝ}
    (taylor : ∀ᶠ h : ℝ in 𝓝[>] 0,
      |loss h - gradient d * radical d h| ≤ L * (radical d h)^2) :
    Tendsto (fun h : ℝ => loss h / h ^ ((1/2 : ℝ)^d))
      (𝓝[>] 0) (𝓝 (gradient d * (2 : ℝ) ^ (1 - (1/2 : ℝ)^d))) := by
  have pos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < radical d h := by
    cases d with
    | zero => omega
    | succ d => exact (exact_contact d).mono fun _ p => p.1
  have lo : Tendsto (fun h => gradient d - L * radical d h) (𝓝[>] 0) (𝓝 (gradient d)) := by
    simpa using ((radical_zero d).const_mul L).const_sub (gradient d)
  have hi : Tendsto (fun h => gradient d + L * radical d h) (𝓝[>] 0) (𝓝 (gradient d)) := by
    simpa using ((radical_zero d).const_mul L).const_add (gradient d)
  have slope : Tendsto (fun h => loss h / radical d h) (𝓝[>] 0) (𝓝 (gradient d)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
    · refine (pos.and taylor).mono fun h p => (le_div_iff₀ p.1).mpr ?_
      linarith only [(abs_le.mp p.2).1]
    · refine (pos.and taylor).mono fun h p => (div_le_iff₀ p.1).mpr ?_
      linarith only [(abs_le.mp p.2).2]
  apply (slope.mul (dyadic_limit hd)).congr'
  refine pos.mono ?_
  intro h hp
  dsimp
  rw [← mul_div_assoc, div_mul_cancel₀ _ hp.ne']

end Radicals

section Decomposition

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V]

noncomputable def weight (μ : I → V → ℝ) (f : I → V) : ℝ :=
  ∏ i, μ i (f i)

/-- Transfer of uniqueness from vertex tuples to a convex decomposition.
An independent product of vertex measures supported on permutations of
one fixed list without repeats has singleton support in each coordinate.
Convexity of the objective enters through the displayed Jensen inequality. -/
theorem product_rigidity {μ : I → V → ℝ} {score : (I → V) → ℝ} {value target : ℝ}
    {old : Set V} (nonneg : ∀ i v, 0 ≤ μ i v) (mass : ∀ i, ∑ v, μ i v = 1)
    (upper : ∀ f, score f ≤ target)
    (classify : ∀ f, score f = target → Function.Injective f ∧ Set.range f = old)
    (jensen : value ≤ ∑ f, weight μ f * score f) :
    value ≤ target ∧ (target ≤ value →
      ∃ f, score f = target ∧ ∀ i v, 0 < μ i v ↔ v = f i) := by
  have total : ∑ f, weight μ f = 1 := by
    unfold weight
    rw [← Fintype.prod_sum]
    simp [mass]
  have positive : ∀ f, 0 ≤ weight μ f :=
    fun f => prod_nonneg fun i _ => nonneg i (f i)
  have bound : ∀ f ∈ (univ : Finset (I → V)), weight μ f * score f ≤ weight μ f * target :=
    fun f _ => mul_le_mul_of_nonneg_left (upper f) (positive f)
  have avg : ∑ f, weight μ f * target = target := by rw [← sum_mul, total, one_mul]
  have top := sum_le_sum bound
  refine ⟨jensen.trans (top.trans_eq avg), ?_⟩
  intro hv
  have tight := (sum_eq_sum_iff_of_le bound).mp (le_antisymm top (avg.le.trans (hv.trans jensen)))
  have optimal : ∀ f, weight μ f ≠ 0 → score f = target :=
    fun f hp => mul_left_cancel₀ hp (tight f (mem_univ f))
  obtain ⟨f, _, hpos⟩ := exists_ne_zero_of_sum_ne_zero (ne_of_eq_of_ne total one_ne_zero)
  have support (i : I) : 0 < μ i (f i) := by
    have p := prod_ne_zero_iff.mp hpos i (mem_univ _)
    exact lt_of_le_of_ne (nonneg _ _) (Ne.symm p)
  have hf := optimal f hpos
  refine ⟨f, hf, fun i v => ⟨?_, fun he => he.symm ▸ support i⟩⟩
  intro p
  let g : I → V := Function.update f i v
  have hg : 0 < weight μ g := by
    refine prod_pos fun j _ => ?_
    by_cases eq : j = i
    · subst j
      simpa [g]
    · simpa [g, eq] using support j
  have hit : f i ∈ Set.range g := by
    rw [(classify g (optimal g hg.ne')).2, ← (classify f hf).2]
    exact ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := hit
  by_cases eq : j = i
  · simpa [g, eq] using hj
  · have same : f j = f i := by simpa [g, eq] using hj
    exact (eq ((classify f hf).1 same)).elim

end Decomposition

section Replacement

/-- For j = 0,...,d-1 the old edge is V_d - V_{d-1-j}. -/
noncomputable def oldLength (j : ℕ) : ℝ :=
  if j = 0 then 1 else Real.sqrt 2

/-- Its inner product with the vector u_{d-1}. -/
noncomputable def projection (j : ℕ) : ℝ :=
  if j = 0 then 0 else if j ≤ 2 then 1 else 1/2

/-- Exact gradient of the score at the last vertex in direction u_{d-1},
given the old lengths and projections above. -/
theorem gradient_sum {d : ℕ} (hd : 2 ≤ d) :
    ∑ j ∈ range d, projection j / oldLength j = gradient d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num [sum_range_succ, projection, oldLength, gradient]
  | succ d hd ih =>
    rw [sum_range_succ, ih]
    by_cases h : d = 2
    · subst d
      norm_num [projection, oldLength, gradient]
      ring
    · have h0 : d ≠ 0 := by omega
      have h2 : ¬d ≤ 2 := by omega
      have h3 : d + 1 ≠ 2 := by omega
      simp only [gradient, projection, oldLength, h, h0, h2, h3, if_false, Nat.cast_add,
        Nat.cast_one]
      ring

/-- Tangent upper bound for each distance after replacing V_d by W. -/
theorem replacement_distance (ε : ℝ) (j : ℕ) :
    Real.sqrt (oldLength j ^ 2 - 2 * ε * projection j + ε ^ 2) ≤
      oldLength j - projection j / oldLength j * ε + ε ^ 2 / 2 := by
  have hr : 1 ≤ oldLength j := by
    unfold oldLength
    split
    · exact le_rfl
    · nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hu : 0 ≤ projection j ∧ projection j ≤ 1 := by
    unfold projection
    split_ifs <;> norm_num
  have hrad : 0 ≤ oldLength j ^ 2 - 2 * ε * projection j + ε ^ 2 := by
    nlinarith [sq_nonneg (ε - projection j)]
  set y := Real.sqrt (oldLength j ^ 2 - 2 * ε * projection j + ε ^ 2)
  have hy : y ^ 2 = _ := Real.sq_sqrt hrad
  have hp : 0 < oldLength j := by linarith
  have quo : oldLength j * (projection j / oldLength j) = projection j :=
    mul_div_cancel₀ _ hp.ne'
  apply le_of_mul_le_mul_left _ hp
  linarith only [hy, sq_nonneg (y - oldLength j), mul_le_mul_of_nonneg_right hr (sq_nonneg ε),
    congrArg (fun x => x * ε) quo]

/-- Lower bound on the score lost when the last site alone moves to W. -/
theorem replacement_loss {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) :
    gradient d * ε - d * ε ^ 2 / 2 ≤
      ∑ j ∈ range d, (oldLength j -
        Real.sqrt (oldLength j ^ 2 - 2 * ε * projection j + ε ^ 2)) := by
  calc
    _ = ∑ j ∈ range d, (projection j / oldLength j * ε - ε ^ 2 / 2) := by
      rw [sum_sub_distrib, ← sum_mul, gradient_sum hd, sum_const, card_range, nsmul_eq_mul]
      ring
    _ ≤ _ := sum_le_sum fun j _ => by linarith only [replacement_distance ε j]

end Replacement

section SquaredComparison

/-- A single neighbourhood on which all d exact contacts hold. -/
theorem simultaneous_contacts (d : ℕ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i < d,
      0 < radical (i+1) h ∧
      (1 - radical i h)^2 + (radical (i+1) h)^2 = (1+h)^2 := by
  induction d with
  | zero => exact Eventually.of_forall (by simp)
  | succ d ih =>
    refine (ih.and (exact_contact d)).mono ?_
    intro h p i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
    · exact p.2
    · exact p.1 i hlt

/-- Direct comparison starting from squared lengths. The assumed inequality
is the upper bound on the feasible edge length after projection onto the
maximum faces, including its quadratic error. -/
theorem chain_from_lengths (d : ℕ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ (b β : ℕ → ℝ) (σ : ℝ),
      0 ≤ σ → σ ≤ 1/3 → b 0 = 0 → β 0 = 0 →
      (∀ i ≤ d, 0 ≤ b i) → (∀ i ≤ d, 0 ≤ β i) →
      (∀ i ≤ d, b i + radical i h ≤ σ) →
      (∀ i < d, (1+h)^2 ≤
        (1-b i)^2 + b (i+1)^2 - 2*(1-b i)*β (i+1) + σ*(β i + β (i+1))) →
      ContactChain d (fun i => radical i h) b β σ := by
  refine (simultaneous_contacts d).mono ?_
  intro h contacts b β σ hn hs hb hz hbn hβ hu lengths
  refine ⟨⟨hn, by linarith⟩, rfl, hb, hz, hβ, hu, ?_, ?_⟩
  · exact fun i hi => add_pos_of_nonneg_of_pos (hbn _ hi) (contacts i hi).1
  · intro i hi
    have aux : 1 + σ ≤ 2 * (1 - b i) := by
      linarith only [radical_nonneg i h, hu i hi.le, hs]
    linarith only [(contacts i hi).2, lengths i hi, mul_le_mul_of_nonneg_right aux (hβ _ hi)]

/-- Earlier displacements are uniformly quadratic in the final displacement. -/
theorem earlier_scales (d : ℕ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i < d, radical i h ≤ (radical d h)^2 := by
  induction d with
  | zero => exact Eventually.of_forall (by simp)
  | succ d ih =>
    have small := (radical_zero d).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    refine (((ih.and small).and (exact_contact d)).and right_pos).mono ?_
    rintro h ⟨⟨⟨prev, bound⟩, contact⟩, hp⟩ i hi
    change radical d h < 1 at bound
    have sq : (radical d h)^2 ≤ radical d h := by nlinarith [radical_nonneg d h]
    have step : radical d h ≤ (radical (d+1) h)^2 := by nlinarith [contact.2]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
    · exact step
    · exact ((prev i hlt).trans sq).trans step

end SquaredComparison

section Global

/-- The extra vertex W collapses to the last old index. -/
structure Collapse (V : Type*) (d : ℕ) where
  W : V
  index : V → ℕ
  last : index W = d
  bounded : ∀ v, index v ≤ d
  old_injective : ∀ v w, v ≠ W → w ≠ W → index v = index w → v = w

namespace Collapse

variable {I V : Type*} [Fintype I] [DecidableEq V]
variable {d : ℕ} (C : Collapse V d)

def counts (f : I → V) (i : ℕ) : ℕ :=
  #{j | C.index (f j) = i}

def copies (f : I → V) : ℕ :=
  #{j | f j = C.W}

omit [DecidableEq V] in
theorem total (f : I → V) (size : Fintype.card I = d+1) :
    ∑ i ∈ range (d+1), C.counts f i = d+1 := by
  have mem : (univ : Finset I).toSet.MapsTo (fun j => C.index (f j)) (range (d+1)) :=
    fun j _ => mem_range.mpr (Nat.lt_succ_of_le (C.bounded (f j)))
  unfold counts
  rw [← card_eq_sum_card_fiberwise mem, card_univ, size]

theorem copies_last (f : I → V) : C.copies f ≤ C.counts f d := by
  apply card_le_card
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _, by rw [(mem_filter.mp hj).2, C.last]⟩

/-- The occupancy conclusion implies a permutation of the entire old vertex set. -/
theorem permutation {f : I → V} (none : C.copies f = 0)
    (all : ∀ i ≤ d, C.counts f i = 1) :
    Function.Injective f ∧ Set.range f = {v | v ≠ C.W} := by
  have old (j : I) : f j ≠ C.W := by
    intro eq
    have p : 0 < C.copies f := card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, eq⟩⟩
    omega
  constructor
  · intro j k eq
    obtain ⟨l, hl⟩ := card_eq_one.mp (all _ (C.bounded (f j)))
    have hj : j ∈ ({i | C.index (f i) = C.index (f j)} : Finset I) :=
      mem_filter.mpr ⟨mem_univ _, rfl⟩
    have hk : k ∈ ({i | C.index (f i) = C.index (f j)} : Finset I) :=
      mem_filter.mpr ⟨mem_univ _, by rw [eq]⟩
    rw [hl, mem_singleton] at hj hk
    exact hj.trans hk.symm
  · ext v
    constructor
    · rintro ⟨j, rfl⟩
      exact old j
    · intro hv
      have p : 0 < C.counts f (C.index v) := by rw [all _ (C.bounded v)]; omega
      obtain ⟨j, hj⟩ := card_pos.mp p
      exact ⟨j, C.old_injective _ _ (old j) hv (mem_filter.mp hj).2⟩



variable [DecidableEq I] [Fintype V]

/-- Global comparison on the polytope. The geometric inputs are the gain
bound after reversing a collapse, the exact distance formula for a single
replacement, and the convexity bound for the independent vertex expansion.
The maximizing support, including its uniqueness up to permutation, follows. -/
theorem global_optimality {score : (I → V) → ℝ} {μ : I → V → ℝ}
    {target value ε : ℝ} (hd : 2 ≤ d) (size : Fintype.card I = d+1)
    (eps : 0 < ε) (small : (d : ℝ) * ε = 1/4)
    (gain : ∀ f, pathLoss (C.counts f) d - C.copies f / 4 ≤ target - score f)
    (single : ∀ f, holes (C.counts f) d = 0 → C.copies f = 1 → target - score f =
      ∑ j ∈ range d, (oldLength j -
        Real.sqrt (oldLength j ^ 2 - 2 * ε * projection j + ε ^ 2)))
    (nonneg : ∀ i v, 0 ≤ μ i v) (mass : ∀ i, ∑ v, μ i v = 1)
    (jensen : value ≤ ∑ f, weight μ f * score f) :
    value ≤ target ∧ (target ≤ value →
      ∃ f, Function.Injective f ∧ Set.range f = {v | v ≠ C.W} ∧
        ∀ i v, 0 < μ i v ↔ v = f i) := by
  have rigid (f : I → V) (hf : target ≤ score f) :
      C.copies f = 0 ∧ ∀ i ≤ d, C.counts f i = 1 := by
    apply vertex_rigidity hd (C.total f size) (C.copies_last f) eps small (gain f) _
      (sub_nonpos.mpr hf)
    intro h w
    rw [single f h w]
    exact replacement_loss hd ε
  have upper (f : I → V) : score f ≤ target := by
    by_contra! h
    have bound := gain f
    rw [(rigid f h.le).1, Nat.cast_zero, zero_div, sub_zero] at bound
    have sq : 0 ≤ 2 - Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have ok := (mul_nonneg sq (Nat.cast_nonneg _)).trans
      ((path_loss_bound (C.total f size)).trans bound)
    exact (not_lt.mpr (sub_nonneg.mp ok)) h
  have classify (f : I → V) (hf : score f = target) :
      Function.Injective f ∧ Set.range f = {v | v ≠ C.W} :=
    C.permutation (rigid f hf.ge).1 (rigid f hf.ge).2
  obtain ⟨le, unique⟩ := product_rigidity nonneg mass upper classify jensen
  refine ⟨le, fun h => ?_⟩
  obtain ⟨f, hf, support⟩ := unique h
  exact ⟨f, (classify f hf).1, (classify f hf).2, support⟩



/-- A score counted over both orientations. -/
noncomputable def pairScore (D : I → I → ℝ) : ℝ :=
  (∑ i, ∑ j, D i j) / 2

omit [Fintype V] in
/-- Pairwise triangle bounds imply the gain hypothesis in global_optimality.
Only ordered distances between distinct sites need to be estimated. -/
theorem gain_from_distances (f : I → V) (A B : I → I → ℝ) {target ε : ℝ}
    (size : Fintype.card I = d+1) (small : (d : ℝ) * ε = 1/4)
    (collapsed : target - pathLoss (C.counts f) d = pairScore B)
    (diag : ∀ i, A i i = B i i)
    (triangle : ∀ i j, i ≠ j → A i j - B i j ≤
      (if f i = C.W then ε else 0) + (if f j = C.W then ε else 0)) :
    pathLoss (C.counts f) d - C.copies f / 4 ≤ target - pairScore A := by
  let e : I → ℝ := fun i => if f i = C.W then ε else 0
  have mass : ∑ i, e i = C.copies f * ε := by
    unfold e copies
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  have row (i : I) :
      (∑ j, (A i j - B i j)) ≤
        (Fintype.card I : ℝ) * e i + (∑ j, e j) - 2 * e i := by
    calc
      _ ≤ ∑ j, (e i + e j - (if i = j then 2 * e i else 0)) := by
        refine sum_le_sum fun j _ => ?_
        by_cases eq : i = j
        · subst j
          rw [diag, if_pos rfl]
          linarith
        · rw [if_neg eq, sub_zero]
          exact triangle i j eq
      _ = _ := by
        rw [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
        simp
  have gain := sum_le_sum (s := univ) (fun i _ => row i)
  simp_rw [sum_sub_distrib] at gain
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, mass,
    size, Nat.cast_add, Nat.cast_one] at gain
  have hs := congrArg (fun x => x * (C.copies f : ℝ)) small
  dsimp at hs
  unfold pairScore at *
  linarith only [gain, hs, collapsed]



/-- The path metric here records Euclidean chord lengths, not graph distance.
The two oriented neighbour corrections are disjoint. -/
noncomputable def chord (u v : ℕ) : ℝ :=
  Real.sqrt 2 - (if v = u then Real.sqrt 2 else 0) -
    (if v = u + 1 then Real.sqrt 2 - 1 else 0) -
    (if u = v + 1 then Real.sqrt 2 - 1 else 0)

noncomputable def benchmark (d : ℕ) : ℝ :=
  Real.sqrt 2 * d * (d + 1 : ℝ) / 2 - (Real.sqrt 2 - 1) * d

omit [DecidableEq I] [Fintype V] [DecidableEq V] in
private theorem sum_penalty (f : I → V) (l : ℕ) (c : ℝ) :
    (∑ i, ∑ j, if C.index (f j) = C.index (f i) + l then c else 0) =
      (↑(∑ k ∈ range (d+1), C.counts f k * C.counts f (k+l)) : ℝ) * c := by
  have mem : ∀ i ∈ (univ : Finset I), C.index (f i) ∈ range (d+1) :=
    fun i _ => mem_range.mpr (Nat.lt_succ_of_le (C.bounded (f i)))
  have row (i : I) :
      (∑ j, if C.index (f j) = C.index (f i) + l then c else 0) =
        (C.counts f (C.index (f i) + l) : ℝ) * c := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  simp_rw [row]
  rw [← sum_fiberwise_of_maps_to' (g := fun i => C.index (f i)) mem
    (fun k => (C.counts f (k+l) : ℝ) * c), Nat.cast_sum, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_const, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
  rfl

omit [DecidableEq I] [Fintype V] [DecidableEq V] in
/-- Exact collapse identity, connecting the pointwise chord metric to the
integer loss formula. This supplies the collapsed hypothesis above. -/
theorem collapsed_identity (f : I → V) (size : Fintype.card I = d+1) :
    benchmark d - pathLoss (C.counts f) d =
      pairScore (fun i j => chord (C.index (f i)) (C.index (f j))) := by
  have sum0 : (∑ k ∈ range (d+1), C.counts f k * C.counts f (k+0)) =
      collisions (C.counts f) d + (d+1) := by
    calc
      _ = ∑ k ∈ range (d+1), (C.counts f k * (C.counts f k - 1) + C.counts f k) := by
        refine sum_congr rfl fun k _ => ?_
        rw [Nat.add_zero]
        cases C.counts f k with
        | zero => rfl
        | succ n => rw [Nat.succ_sub_one, Nat.mul_succ]
      _ = _ := by rw [sum_add_distrib, C.total f size]; rfl
  have last : C.counts f (d+1) = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have := (mem_filter.mp hi).2
    have := C.bounded (f i)
    omega
  have sum1 : (∑ k ∈ range (d+1), C.counts f k * C.counts f (k+1)) =
      neighbours (C.counts f) d := by
    rw [sum_range_succ, last, mul_zero, add_zero]
    rfl
  have same := C.sum_penalty f 0 (Real.sqrt 2)
  have next := C.sum_penalty f 1 (Real.sqrt 2 - 1)
  rw [sum0] at same
  simp only [Nat.add_zero] at same
  rw [sum1] at next
  unfold benchmark pathLoss pairScore chord
  simp_rw [sum_sub_distrib]
  rw [same, next, sum_comm (f := fun i j => if C.index (f i) = C.index (f j) + 1 then
      Real.sqrt 2 - 1 else 0), next, sum_const, sum_const, card_univ, nsmul_eq_mul,
    nsmul_eq_mul, size]
  simp only [Nat.cast_add, Nat.cast_one]
  ring

end Collapse
end Global
end Separation.Family
