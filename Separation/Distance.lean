import Separation.Sharpness
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp

/-!
# The Euclidean pair-distance score

Choose one orientation for each desired pair. The score derivative and its
global supporting plane are computed at any configuration where these
differences are nonzero. Equality forces parallelism on every listed pair.
-/
noncomputable section
namespace Separation.Distance

open scoped RealInnerProductSpace

variable {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (T : Finset (V × V)) (x : V → E)

def score : ℝ := ∑ e ∈ T, ‖x e.1 - x e.2‖

def shift (z : V → E) : ℝ := score T (x + z)

omit [InnerProductSpace ℝ E] in
@[simp] theorem shift_zero : shift T x 0 = score T x := by simp [shift]

variable [Fintype V]

private def rel (e : V × V) : (V → E) →L[ℝ] E :=
  (ContinuousLinearMap.proj e.1 : (V → E) →L[ℝ] E) -
    (ContinuousLinearMap.proj e.2 : (V → E) →L[ℝ] E)

private def row (e : V × V) : (V → E) →L[ℝ] ℝ :=
  ‖x e.1 - x e.2‖⁻¹ • (innerSL ℝ (x e.1 - x e.2)).comp (rel e)

/-- The continuous linear first variation of the total distance. -/
def gradient : (V → E) →L[ℝ] ℝ := ∑ e ∈ T, row x e

omit [Fintype V] in
private lemma row_apply (e : V × V) (z : V → E) :
    row x e z = ⟪x e.1 - x e.2, z e.1 - z e.2⟫ / ‖x e.1 - x e.2‖ := by
  rw [div_eq_inv_mul]
  rfl

omit [Fintype V] in
theorem gradient_apply (z : V → E) :
    gradient T x z = ∑ e ∈ T, ⟪x e.1 - x e.2, z e.1 - z e.2⟫ / ‖x e.1 - x e.2‖ := by
  simp only [gradient, ContinuousLinearMap.sum_apply, row_apply]

variable {T x}

private lemma row_derivative {e : V × V} (he : x e.1 ≠ x e.2) :
    HasFDerivAt (fun z : V → E => ‖(x e.1 + z e.1) - (x e.2 + z e.2)‖)
      (row x e) 0 := by
  let p := x e.1 - x e.2
  have hp : 0 < ‖p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hr : HasFDerivAt (fun z : V → E => p + rel e z) (rel e) 0 :=
    (rel e).hasFDerivAt.const_add p
  have hd := hr.norm_sq.sqrt (by simp [hp.ne'])
  have hform : (fun z : V → E => ‖(x e.1 + z e.1) - (x e.2 + z e.2)‖) =
      (fun z : V → E => Real.sqrt (‖p + rel e z‖ ^ 2)) := by
    funext z
    rw [Real.sqrt_sq (norm_nonneg _), add_sub_add_comm]
    rfl
  rw [hform]
  convert hd using 1
  ext z
  simp only [map_zero, add_zero, Real.sqrt_sq (norm_nonneg _), row,
    ContinuousLinearMap.smul_apply, smul_eq_mul, two_smul, ContinuousLinearMap.add_apply]
  change ‖p‖⁻¹ * _ = _
  field_simp
  ring

/-- Fréchet differentiability at the unperturbed configuration. -/
theorem derivative (hx : ∀ e ∈ T, x e.1 ≠ x e.2) :
    HasFDerivAt (shift T x) (gradient T x) 0 := by
  exact HasFDerivAt.fun_sum (A := fun e : V × V => fun z : V → E =>
    ‖(x e.1 + z e.1) - (x e.2 + z e.2)‖) (A' := row x) (u := T)
    (fun _ he => row_derivative (hx _ he))

private lemma single_support {p : E} (hp : p ≠ 0) (z : E) :
    ‖p‖ + ⟪p,z⟫ / ‖p‖ ≤ ‖p + z‖ := by
  have h := real_inner_le_norm p (p + z)
  rw [inner_add_right, real_inner_self_eq_norm_sq] at h
  rw [← le_sub_iff_add_le', div_le_iff₀ (norm_pos_iff.mpr hp)]
  linarith

omit [Fintype V] in
private lemma support_each (hx : ∀ e ∈ T, x e.1 ≠ x e.2) (z : V → E) :
    ∀ e ∈ T, ‖x e.1 - x e.2‖ + ⟪x e.1 - x e.2, z e.1 - z e.2⟫ / ‖x e.1 - x e.2‖ ≤
      ‖(x e.1 + z e.1) - (x e.2 + z e.2)‖ := by
  intro e he
  rw [add_sub_add_comm]
  exact single_support (sub_ne_zero.mpr (hx e he)) _

omit [Fintype V] in
/-- Global supporting plane at the base configuration. -/
theorem support (hx : ∀ e ∈ T, x e.1 ≠ x e.2) (z : V → E) :
    shift T x 0 + gradient T x z ≤ shift T x z := by
  rw [shift_zero, score, gradient_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (support_each hx z)

private lemma single_parallel {p z : E} (hp : p ≠ 0)
    (he : ‖p‖ + ⟪p,z⟫ / ‖p‖ = ‖p + z‖) :
    ∃ a : ℝ, z = a • p := by
  have hpn := norm_pos_iff.mpr hp
  have hi : ⟪p,p+z⟫ = ‖p‖ * ‖p+z‖ := by
    rw [inner_add_right, real_inner_self_eq_norm_sq]
    linarith only [congrArg (fun t : ℝ => t * ‖p‖) he, div_mul_cancel₀ ⟪p,z⟫ hpn.ne']
  have hpar := inner_eq_norm_mul_iff_real.mp hi
  refine ⟨(‖p+z‖ - ‖p‖) / ‖p‖, ?_⟩
  rw [div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ hpn.ne', sub_smul, hpar,
    smul_add, add_sub_cancel_left]

omit [Fintype V] in
/-- If the score agrees with its supporting plane then the relative
    displacement of every scored pair is parallel to its initial vector. -/
theorem parallel_of_eq (hx : ∀ e ∈ T, x e.1 ≠ x e.2) {z : V → E}
    (he : shift T x 0 + gradient T x z = shift T x z) :
    ∀ e ∈ T, ∃ a : ℝ, z e.1 - z e.2 = a • (x e.1 - x e.2) := by
  rw [shift_zero, score, gradient_apply, ← Finset.sum_add_distrib] at he
  have he' := (Finset.sum_eq_sum_iff_of_le (support_each hx z)).mp he
  intro e h
  have hee := he' e h
  rw [add_sub_add_comm] at hee
  exact single_parallel (sub_ne_zero.mpr (hx e h)) hee

section Active
variable {F I J : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : I → (V → E) →L[ℝ] ℝ} {D : I → (V → E) →L[ℝ] F}
  {B : J → (V → E) →L[ℝ] ℝ} {S : Finset I} {W : Finset J}

theorem negative (hx : ∀ e ∈ T, x e.1 ≠ x e.2)
    (hstrict : ∃ δ : ℝ, 0 < δ ∧ ∀ z : V → E, ‖z‖ < δ →
      Contact.Feasible A D B S W z 0 → z ≠ 0 → shift T x z < score T x) :
    ∀ v, Contact.Cone A B S W v → v ≠ 0 → gradient T x v < 0 := by
  apply Contact.strict_cone_negative (D := D) (f := shift T x)
  · exact ⟨1, one_pos, fun z _ => support hx z⟩
  simpa only [shift_zero] using hstrict

/-- Every strict local total-distance maximum is sharp. -/
theorem sharpness [FiniteDimensional ℝ E] (hx : ∀ e ∈ T, x e.1 ≠ x e.2)
    (hstrict : ∃ δ : ℝ, 0 < δ ∧ ∀ z : V → E, ‖z‖ < δ →
      Contact.Feasible A D B S W z 0 → z ≠ 0 → shift T x z < score T x) :
    ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ z : V → E, ‖z‖ < δ →
      Contact.Feasible A D B S W z 0 → c * ‖z‖ ≤ score T x - shift T x z := by
  simpa only [shift_zero] using
    Contact.sharpness D (negative hx hstrict) (derivative hx)

end Active

omit [Fintype V] in
/-- It suffices to score one orientation of each pair. -/
theorem parallel_all (hx : ∀ e ∈ T, x e.1 ≠ x e.2)
    (covers : ∀ i j, i ≠ j → (i,j) ∈ T ∨ (j,i) ∈ T) {z : V → E}
    (he : shift T x 0 + gradient T x z = shift T x z) :
    ∀ i j, ∃ c : ℝ, z i - z j = c • (x i - x j) := by
  intro i j
  by_cases hij : i = j
  · exact ⟨0, by simp [hij]⟩
  rcases covers i j hij with h | h
  · exact parallel_of_eq hx he (i,j) h
  obtain ⟨c,hc⟩ := parallel_of_eq hx he (j,i) h
  refine ⟨c, ?_⟩
  simpa only [neg_sub, ← smul_neg] using congrArg Neg.neg hc

omit [Fintype V] in
theorem gradient_homothety (hx : ∀ e ∈ T, x e.1 ≠ x e.2) {z : V → E} {a : ℝ}
    (h : ∀ i j, z i - z j = a • (x i - x j)) :
    gradient T x z = a * score T x := by
  rw [gradient_apply, score, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro e he
  rw [h, real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc]
  exact mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx e he)))

omit [Fintype V] [InnerProductSpace ℝ E] in
theorem score_pos (hx : ∀ e ∈ T, x e.1 ≠ x e.2) (ht : T.Nonempty) :
    0 < score T x :=
  Finset.sum_pos (fun e he => norm_pos_iff.mpr (sub_ne_zero.mpr (hx e he))) ht

section Rigidity
variable {F I J : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : I → (V → E) →L[ℝ] ℝ} {D : I → (V → E) →L[ℝ] F}
  {B : J → (V → E) →L[ℝ] ℝ} {S : Finset I} {W : Finset J}

/-- At a weak local maximum any first-order direction with nonnegative
    score slope is a translation if parallelism implies homothety. -/
theorem translation_of_nonnegative (hx : ∀ e ∈ T, x e.1 ≠ x e.2)
    (ht : T.Nonempty) (covers : ∀ i j, i ≠ j → (i,j) ∈ T ∨ (j,i) ∈ T)
    (hom : ∀ u : V → E, (∀ i j, ∃ r : ℝ, u i - u j = r • (x i - x j)) →
      ∃ r : ℝ, ∀ i j, u i - u j = r • (x i - x j))
    (hmax : ∃ δ : ℝ, 0 < δ ∧ ∀ z : V → E, ‖z‖ < δ →
      Contact.Feasible A D B S W z 0 → shift T x z ≤ score T x)
    {v : V → E} (hv : Contact.Cone A B S W v) (hn : 0 ≤ gradient T x v) :
    ∀ i j, v i = v j := by
  obtain ⟨δ, hδ, h⟩ := hmax
  let t := δ / (‖v‖ + 1)
  have hp : 0 < ‖v‖ + 1 := by positivity
  have hpos : 0 < t := div_pos hδ hp
  have hb : ‖t • v‖ < δ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
    exact (mul_lt_mul_of_pos_left (lt_add_one _) hpos).trans_eq (div_mul_cancel₀ _ hp.ne')
  have hscore := h _ hb (hv.ray D hpos.le)
  have hlinear : 0 ≤ gradient T x (t • v) := by
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg hpos.le hn
  have he : shift T x 0 + gradient T x (t • v) = shift T x (t • v) := by
    refine le_antisymm (support hx _) ?_
    rw [shift_zero]
    exact hscore.trans (le_add_of_nonneg_right hlinear)
  obtain ⟨a, ha⟩ := hom _ (parallel_all hx covers he)
  have hz : gradient T x (t • v) = 0 := by
    rw [shift_zero] at he
    linarith
  rw [gradient_homothety hx ha] at hz
  have hzero := (mul_eq_zero.mp hz).resolve_right (score_pos hx ht).ne'
  intro i j
  apply smul_right_injective E hpos.ne'
  exact sub_eq_zero.mp ((ha i j).trans (by rw [hzero, zero_smul]))

end Rigidity

omit [Fintype V] in
/-- If every pair has nonnegative axial displacement and some pair
    has relative motion, the score increases strictly. -/
theorem score_grows (covers : ∀ i j, i ≠ j → (i,j) ∈ T ∨ (j,i) ∈ T)
    {z : V → E} (h : ∀ i j, 0 ≤ ⟪x i - x j, z i - z j⟫)
    (hne : ∃ i j, z i ≠ z j) :
    score T x < shift T x z := by
  obtain ⟨i,j,hm⟩ := hne
  have hm' : ∃ e ∈ T, z e.1 ≠ z e.2 := by
    rcases covers i j (fun he => hm (congrArg z he)) with he | he
    · exact ⟨(i,j), he, hm⟩
    · exact ⟨(j,i), he, hm.symm⟩
  unfold shift score
  apply Finset.sum_lt_sum
  · intro e _
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm,
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real]
    linarith [h e.1 e.2, sq_nonneg ‖z e.1 - z e.2‖]
  obtain ⟨e, he, hz⟩ := hm'
  refine ⟨e, he, ?_⟩
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm,
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real]
  linarith [h e.1 e.2, sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz))]

section Weak
variable {F I J : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : I → (V → E) →L[ℝ] ℝ} {D : I → (V → E) →L[ℝ] F}
  {B : J → (V → E) →L[ℝ] ℝ} {S : Finset I} {W : Finset J}

/-- A feasible common translation at a local maximum must vanish.
    Each wall row only depends on the velocity at one site. -/
theorem no_translation (hx : ∀ e ∈ T, x e.1 ≠ x e.2)
    (ht : T.Nonempty) (covers : ∀ i j, i ≠ j → (i,j) ∈ T ∨ (j,i) ∈ T)
    (pairs : ∀ u : V → E, (∀ i j, 0 ≤ ⟪x i - x j, u i - u j⟫) →
      ∀ e ∈ S, 0 ≤ A e u)
    (walls : ∀ w ∈ W, ∃ i, ∀ u v : V → E, u i = v i → B w u = B w v)
    (hmax : ∃ δ : ℝ, 0 < δ ∧ ∀ z : V → E, ‖z‖ < δ →
      Contact.Feasible A D B S W z 0 → shift T x z ≤ score T x)
    {v : V → E} (hv : Contact.Cone A B S W v) (same : ∀ i j, v i = v j) :
    v = 0 := by
  classical
  obtain ⟨δ,hδ,h⟩ := hmax
  obtain ⟨e, he⟩ := ht
  have hne : e.1 ≠ e.2 := fun hij => hx e he (congrArg x hij)
  funext i
  change v i = 0
  by_contra hi
  obtain ⟨k, _, hm⟩ := Finset.univ.exists_max_image (fun j => ⟪x j, v i⟫)
    ⟨i, Finset.mem_univ _⟩
  let u : V → E := fun j => if j = k then v i else 0
  have huk : u k = v i := if_pos rfl
  have huo (j : V) (hj : j ≠ k) : u j = 0 := if_neg hj
  have allrows : ∀ a b, 0 ≤ ⟪x a - x b, u a - u b⟫ := by
    intro a b
    by_cases ha : a = k
    · subst a
      by_cases hb : b = k
      · simp [hb]
      rw [huk, huo _ hb, sub_zero, inner_sub_left]
      exact sub_nonneg.mpr (hm b (Finset.mem_univ _))
    by_cases hb : b = k
    · subst b
      rw [huk, huo _ ha, zero_sub, inner_neg_right, inner_sub_left]
      exact neg_nonneg.mpr (sub_nonpos.mpr (hm a (Finset.mem_univ _)))
    simp [huo _ ha, huo _ hb]
  have hu : Contact.Cone A B S W u := by
    refine ⟨pairs u allrows, ?_⟩
    intro w hw
    obtain ⟨j,hj⟩ := walls w hw
    by_cases hkj : j = k
    · rw [hj u v (by rw [hkj, huk, same i k])]
      exact hv.2 w hw
    rw [hj u 0 (huo _ hkj), map_zero]
  let t := δ / (‖u‖ + 1)
  have hp : 0 < ‖u‖ + 1 := by positivity
  have htpos : 0 < t := div_pos hδ hp
  have hb : ‖t • u‖ < δ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
    exact (mul_lt_mul_of_pos_left (lt_add_one _) htpos).trans_eq (div_mul_cancel₀ _ hp.ne')
  apply (h _ hb (hu.ray D htpos.le)).not_gt
  apply score_grows covers
  · intro a b
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, real_inner_smul_right]
    exact mul_nonneg htpos.le (allrows a b)
  have hj : ∃ j, j ≠ k := by
    by_cases hk : e.1 = k
    · exact ⟨e.2, hne.symm.trans_eq hk⟩
    exact ⟨e.1,hk⟩
  obtain ⟨j,hj⟩ := hj
  refine ⟨k,j,?_⟩
  rw [Pi.smul_apply, Pi.smul_apply, huk, huo _ hj, smul_zero]
  exact smul_ne_zero htpos.ne' hi

/-- For a configuration where pairwise parallelism implies homothety,
    every weak local maximum has strictly negative first variation
    on every nonzero feasible ray. -/
theorem negative_of_local_max (hx : ∀ e ∈ T, x e.1 ≠ x e.2)
    (ht : T.Nonempty) (covers : ∀ i j, i ≠ j → (i,j) ∈ T ∨ (j,i) ∈ T)
    (hom : ∀ u : V → E, (∀ i j, ∃ r : ℝ, u i - u j = r • (x i - x j)) →
      ∃ r : ℝ, ∀ i j, u i - u j = r • (x i - x j))
    (pairs : ∀ u : V → E, (∀ i j, 0 ≤ ⟪x i - x j, u i - u j⟫) →
      ∀ e ∈ S, 0 ≤ A e u)
    (walls : ∀ w ∈ W, ∃ i, ∀ u v : V → E, u i = v i → B w u = B w v)
    (hmax : ∃ δ : ℝ, 0 < δ ∧ ∀ z : V → E, ‖z‖ < δ →
      Contact.Feasible A D B S W z 0 → shift T x z ≤ score T x) :
    ∀ v, Contact.Cone A B S W v → v ≠ 0 → gradient T x v < 0 := by
  intro v hv hne
  by_contra! hn
  exact hne (no_translation hx ht covers pairs walls hmax hv
    (translation_of_nonnegative hx ht covers hom hmax hv hn))

end Weak

end Separation.Distance

