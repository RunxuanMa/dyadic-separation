import Separation.Hoffman
import Separation.Chain
import Mathlib.Tactic.Ring

/-! # A depth-k opening has size at most C times the radius to the power 2^k.
The exact linear bound used in every round is proved in Hoffman.lean. -/

namespace Separation.Contact
variable {E F I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : I → E →L[ℝ] ℝ} {D : I → E →L[ℝ] F} {B : J → E →L[ℝ] ℝ}
variable {S T : Finset I} {W : Finset J} {k : ℕ}

theorem uniform_constant {α : Type*} (s : Finset α) (P : α → ℝ → Prop)
    (mon : ∀ i ∈ s, ∀ x y, x ≤ y → P i x → P i y)
    (ex : ∀ i ∈ s, ∃ x, 0 < x ∧ P i x) :
    ∃ C, 0 < C ∧ ∀ i ∈ s, P i C := by
  classical
  by_cases hs : s.Nonempty
  · choose! c hc hp using ex
    obtain ⟨j,hj,hm⟩ := s.exists_max_image c hs
    exact ⟨c j,hc j hj,fun i hi => mon i hi _ _ (hm i hi) (hp i hi)⟩
  exact ⟨1,one_pos,fun i hi => (hs ⟨i,hi⟩).elim⟩

theorem forced_bound {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] (L : E →L[ℝ] G)
    (hl : ∀ v, Cone A B S W v → L v = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : E) (h R : ℝ), 0 ≤ h → Feasible A D B S W z h →
      (∀ i ∈ S, ‖D i z‖ ≤ R) → ‖L z‖ ≤ C * R^2 := by
  let rows : I ⊕ J → E →L[ℝ] ℝ := Sum.elim A B
  have hz : ∀ v, (∀ x ∈ S.disjSum W, 0 ≤ rows x v) → L v = 0 := by
    intro v hv
    exact hl v ⟨fun i hi => hv (.inl i) (Finset.inl_mem_disjSum.mpr hi),
      fun j hj => hv (.inr j) (Finset.inr_mem_disjSum.mpr hj)⟩
  obtain ⟨c,hc,hb⟩ := cone_bound rows _ L hz
  refine ⟨c,hc,?_⟩
  intro z h R hn hf hd
  apply hb z _ (sq_nonneg R)
  intro x hx
  cases x with
  | inl i =>
    have hi := Finset.inl_mem_disjSum.mp hx
    change -(R^2) ≤ A i z
    linarith [hf.1 i hi, pow_le_pow_left₀ (norm_nonneg _) (hd i hi) 2]
  | inr j =>
    exact (neg_nonpos.mpr (sq_nonneg R)).trans (hf.2 j (Finset.inr_mem_disjSum.mp hx))

variable [FiniteDimensional ℝ F]

/-- The retained relative velocities have quadratic size, simultaneously. -/
theorem step_bound (hT : ∀ i ∈ T, ∀ v, Cone A B S W v → D i v = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ i ∈ T, ∀ (z : E) (h R : ℝ), 0 ≤ h →
      Feasible A D B S W z h → (∀ i ∈ S, ‖D i z‖ ≤ R) → ‖D i z‖ ≤ C * R^2 := by
  apply uniform_constant T (fun i C => ∀ z h R, 0 ≤ h →
    Feasible A D B S W z h → (∀ i ∈ S, ‖D i z‖ ≤ R) → ‖D i z‖ ≤ C * R^2)
  · intro i _ x y hxy he z h R h0 hf hd
    exact (he z h R h0 hf hd).trans (mul_le_mul_of_nonneg_right hxy (sq_nonneg R))
  exact fun i hi => forced_bound (D i) (hT i hi)

/-- A positive depth has a last obstructing row. If the next edge set is
empty, this row still supplies the final square. -/
theorem Chain.relative_upper (ch : Chain A D B S W k) (hk : k ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : E) (h R : ℝ), 0 ≤ h → Feasible A D B S W z h →
      (∀ i ∈ S, ‖D i z‖ ≤ R) → h ≤ C * R^(2^k : ℕ) := by
  induction ch with
  | last _ => exact (hk rfl).elim
  | @next S W T U m forced pairs walls tail ih =>
    by_cases hm : m = 0
    · subst m
      obtain ⟨i,hi,hf⟩ := forced
      obtain ⟨c,hc,hb⟩ := forced_bound (D := D) (A i) hf
      refine ⟨c+1,by positivity,?_⟩
      intro z h R h0 hz hd
      have b := hb z h R h0 hz hd
      rw [Real.norm_eq_abs] at b
      change h ≤ (c+1)*R^2
      linarith [hz.1 i hi, (le_abs_self _).trans b, pow_le_pow_left₀ (norm_nonneg _) (hd i hi) 2]
    obtain ⟨c,hc,hb⟩ := ih hm
    obtain ⟨a,ha,ha'⟩ := step_bound (D := D) (T := T)
      (fun i hi => ((pairs i).mp hi).2)
    refine ⟨c*a^(2^m : ℕ),by positivity,?_⟩
    intro z h R h0 hz hd
    have ht : Feasible A D B T U z h :=
      ⟨fun i hi => hz.1 i ((pairs i).mp hi).1,fun j hj => hz.2 j ((walls j).mp hj).1⟩
    have hx := hb z h (a*R^2) h0 ht (fun i hi => ha' i hi z h R h0 hz hd)
    rw [mul_pow, ← mul_assoc, ← pow_mul, ← pow_succ'] at hx
    exact hx

theorem Chain.upper (ch : Chain A D B S W k) (hs : S.Nonempty) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : E) (h : ℝ), ‖z‖ ≤ 1 → 0 ≤ h →
      Feasible A D B S W z h → h ≤ C * ‖z‖^(2^k : ℕ) := by
  by_cases hk : k = 0
  · subst k
    obtain ⟨i,hi⟩ := hs
    refine ⟨‖A i‖ + ‖D i‖^2 + 1, by positivity, ?_⟩
    intro z h hz _ hf
    have ha := (A i).le_opNorm z
    rw [Real.norm_eq_abs] at ha
    have hd := pow_le_pow_left₀ (norm_nonneg _) ((D i).le_opNorm z) 2
    rw [mul_pow] at hd
    have hzz := mul_le_mul_of_nonneg_left
      (show ‖z‖^2 ≤ ‖z‖ by nlinarith [norm_nonneg z]) (sq_nonneg ‖D i‖)
    simp only [pow_zero,pow_one]
    linarith [hf.1 i hi, (le_abs_self _).trans ha, norm_nonneg z]
  obtain ⟨C,hC,hu⟩ := ch.relative_upper hk
  obtain ⟨i,hi,hi'⟩ := S.exists_max_image (fun j => ‖D j‖) hs
  refine ⟨C*(‖D i‖+1)^(2^k : ℕ),by positivity,?_⟩
  intro z h _ hn hf
  have hd : ∀ j ∈ S, ‖D j z‖ ≤ (‖D i‖+1)*‖z‖ := by
    intro j hj
    exact ((D j).le_opNorm z).trans (mul_le_mul_of_nonneg_right
      ((hi' j hj).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg z))
  rw [mul_assoc, ← mul_pow]
  exact hu z h _ hn hf hd

end Separation.Contact
