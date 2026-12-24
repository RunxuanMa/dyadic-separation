import Separation.CubeEquality

/-! # A closed jump-free range in every cube of dimension at least two -/
noncomputable section
namespace Separation.Cube
open Geometry Deletion Finset
open scoped RealInnerProductSpace Classical

variable {V D : Type*} [Fintype D] {I : Finset V} {x : V → Space D} {s δ : ℝ}


variable [Nontrivial D]

lemma dim_pos (D : Type*) [Fintype D] [Nontrivial D] : 0 < dim D :=
  Nat.cast_pos.mpr Fintype.card_pos

lemma Tight.edge_exists (h : Tight x s I δ) (hn : I.Nonempty) :
    ∃ i ∈ I, ∃ j ∈ I, edge x s i j := by
  obtain ⟨i,hi⟩ := hn
  obtain ⟨k,hk,j,hj,_,he⟩ := translation h.rigid (singleton_subset_iff.mpr hi)
    (singleton_nonempty i) (single_box x i) (by simpa [width] using dim_pos D)
  exact ⟨k,singleton_subset_iff.mpr hi hk,j,hj,he⟩

theorem Tight.impossible (h : Tight x s I δ) (hn : I.Nonempty) (hd : δ < 1)
    (box : ∀ i ∈ I, ∀ a, 0 ≤ x i a ∧ x i a ≤ 1) : False := by
  obtain ⟨i,hi,j,hj,e⟩ := h.edge_exists hn
  have hw : width (extendL (x i) (x j)) (extendU (x i) (x j)) < dim D := by
    have hl := extend_width (single_box x i) (mem_singleton_self _) j
    have hc := (cost_bound h.pos (e.symm.2.trans_le h.hs)).1
    rw [show width (x i) (x i) = 0 by simp [width],zero_add] at hl
    exact hl.trans_lt (hc.trans_lt (mul_lt_of_lt_one_right (dim_pos D) hd))
  obtain ⟨m,hm,k,hk,hk',he⟩ := translation h.rigid (insert_subset hj (singleton_subset_iff.mpr hi))
    (insert_nonempty _ _) (extend_box (single_box x i) j) hw
  simp only [mem_insert,mem_singleton,not_or] at hk' hm
  rcases hm with rfl|rfl
  · exact h.wedge_impossible box hj hi hk e.symm he (Ne.symm hk'.2)
  exact h.wedge_impossible box hi hj hk e he (Ne.symm hk'.1)

/-- No connectedness assumption on the rigid subset is needed. -/
theorem cube_bound (h : Blocked x s I) (hn : I.Nonempty) (hp : 2 ≤ I.card)
    (box : ∀ i ∈ I, ∀ a, 0 ≤ x i a ∧ x i a ≤ 1) :
    dim D ≤ ((I.card:ℝ)-1)^2*s ∧ (2 < I.card → dim D < ((I.card:ℝ)-1)^2*s) := by
  let q := (I.card:ℝ)-1
  have hq : 0 < q := by
    have h' : (2:ℝ) ≤ I.card := by exact_mod_cast hp
    unfold q
    linarith
  have ht (h' : q^2*s ≤ dim D) : Tight x s I q⁻¹ := by
    refine ⟨h,by positivity,?_,?_⟩
    · rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity : 0 < q^2),mul_comm]
      exact h'
    change q * (dim D * q⁻¹) ≤ dim D
    rw [mul_left_comm,mul_inv_cancel₀ hq.ne',mul_one]
  have hl : dim D ≤ q^2*s := by
    by_contra! hl
    have he := ht hl.le
    obtain ⟨i,hi,j,hj,e⟩ := he.edge_exists hn
    have hs := (he.saturated hi hj e).1
    rw [inv_pow,← div_eq_mul_inv,eq_div_iff (by positivity : q^2 ≠ 0),mul_comm] at hs
    exact hl.ne hs
  refine ⟨hl,fun h' => lt_of_not_ge fun hh => (ht hh).impossible hn ?_ box⟩
  apply inv_lt_one_of_one_lt₀
  have h' : (2:ℝ) < I.card := by exact_mod_cast h'
  unfold q
  linarith

def normal (D : Type*) [Fintype D] : D ⊕ D → Space D :=
  Sum.elim (fun i => EuclideanSpace.single i 1) (fun i => -EuclideanSpace.single i 1)

def offset (D : Type*) : D ⊕ D → ℝ := Sum.elim (fun _ => 0) (fun _ => -1)

omit [Nontrivial D] in
lemma lower (a : D) (y : Space D) : ⟪normal D (.inl a),y⟫ = y a := by
  simp [normal,EuclideanSpace.inner_single_left]

omit [Nontrivial D] in
lemma upper (a : D) (y : Space D) : ⟪normal D (.inr a),y⟫ = -y a := by
  simp [normal,EuclideanSpace.inner_single_left]

variable [Fintype V]

omit [Nontrivial D] in
lemma blocked_core (x : V → Space D) (s : ℝ) :
    Blocked x s (fixedSet (normal D) (offset D) s x).toFinset := by
  intro v hp hw
  let S := active x (normal D) (offset D) s
  have ha : AdmissibleOn (model x (normal D)) S (core (model x (normal D)) S) v := by
    constructor
    · intro i hi j hj he
      have h0 := hp i (Set.mem_toFinset.mpr hi) j (Set.mem_toFinset.mpr hj) he
      have h1 := row_eq x (normal D) (i,j) v
      rw [A_apply] at h1
      change 2 * ⟪x i - x j,v i - v j⟫ = 2 * row (model x (normal D)) v i j at h1
      linarith
    intro i hi f hf
    have h := hw i (Set.mem_toFinset.mpr hi)
    change ⟪normal D f,x i⟫ = offset D f at hf
    change 0 ≤ ⟪normal D f,v i⟫
    cases f with
    | inl a =>
      rw [lower] at hf ⊢
      exact (h a).1 hf
    | inr a =>
      rw [upper] at hf ⊢
      exact neg_nonneg.mpr ((h a).2 (neg_injective hf))
  exact fun i hi => core_rigid _ _ v ha i (Set.mem_toFinset.mp hi)

/-- At and below the threshold every feasible tuple is in the right trace.
Both parameters in the inequality use squared Euclidean units. -/
theorem full_trace (hn : 3 ≤ Fintype.card V) (hs : ((Fintype.card V:ℝ)-1)^2*s ≤ dim D) :
    Trace (V := V) (normal D) (offset D) s = Level (normal D) (offset D) s 0 := by
  apply Set.Subset.antisymm (trace_subset_level ..)
  intro x hx
  apply (mem_trace_iff ..).mpr
  refine ⟨hx,?_⟩
  by_contra he
  let I := (fixedSet (normal D) (offset D) s x).toFinset
  have hi : I.Nonempty := Set.toFinset_nonempty.mpr (Set.nonempty_iff_ne_empty.mpr he)
  let q := (Fintype.card V:ℝ)-1
  have hq : 1 < q := by
    have h3 : (3:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    unfold q
    linarith
  have h0 : 0 < q := by linarith
  have ht : Tight x s I q⁻¹ := by
    refine ⟨blocked_core _ _,by positivity,?_,?_⟩
    · rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity : 0 < q^2),mul_comm]
      exact hs
    have hc : (I.card:ℝ) - 1 ≤ q :=
      by
        have h : (I.card:ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ I
        unfold q
        linarith
    apply (mul_le_mul_of_nonneg_right hc (mul_nonneg (dim_pos D).le (inv_pos.mpr h0).le)).trans
    rw [mul_left_comm,mul_inv_cancel₀ h0.ne',mul_one]
  apply ht.impossible hi (inv_lt_one_of_one_lt₀ hq)
  intro i _ a
  have hl := hx.2 i (.inl a)
  have hu := hx.2 i (.inr a)
  rw [lower] at hl
  rw [upper] at hu
  exact ⟨hl,neg_le_neg_iff.mp hu⟩

end Separation.Cube
