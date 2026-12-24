import Separation.CubeGrowth

/-! # Equality forces opposite increments on any two successive edges -/
noncomputable section
namespace Separation.Cube
open Geometry Deletion Finset
open scoped RealInnerProductSpace Classical

variable {V D : Type*} [Fintype D] {I : Finset V} {x : V → Space D} {s δ : ℝ}

structure Tight (x : V → Space D) (s : ℝ) (I : Finset V) (δ : ℝ) : Prop where
  rigid : Blocked x s I
  pos : 0 < δ
  hs : s ≤ dim D * δ^2
  budget : ((I.card:ℝ)-1)*(dim D*δ) ≤ dim D

variable {i j k : V}

lemma Tight.width_lower (h : Tight x s I δ)
    {J : Finset V} (hj : J ⊆ I) (hn : J.Nonempty)
    {l u : D → ℝ} (hb : Box x J l u) :
    ((J.card:ℝ)-1)*(dim D*δ) ≤ width l u := by
  have hd : 0 ≤ dim D := Nat.cast_nonneg _
  have H := width_budget h.rigid (mul_nonneg hd h.pos.le)
    (fun i j he => (cost_bound (v := x j-x i) h.pos (he.symm.2.trans_le h.hs)).1) hj hn hb
  linarith [h.budget]

lemma Tight.saturated (h : Tight x s I δ) (hi : i ∈ I) (hj : j ∈ I) (e : edge x s i j) :
    s = dim D * δ^2 ∧ ∀ a, |x i a - x j a| = δ := by
  have he := h.width_lower (insert_subset hi (singleton_subset_iff.mpr hj))
    (insert_nonempty _ _) (extend_box (single_box x j) i)
  have hle := extend_width (single_box x j) (mem_singleton_self _) i
  simp only [card_insert_of_notMem (show i ∉ ({j} : Finset V) by simpa using e.1),
    card_singleton,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,one_mul] at he
  have hz : width (x j) (x j) = 0 := by simp [width]
  have hu : dim D * δ ≤ spanCost (x i - x j) := by linarith
  obtain ⟨hs,ha⟩ := (cost_bound h.pos (e.2.trans_le h.hs)).2 hu
  exact ⟨e.2.symm.trans hs,ha⟩

lemma Tight.opposite (h : Tight x s I δ) (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (e : edge x s i j) (e' : edge x s i k) (hne : j ≠ k) :
    ∀ a, x j a + x k a = 2*x i a := by
  let l := extendL (x i) (x j)
  let u := extendU (x i) (x j)
  let L := extendL l (x k)
  let U := extendU u (x k)
  have hb : Box x (insert k (insert j {i})) L U :=
    extend_box (extend_box (single_box x i) j) k
  have he := h.width_lower (insert_subset hk (insert_subset hj (singleton_subset_iff.mpr hi)))
    (insert_nonempty _ _) hb
  rw [card_insert_of_notMem (by simp [hne.symm,e'.1.symm]),
    card_insert_of_notMem (by simp [e.1.symm]),card_singleton] at he
  have hsum : ∑ _a : D, (δ+δ) ≤ ∑ a, (U a-L a) := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    norm_num at he
    unfold width dim at he
    linarith
  have h1 (a) : x i a - x j a = δ ∨ x i a - x j a = -δ :=
    (abs_eq h.pos.le).mp ((h.saturated hi hj e).2 a)
  have h2 (a) : x i a - x k a = δ ∨ x i a - x k a = -δ :=
    (abs_eq h.pos.le).mp ((h.saturated hi hk e').2 a)
  have hle (a) (_ : a ∈ (univ : Finset D)) : U a - L a ≤ δ+δ := by
    have hp := h.pos
    have h3 : U a ≤ x i a + δ := by
      apply max_le
      · apply max_le (by linarith)
        rcases h1 a with he|he <;> linarith
      rcases h2 a with he|he <;> linarith
    have h4 : x i a - δ ≤ L a := by
      apply le_min
      · apply le_min (by linarith)
        rcases h1 a with he|he <;> linarith
      rcases h2 a with he|he <;> linarith
    linarith
  intro a
  have ha := (sum_eq_sum_iff_of_le hle).mp (le_antisymm (sum_le_sum hle) hsum) a (mem_univ _)
  have hp := h.pos
  simp only [U,L,u,l,extendU,extendL] at ha
  rcases h1 a with hj'|hj' <;> rcases h2 a with hk'|hk'
  · rw [max_eq_left (by linarith : x j a ≤ x i a),max_eq_left (by linarith),
      min_eq_right (by linarith : x j a ≤ x i a),min_eq_left (by linarith)] at ha
    linarith
  · linarith
  · linarith
  rw [max_eq_right (by linarith : x i a ≤ x j a),max_eq_left (by linarith),
    min_eq_left (by linarith : x i a ≤ x j a),min_eq_left (by linarith)] at ha
  linarith

variable [Nontrivial D]

lemma transverse (p : Space D) (hp : ∀ a, |p a| = δ) (hδ : 0 < δ) :
    ∃ w : Space D, w ≠ 0 ∧ ⟪p,w⟫ = 0 := by
  obtain ⟨a,b,hab⟩ := exists_pair_ne D
  refine ⟨EuclideanSpace.single a (p b) - EuclideanSpace.single b (p a),?_,?_⟩
  · intro he
    have h := congrArg (fun w : Space D => w a) he
    simp [EuclideanSpace.single_apply,hab] at h
    have hn := hp b
    rw [h,abs_zero] at hn
    exact hδ.ne hn
  rw [inner_sub_right,EuclideanSpace.inner_single_right,EuclideanSpace.inner_single_right]
  simp [mul_comm]

lemma Tight.wedge_impossible (h : Tight x s I δ)
    (box : ∀ i ∈ I, ∀ a, 0 ≤ x i a ∧ x i a ≤ 1) (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (e : edge x s i j) (e' : edge x s i k) (hne : j ≠ k) : False := by
  have away (a) : x i a ≠ 0 ∧ x i a ≠ 1 := by
    have h1 := h.opposite hi hj hk e e' hne a
    have h2 : x i a ≠ x j a := by
      intro he
      have h3 := (h.saturated hi hj e).2 a
      rw [he,sub_self,abs_zero] at h3
      exact h.pos.ne h3
    constructor <;> intro hh <;> apply h2 <;> linarith [(box k hk a).1,(box k hk a).2,
      (box j hj a).1,(box j hj a).2]
  obtain ⟨w,hw,ho⟩ := transverse (x i-x j) (h.saturated hi hj e).2 h.pos
  have hc (m) (hm : m ∈ I) (em : edge x s i m) : ⟪x i - x m,w⟫ = 0 := by
    by_cases hh : j = m
    · rwa [← hh]
    have he : x i - x m = -(x i - x j) := by
      ext a
      simp only [PiLp.sub_apply,PiLp.neg_apply]
      linarith [h.opposite hi hj hm e em hh a]
    rw [he,inner_neg_left,ho,neg_zero]
  let v (m : V) := if m = i then w else 0
  have hh : v i = 0 := by
    apply h.rigid v _ _ i hi
    · intro m hm o ho' he
      by_cases hm' : m = i
      · subst m
        simpa [v,he.1.symm] using (hc o ho' he).ge
      by_cases ho'' : o = i
      · subst o
        simp only [v,if_neg hm',if_true,zero_sub,inner_neg_right]
        rw [← neg_sub (x i),inner_neg_left,hc m hm he.symm,neg_zero,neg_zero]
      simp [v,hm',ho'']
    intro m _ a
    by_cases hmi : m = i
    · subst m
      simp [(away a).1,(away a).2]
    simp [v,hmi]
  exact hw (by simpa [v] using hh)

end Separation.Cube
