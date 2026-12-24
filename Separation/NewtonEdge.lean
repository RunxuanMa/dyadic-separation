import Separation.WeightedScale

/-! # Choice of an edge and normalization of a family vanishing at zero -/
noncomputable section
namespace Separation.Ramification
open Filter Topology Set Polynomial
open scoped Classical
variable {p : Family} {k : ℕ} {f : ℝ → ℝ}

lemma normalize (h : Good p) (hf : Follows p f)
    (hn : ¬∀ᶠ t in 𝓝 (0:ℝ), p t = 0) :
    ∃ q, Good q ∧ q 0 ≠ 0 ∧ Follows q f := by
  obtain ⟨w⟩ := h.factors
  let S := (Finset.range w.N).filter (fun i => w.u i 0 ≠ 0)
  have he : S.Nonempty := by
    by_contra h'
    apply hn
    filter_upwards [w.eqn] with t ht
    ext i
    have hz : w.u i 0 = 0 := by
      by_contra he
      exact h' ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (w.small i he),he⟩⟩
    rw [ht,w.unit i hz]
    simp
  obtain ⟨i,hi,hm⟩ := S.exists_min_image w.ord he
  have hw : Fits w 1 0 (w.ord i) := by
    intro j hj
    simpa using hm j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (w.small j hj),hj⟩)
  refine ⟨_,w.good one_pos 0 (w.ord i),?_,?_⟩
  · intro h0
    have hh := w.face one_pos hw i
    rw [h0,coeff_zero,one_mul,zero_mul,add_zero,if_pos rfl] at hh
    exact (Finset.mem_filter.mp hi).2 hh.symm
  filter_upwards [hf,w.eval_scaled one_pos hw,self_mem_nhdsWithin] with t ht he ht'
  refine ⟨ht.1,(mul_eq_zero.mp ?_).resolve_left (pow_ne_zero (w.ord i) (show 0 < t from ht').ne')⟩
  rw [he,pow_one,pow_zero,one_mul,ht.2]

lemma slope (w : Factors p) (hl : ∃ i < k, w.u i 0 ≠ 0)
    (hz : ∀ i < k, (p 0).coeff i = 0) :
    ∃ m a : ℕ, 0 < m ∧ 0 < a ∧ Fits w m a (a*k) ∧
      ∃ i < k, w.u i 0 ≠ 0 ∧ m*w.ord i+a*i = a*k := by
  let S := (Finset.range k).filter (fun i => w.u i 0 ≠ 0)
  have hs : S.Nonempty := by
    obtain ⟨i,hi,hu⟩ := hl
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,hu⟩⟩
  obtain ⟨i,hi,hm⟩ := S.exists_min_image (fun i => (w.ord i : ℝ) / ((k-i : ℕ) : ℝ)) hs
  obtain ⟨hi',hu⟩ := Finset.mem_filter.mp hi
  have hd := Finset.mem_range.mp hi'
  have hp := Nat.sub_pos_of_lt hd
  have ha : 0 < w.ord i := by
    by_contra! hh
    have he := w.eqn.self_of_nhds i
    rw [hz i hd,Nat.eq_zero_of_le_zero hh,pow_zero,one_mul] at he
    exact hu he.symm
  refine ⟨k-i,w.ord i,hp,ha,?_,i,hd,hu,?_⟩
  · intro j hj
    by_cases h : j < k
    · have he := hm j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h,hj⟩)
      have hh : w.ord i * (k-j) ≤ w.ord j * (k-i) := by
        exact_mod_cast (div_le_div_iff₀ (Nat.cast_pos.mpr hp)
          (Nat.cast_pos.mpr (Nat.sub_pos_of_lt h))).mp he
      rw [Nat.mul_sub_left_distrib,mul_comm (w.ord j)] at hh
      omega
    exact (Nat.mul_le_mul_left (w.ord i) (le_of_not_gt h)).trans (Nat.le_add_left _ _)
  rw [mul_comm (k-i),← Nat.left_distrib,Nat.sub_add_cancel hd.le]

lemma face_data (w : Factors p)
    (hz : ∀ i < k+1, (p 0).coeff i = 0)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), (p t).coeff k = 0)
    (hl : ∃ i < k+1, w.u i 0 ≠ 0) :
    ∃ m a : ℕ, 0 < m ∧ 0 < a ∧ Fits w m a (a*(k+1)) ∧
      let q := w.scale m a (a*(k+1)) 0
      q ≠ 0 ∧ q.natDegree ≤ k+1 ∧ q.coeff k = 0 ∧ ∃ i < k+1, q.coeff i ≠ 0 := by
  obtain ⟨m,a,hm,ha,hw,i,hi,hu,hi'⟩ := slope w hl hz
  refine ⟨m,a,hm,ha,hw,?_⟩
  intro q
  have hq : q.coeff i ≠ 0 := by
    rw [show q.coeff i = _ from w.face hm hw i,if_pos hi']
    exact hu
  refine ⟨fun e => hq (by rw [e,coeff_zero]),natDegree_le_iff_coeff_eq_zero.mpr ?_,?_,i,hi,hq⟩
  · intro j hj
    have hh := Nat.mul_lt_mul_of_pos_left hj ha
    rw [show q.coeff j = _ from w.face hm hw j,if_neg (by omega)]
  have hc : w.u k 0 = 0 := by by_contra hn;exact w.nz k hn he
  rw [show q.coeff k = _ from w.face hm hw k,hc,ite_self]

end Separation.Ramification
