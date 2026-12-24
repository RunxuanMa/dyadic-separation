import Separation.Reduction
import Separation.Multipliers
import Separation.Interior

/-! # Positive stress supports on undirected incidences -/
noncomputable section
namespace Separation.Geometry
open scoped RealInnerProductSpace
open Deletion Filter Topology Set Distance Contact
variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E]
  {T : Finset (V × V)} {n : F → E} {b : F → ℝ} {s : ℝ} {x : V → E}
  {K : Set (V → E)} {d : ℝ → ℝ} {k : ℕ}



variable {U : Finset (Incidence V F)}
open scoped Classical

def pattern (T : Finset (V × V)) (S : State V F) :=
  (T ∩ pairs S).disjSum (walls S)

structure Stress (x : V → E) (n : F → E) (b : F → ℝ) (s : ℝ) (U : Finset (Incidence V F)) :
    Prop where
  activeRows : U ⊆ sites (active x n b s)
  nonempty : U.Nonempty
  weights : ∃ c : Incidence V F → ℝ, (∀ i ∈ U, 0 < c i) ∧
    ∀ v, ∑ i ∈ U, c i * rows x n i v = 0

omit [Fintype F] [Fintype V] [FiniteDimensional ℝ E] in
lemma reverse_A (x v : V → E) (i j : V) : A x (i,j) v = A x (j,i) v := by
  simp only [A_apply]
  rw [← neg_sub (x i),← neg_sub (v i),inner_neg_left,inner_neg_right,neg_neg]

theorem sparse_stress (hT : ∀ i j, i ≠ j → (i,j) ∈ T ∨ (j,i) ∈ T)
    (ho : ¬OpenStop (model x n) (active x n b s)) :
    ∃ U ⊆ pattern T (active x n b s), Stress x n b s U ∧
      U.card ≤ Fintype.card V * Module.finrank ℝ E + 1 := by
  let S := active x n b s
  let L := pattern T S
  have hall (v) (h : ∀ i ∈ L, 0 ≤ rows x n i v) :
      Cone (A x) (B n) (pairs S) (walls S) v := by
    refine ⟨fun e he => ?_,fun w hw => h (.inr w) (Finset.inr_mem_disjSum.mpr hw)⟩
    obtain ⟨i,j⟩ := e
    have he' := (mem_pairs S _).mp he
    rcases hT i j he'.1 with h1|h1
    · exact h (.inl (i,j)) (Finset.inl_mem_disjSum.mpr (Finset.mem_inter.mpr ⟨h1,he⟩))
    rw [reverse_A]
    exact h (.inl (j,i)) (Finset.inl_mem_disjSum.mpr (Finset.mem_inter.mpr
      ⟨h1,(mem_pairs S _).mpr he'.symm⟩))
  have hf : ∃ p ∈ L, ∀ v, (∀ i ∈ L, 0 ≤ rows x n i v) → rows x n p v = 0 := by
    unfold OpenStop at ho
    push_neg at ho
    obtain ⟨i,j,hij,hf⟩ := ho
    have hz := (forced_iff x n S (i,j)).mpr hf
    rcases hT i j hij.1 with h|h
    · exact ⟨.inl (i,j),Finset.inl_mem_disjSum.mpr
        (Finset.mem_inter.mpr ⟨h,(mem_pairs S _).mpr hij⟩),fun v hv => hz v (hall v hv)⟩
    refine ⟨.inl (j,i),Finset.inl_mem_disjSum.mpr
      (Finset.mem_inter.mpr ⟨h,(mem_pairs S _).mpr hij.symm⟩),fun v hv => ?_⟩
    exact (reverse_A x v j i).trans (hz v (hall v hv))
  obtain ⟨p,hp,hz⟩ := hf
  obtain ⟨U,hU,hn,hc,hw⟩ := small_dependence (rows x n) L hp hz
  refine ⟨U,hU,⟨?_,hn,hw⟩,by simpa [Module.finrank_pi_fintype] using hc⟩
  rintro (e|w) hi
  · exact Finset.inl_mem_disjSum.mpr (Finset.mem_inter.mp
      (Finset.inl_mem_disjSum.mp (hU hi))).2
  exact Finset.inr_mem_disjSum.mpr (Finset.inr_mem_disjSum.mp (hU hi))

omit [FiniteDimensional ℝ E] in
lemma Stress.pair (h : Stress x n b s U) (hi : StrictRoom n b) :
    ∃ e, Sum.inl e ∈ U := by
  obtain ⟨p,hp⟩ := hi
  obtain ⟨c,hc,he⟩ := h.weights
  by_contra hn
  let v (i : V) := p - x i
  apply (show 0 < ∑ i ∈ U, c i * rows x n i v from ?_).ne' (he v)
  apply Finset.sum_pos _ h.nonempty
  rintro (e|w) ha
  · exact (hn ⟨e,ha⟩).elim
  have hw : ⟪n w.2,x w.1⟫ = b w.2 :=
    (mem_walls _ _).mp (Finset.inr_mem_disjSum.mp (h.activeRows ha))
  apply mul_pos (hc _ ha)
  change 0 < ⟪n w.2,p-x w.1⟫
  rw [inner_sub_right,hw]
  exact sub_pos.mpr (hp _)

theorem stress_iff (hi : StrictRoom n b) :
    (∃ U, Stress x n b s U) ↔ ¬ ∃ v, (∀ j ∈ walls (active x n b s), 0 ≤ B n j v) ∧
      ∀ e ∈ pairs (active x n b s), 0 < A x e v := by
  constructor
  · rintro ⟨U,h⟩ ⟨v,hw,hp⟩
    obtain ⟨c,hc,he⟩ := h.weights
    obtain ⟨e,hem⟩ := h.pair hi
    apply (show 0 < ∑ i ∈ U, c i * rows x n i v from ?_).ne' (he v)
    refine Finset.sum_pos' ?_ ⟨.inl e,hem,mul_pos (hc _ hem)
      (hp e (Finset.inl_mem_disjSum.mp (h.activeRows hem)))⟩
    rintro (e|w) ha
    · exact (mul_pos (hc _ ha) (hp e (Finset.inl_mem_disjSum.mp (h.activeRows ha)))).le
    exact mul_nonneg (hc _ ha).le (hw w (Finset.inr_mem_disjSum.mp (h.activeRows ha)))
  intro hn
  let S := active x n b s
  have ho : ¬ OpenStop (model x n) S := by
    intro hop
    obtain ⟨v,hv,hgen⟩ := Contact.simultaneous (A x) (B n) (pairs S) (walls S) (pairs S) (A x)
    apply hn
    refine ⟨v,hv.2,fun e he => ?_⟩
    exact lt_of_le_of_ne (hv.1 e he) fun hz =>
      hop _ _ ((mem_pairs S e).mp he) ((forced_iff x n S e).mp (hgen e he hz.symm))
  obtain ⟨U,_,h,_⟩ := sparse_stress (T := Finset.univ) (fun _ _ _ => Or.inl (Finset.mem_univ _)) ho
  exact ⟨U,h⟩


omit [FiniteDimensional ℝ E] in
lemma Stress.compare (h : Stress x n b s U) (hi : StrictRoom n b)
    {y : V → E} {t : ℝ} (hy : U ⊆ sites (active y n b t)) (ht : t ≤ s) :
    s = t ∧ ∀ e, Sum.inl e ∈ U → D e y = D e x := by
  have gain (e) (he : Sum.inl e ∈ U) : t = s + (A x e (y-x) + ‖D e (y-x)‖^2) := by
    have h1 : ‖x e.1 - x e.2‖^2 = s :=
      ((mem_pairs _ _).mp (Finset.inl_mem_disjSum.mp (h.activeRows he))).2
    have h2 : ‖y e.1 - y e.2‖^2 = t :=
      ((mem_pairs _ _).mp (Finset.inl_mem_disjSum.mp (hy he))).2
    have hh := pair_gain x e (y-x)
    rwa [Pi.sub_apply,Pi.sub_apply,add_sub_cancel,add_sub_cancel,h1,h2] at hh
  obtain ⟨c,hc,he⟩ := h.weights
  have hn (i) (hi : i ∈ U) : c i * rows x n i (y-x) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (hc i hi).le
    cases i with
    | inl e =>
      change A x e (y-x) ≤ 0
      linarith [gain e hi,sq_nonneg ‖D e (y-x)‖]
    | inr w =>
      have h1 : ⟪n w.2,x w.1⟫ = b w.2 :=
        (mem_walls _ _).mp (Finset.inr_mem_disjSum.mp (h.activeRows hi))
      have h2 : ⟪n w.2,y w.1⟫ = b w.2 :=
        (mem_walls _ _).mp (Finset.inr_mem_disjSum.mp (hy hi))
      change ⟪n w.2,y w.1 - x w.1⟫ ≤ 0
      rw [inner_sub_right,h1,h2,sub_self]
  have hz := (Finset.sum_eq_zero_iff_of_nonpos hn).mp (he (y-x))
  have hq (e) (hh : Sum.inl e ∈ U) : t = s + ‖D e (y-x)‖^2 := by
    have h0 : A x e (y-x) = 0 := (mul_eq_zero.mp (hz _ hh)).resolve_left (hc _ hh).ne'
    simpa [h0] using gain e hh
  obtain ⟨e,hh⟩ := h.pair hi
  have eq : s = t := le_antisymm (by linarith [hq e hh,sq_nonneg ‖D e (y-x)‖]) ht
  refine ⟨eq,fun a ha => ?_⟩
  have hh' : ‖D a (y-x)‖^2 = 0 := by linarith [hq a ha]
  have h0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hh')
  rw [map_sub] at h0
  exact sub_eq_zero.mp h0

omit [FiniteDimensional ℝ E] in
theorem support_unique (hi : StrictRoom n b) {y : V → E} {t : ℝ}
    (hx : Stress x n b s U) (hy : Stress y n b t U) :
    s = t ∧ ∀ e, Sum.inl e ∈ U → D e x = D e y := by
  rcases le_total s t with h|h
  · obtain ⟨h1,h2⟩ := hy.compare hi hx.activeRows h
    exact ⟨h1.symm,h2⟩
  obtain ⟨h1,h2⟩ := hx.compare hi hy.activeRows h
  exact ⟨h1,fun e he => (h2 e he).symm⟩

end Separation.Geometry
