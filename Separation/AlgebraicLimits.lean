import Separation.Transcendental

/-! # Algebraic endpoints, one-sided limits and coefficients -/
noncomputable section
namespace Separation.Ground
open Polynomial Filter Topology Set Geometry Distance
open scoped Classical
variable {f : ℝ → ℝ} {A : Type} [CommRing A]

lemma near_test (hf : OverK f) (ι : K →+* A) (z t e : A) :
    Test ι (fun x => dist (f (x t)) (x z) < x e) := by
  let P := fun x : A →+* ℝ => fun y => f (x t) = y ∧ y-x z < x e ∧ -(x e) < y-x z
  have ht : Test ι (fun x => ∃ y, P x y) := by
    apply real
    apply (hf (C.comp ι) (C t) X).conj
    apply ((lt (C.comp ι) (X-C z) (C e)).conj (lt _ (-(C e)) (X-C z))).congr
    intro x _
    simp [RingHom.comp_apply]
  exact ht.congr fun x _ => by simp [P,Real.dist_eq,abs_lt,and_comm]

lemma local_test (hf : OverK f) (ι : K →+* A) (z e : A) :
    Test ι (fun x => ∀ᶠ t in 𝓝[>] (0:ℝ), dist (f t) (x z) < x e) := by
  have he : Test ι (fun x => ∃ d : ℝ, 0 < d ∧
      ∀ t : ℝ, (0 < t ∧ t < d) → dist (f t) (x z) < x e) := by
    apply real
    apply Test.conj
    · exact (lt _ 0 X).congr (fun x _ => by simp)
    apply forall_real
    apply Test.imp
    · apply ((lt (C.comp (C.comp ι)) 0 X).conj (lt (C.comp (C.comp ι)) X (C X))).congr
      intro x _
      simp [RingHom.comp_apply]
    exact near_test hf _ (C (C z)) X (C (C e))
  apply he.congr
  intro x _
  rw [Filter.Eventually,mem_nhdsGT_iff_exists_Ioo_subset]
  exact ⟨fun ⟨d,hd,h⟩ => ⟨d,hd,fun t ht => h t ht⟩,
    fun ⟨d,hd,h⟩ => ⟨d,hd,fun _ ht => h ht⟩⟩

theorem OverK.limit (hf : OverK f) {a : ℝ} (ha : Tendsto f (𝓝[>] 0) (𝓝 a)) :
    IsAlgebraic ℚ a := by
  have he : Test C (fun x : K[X] →+* ℝ => Tendsto f (𝓝[>] 0) (𝓝 (x X))) := by
    have h : Test C (fun x : K[X] →+* ℝ => ∀ e : ℝ, 0 < e →
        ∀ᶠ t in 𝓝[>] (0:ℝ), dist (f t) (x X) < e) := by
      apply forall_real
      apply Test.imp _ (local_test hf (C.comp (C (R := K))) (C X) X)
      exact (lt _ 0 X).congr fun _ _ => by simp
    exact h.congr fun _ _ => Metric.tendsto_nhds.symm
  apply isolated he
  intro x
  rw [at_var]
  exact ⟨fun h => tendsto_nhds_unique h ha,fun h => h.symm ▸ ha⟩

lemma OverK.scaled (hf : OverK f) (s d a : K) (m k : ℕ) :
    OverK (fun t => (f (incl s + incl d * t^m) - incl a) / t^k) := by
  intro A _ ι t y
  have hz := eq ι (t^k) 0
  have hv := hf ι (ι s + ι d * t^m) (y * t^k + ι a)
  apply ((hz.conj (eq ι 0 y)).disj (hz.neg.conj hv)).congr
  intro x hx
  simp only [map_pow,map_zero,map_add,map_mul,hx s,hx d,hx a]
  by_cases ht : x t ^ k = 0
  · simp [ht]
  simp only [ht,false_and,not_false_eq_true,true_and,false_or,div_eq_iff ht,sub_eq_iff_eq_add]

theorem OverK.coefficient (hf : OverK f) {s d a c : ℝ} (hs : IsAlgebraic ℚ s)
    (hd : IsAlgebraic ℚ d) (ha : IsAlgebraic ℚ a) (m k : ℕ)
    (h : Tendsto (fun t => (f (s+d*t^m)-a)/t^k) (𝓝[>] 0) (𝓝 c)) : IsAlgebraic ℚ c :=
  OverK.limit (fun {_} _ => hf.scaled ⟨s,mem_algebraicClosure_iff.mpr hs⟩ ⟨d,mem_algebraicClosure_iff.mpr hd⟩
    ⟨a,mem_algebraicClosure_iff.mpr ha⟩ m k) h

theorem OverK.one_sided (hf : OverK f) {s d a : ℝ} (hs : IsAlgebraic ℚ s)
    (hd : IsAlgebraic ℚ d) (h : Tendsto (fun t => f (s+d*t)) (𝓝[>] 0) (𝓝 a)) :
    IsAlgebraic ℚ a := by
  apply hf.coefficient hs hd (show IsAlgebraic ℚ (0:ℝ) from isIntegral_zero.isAlgebraic) 1 0
  simpa using h

variable {V D W E : Type} [Fintype V] [Fintype D] [Fintype W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : OrthonormalBasis D ℝ E) (T : Finset (V × V)) {n : W → E} {b : W → ℝ}

lemma packing_end (H : Input B n b) {s : ℝ} (hs : 0 ≤ s)
    (he : ∀ t : ℝ, 0 ≤ t → ((levelAt (V := V) n b t).Nonempty ↔ t ≤ s)) :
    IsAlgebraic ℚ s := by
  have h : Test C (fun x : K[X] →+* ℝ => (levelAt (V := V) n b (x X)).Nonempty) := by
    have h' : Test C (fun x : K[X] →+* ℝ => ∃ v, ∃ z ∈ levelAt (V := V) n b (x X), score (∅ : Finset (V × V)) z = v) :=
      real (attainable B (∅ : Finset (V × V)) H (C.comp C) (C X) X)
    exact h'.congr fun _ _ => ⟨fun ⟨_,z,hz,_⟩ => ⟨z,hz⟩,fun ⟨z,hz⟩ => ⟨_,z,hz,rfl⟩⟩
  by_contra hn
  have hh := stable h hn
  simp only [at_var] at hh
  obtain ⟨t,ht,hg⟩ := ((hh.filter_mono (nhdsWithin_le_nhds (s := Ioi s))).and self_mem_nhdsWithin).exists
  have hl : s < t := hg
  exact hl.not_ge ((he t (hs.trans hl.le)).mp (ht.mpr ((he s hs).mpr le_rfl)))

theorem value_specialization [FiniteDimensional ℝ E] (H : Input B n b)
    (hc : IsCompact (levelAt (V := V) n b 0)) :
    (∃ S : Set ℝ, S.Finite ∧ (∀ x ∈ S, IsAlgebraic ℚ x) ∧
      ∀ x ∉ S, AnalyticAt ℝ (best T n b) x) ∧
    (∀ s, IsAlgebraic ℚ s → IsAlgebraic ℚ (best T n b s)) ∧
    ∀ s d a, IsAlgebraic ℚ s → IsAlgebraic ℚ d →
      Tendsto (fun t => best T n b (s+d*t)) (𝓝[>] 0) (𝓝 a) →
      IsAlgebraic ℚ a ∧ ∀ (m k : ℕ) (c : ℝ),
        Tendsto (fun t => (best T n b (s+d*t^m)-a)/t^k) (𝓝[>] 0) (𝓝 c) → IsAlgebraic ℚ c := by
  have hf : OverK (best T n b) := fun {_} _ => overK_best B T H hc
  refine ⟨algebraic_partition hf (Field.value_graphs T hc).1,fun _ => hf.specialize,?_⟩
  intro s d a hs hd ha
  have he := hf.one_sided hs hd ha
  exact ⟨he,fun m k _ => hf.coefficient hs hd he m k⟩

end Separation.Ground
