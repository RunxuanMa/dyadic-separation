import Separation.Puiseux
import Separation.EnvelopePartition

/-! # Convergent one-sided expansions of both values at every real parameter -/
noncomputable section
namespace Separation.Field
open Geometry Distance Filter Topology Set Ramification Signs
open scoped Classical

lemma Formula.right_constant {P : ℝ → Prop} (h : Formula P) :
    ∃ b : Prop, ∀ᶠ t in 𝓝[>] (0:ℝ), P t = b := by
  obtain ⟨S,hS⟩ := eliminate h
  have he (i : S) : ∃ c : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), Real.sign (atPoint t i.val) = c := by
    obtain ⟨p,hp⟩ := univariate (f := i.val.val) i.val.property
    change ∃ c : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), Real.sign (i.val.val t) = c
    simp_rw [← hp]
    by_cases hz : p = 0
    · exact ⟨0,by simp [hz]⟩
    exact ⟨_,(side_sign hz 0).1⟩
  choose c hc using he
  have hu := eventually_all.mpr hc
  obtain ⟨s,hs⟩ := hu.exists
  exact ⟨P s,hu.mono fun t ht => hS t s fun i hi =>
    (ht ⟨i,hi⟩).trans (hs ⟨i,hi⟩).symm⟩

variable {f : ℝ → ℝ}

theorem Graph.puiseux (h : Graph f) (hb : Bounded f) : Convergent f := by
  obtain ⟨S,hS⟩ := h.equations
  let P (i : S) (t : ℝ) := graphEval i.val (t,f t) = 0
  have he (i : S) : ∃ b : Prop, ∀ᶠ t in 𝓝[>] (0:ℝ), P i t = b :=
    (h.along (P := fun t y => graphEval i.val (t,y) = 0)
      (Formula.eq (graphTerm _) (.const 0))).right_constant
  choose b h1 using he
  let Q (i : S) := ∀ᶠ t in 𝓝 (0:ℝ), i.val.map (atPoint t) = 0
  have h2 : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i : S, Q i → i.val.map (atPoint t) = 0 := by
    apply eventually_all.mpr
    intro i
    by_cases hq : Q i
    · exact (Eventually.filter_mono nhdsWithin_le_nhds hq).mono fun _ he _ => he
    exact Eventually.of_forall fun _ h => (hq h).elim
  obtain ⟨s,hs,hz⟩ := ((eventually_all.mpr h1).and h2).exists
  obtain ⟨p,hp,hn,hp'⟩ := hS s
  let i : S := ⟨p,hp⟩
  have hc : 𝓝[>] (0:ℝ) ≤ cofinite := (nhdsWithin_mono 0
    (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun _ ht => ne_of_gt ht)).trans (nhdsNE_le_cofinite _)
  refine analytic_polynomial (Good.from_plane p) ?_ hb (fun hq => hn (hz i hq))
  exact (h.continuity.filter_mono hc).and ((h1 i).mono fun _ ht => ht.mpr ((hs i).mp hp'))

lemma Graph.affine (h : Graph f) (s d : ℝ) : Graph (fun t => f (s+d*t)) := by
  let l := fst (X := ℝ × ℝ) (Y := ℝ)
  let u := snd (X := ℝ × ℝ) (Y := ℝ)
  let a := fst (X := ℝ) (Y := ℝ)
  let b := snd (X := ℝ) (Y := ℝ)
  have hh := (Formula.eq ((Term.const s).add ((Term.const d).mul (.lin (a.comp l))))
    (.lin u)).conj (Formula.pull h (u.prod (b.comp l)))
  exact (Formula.proj (P := fun (z : ℝ × ℝ) v => s+d*z.1 = v ∧ f v = z.2) hh).congr
    fun _ => by simp

variable {H V W : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype V] [Fintype W] [FiniteDimensional ℝ H]
    {T : Finset (V × V)} {n : W → H} {b : W → ℝ}

omit [FiniteDimensional ℝ H] [Fintype W] [InnerProductSpace ℝ H] [Fintype V] in
lemma score_bounded (T : Finset (V × V)) {C : Set (V → H)} (hc : IsCompact C) :
    ∃ M, ∀ K ⊆ C, IsCompact K → |maximumScore T K| ≤ M := by
  obtain ⟨M,hm⟩ := (hc.image (score_continuous T)).isBounded.exists_norm_le
  refine ⟨max M 0,fun K hs hk => ?_⟩
  by_cases hn : K.Nonempty
  · obtain ⟨x,hx,he⟩ := (attained T hk hn).1
    rw [← he,← Real.norm_eq_abs]
    exact (hm _ (mem_image_of_mem _ (hs hx))).trans (le_max_left ..)
  simp [maximumScore,not_nonempty_iff_eq_empty.mp hn]

/-- Take d = 1 or -1. There is no assertion about the value at t = 0 of the
unreparametrized function, which can differ from the one-sided limit. -/
theorem value_puiseux (T : Finset (V × V)) (hc : IsCompact (levelAt (V := V) n b 0))
    (s d : ℝ) : Convergent (fun t => best T n b (s+d*t)) ∧
      Convergent (fun t => maximumScore T (Trace n b ((s+d*t)^2))) := by
  obtain ⟨h,k⟩ := value_graphs T hc
  have hl (r : ℝ) := hc.of_isClosed_subset (isClosed_level n b (r^2) 0) (level_subset_zero r)
  obtain ⟨M,hm⟩ := score_bounded T hc
  refine ⟨(h.affine s d).puiseux ⟨M,Eventually.of_forall fun t =>
    hm _ (level_subset_zero _) (hl (s+d*t))⟩,(k.affine s d).puiseux ⟨M,?_⟩⟩
  exact Eventually.of_forall fun t =>
    hm _ ((trace_subset_level n b _).trans (level_subset_zero _))
      (isCompact_trace n b _ (hl (s+d*t)))

end Separation.Field
