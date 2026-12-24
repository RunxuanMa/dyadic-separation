import Separation.Nash

/-! # A single finite partition for the envelope and all three correspondences -/
noncomputable section
namespace Separation.Field
open Geometry Distance Filter Topology Set
open scoped Classical

lemma Graph.total {f : ℝ → ℝ} {P : ℝ → Prop}
    (h : Formula (fun z : ℝ × ℝ => P z.1 ∧ f z.1 = z.2)) (e : ∀ x, ¬ P x → f x = 0) :
    Graph f := by
  have hp : Formula P := (Formula.proj (P := fun x y => P x ∧ f x = y) h).congr
    fun _ => by simp
  let l := fst (X := ℝ) (Y := ℝ)
  let r := snd (X := ℝ) (Y := ℝ)
  apply (h.disj ((hp.neg.pull l).conj (Formula.eq (.const 0) (.lin r)))).congr
  rintro ⟨x,y⟩
  change (P x ∧ f x = y ∨ ¬ P x ∧ 0 = y) ↔ f x = y
  by_cases hx : P x
  · simp [hx]
  simp [hx,e x hx]

variable {H V W : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype V] [Fintype W] [FiniteDimensional ℝ H]
    {T : Finset (V × V)} {n : W → H} {b : W → ℝ}

theorem value_graphs (T : Finset (V × V)) (hc : IsCompact (levelAt (V := V) n b 0)) :
    Graph (best T n b) ∧ Graph (fun t => maximumScore T (Trace n b (t^2))) := by
  obtain ⟨h,_,k,_⟩ := four_graphs T n b hc
  constructor
  · apply Graph.total (P := fun t => (levelAt (V := V) n b t).Nonempty) h
    intro x hx
    simp [best,maximumScore,not_nonempty_iff_eq_empty.mp hx]
  apply Graph.total (P := fun t => (Trace (V := V) n b (t^2)).Nonempty) k
  intro x hx
  simp [maximumScore,not_nonempty_iff_eq_empty.mp hx]

theorem value_nash (T : Finset (V × V)) (hc : IsCompact (levelAt (V := V) n b 0)) :
    ∀ᶠ t in cofinite, AnalyticAt ℝ (best T n b) t ∧
      AnalyticAt ℝ (fun s => maximumScore T (Trace n b (s^2))) t :=
  (value_graphs T hc).1.nash.and (value_graphs T hc).2.nash

def locals (T : Finset (V × V)) (n : W → H) (b : W → ℝ) (s : ℝ) :=
  {x | 0 < s ∧ x ∈ localMaxima T n b (s^2)}

lemma locals_graph (T : Finset (V × V)) (n : W → H) (b : W → ℝ) :
    Formula (fun z : ℝ × (V → H) => z.2 ∈ locals T n b z.1) :=
  (Formula.lt (Term.const 0) (Term.lin (fst (X := ℝ) (Y := V → H)))).conj (local_graph T n b)

lemma score_along {f : ℝ → V → H} (h : Graph f) (T : Finset (V × V)) :
    Graph (fun t => score T (f t)) := by
  let l := fst (X := ℝ × ℝ) (Y := V → H)
  let y := snd (X := ℝ × ℝ) (Y := V → H)
  let a := fst (X := ℝ) (Y := ℝ)
  let b := snd (X := ℝ) (Y := ℝ)
  have he := (Formula.pull h ((a.comp l).prod y)).conj (score_graph T y (b.comp l))
  exact (Formula.proj (P := fun (x : ℝ × ℝ) v => f x.1 = v ∧ score T v = x.2) he).congr
    (fun _ => by simp)

omit [Fintype W] [FiniteDimensional ℝ H] in
lemma old_local (hc : IsCompact (levelAt (V := V) n b 0))
    {x : V → H} {s : ℝ} (hs : 0 < s) (hx : Old T n b s x) : x ∈ locals T n b s := by
  refine ⟨hs,hx.1,1,one_pos,fun z _ hz => ?_⟩
  rw [hx.2]
  exact (attained T (hc.of_isClosed_subset (isClosed_level n b (s^2) 0)
    (level_subset_zero s)) ⟨_,hx.1⟩).2 _ hz

lemma winner_local (hc : IsCompact (levelAt (V := V) n b 0))
    {x : V → H} {s : ℝ} (hs : 0 < s) (hx : x ∈ Winners T n b (s^2)) : x ∈ locals T n b s := by
  have hl := hc.of_isClosed_subset (isClosed_level n b (s^2) 0) (level_subset_zero s)
  obtain ⟨d,hd,he⟩ := trace_local_max T n b (s^2) hl hx
  refine ⟨hs,trace_subset_level n b (s^2) hx.1,d,hd,fun z hz hy => ?_⟩
  exact he z hz (active_of_real x n b (s^2) hy)

def bound (V W H : Type) [Fintype V] [Fintype W] [NormedAddCommGroup H] [NormedSpace ℝ H] :=
  2 ^ (Fintype.card V * Module.finrank ℝ H) *
    (Fintype.card V * Fintype.card W + (Fintype.card V).choose 2).choose
      (Fintype.card V * Module.finrank ℝ H)

/-- The finite exceptions are common to values, all coordinates, scores and
branch membership. The covering statement includes the exceptional fibres. -/
theorem envelope_partition (ht : PairList T) (hw : Wide n b)
    (hc : IsCompact (levelAt (V := V) n b 0)) :
    ∃ S : Finset (ℝ → V → H), S.card ≤ bound V W H ∧
      (∀ f ∈ S, Graph f ∧ Graph (fun t => score T (f t))) ∧
      (∀ t > 0, ∀ x, x ∈ localMaxima T n b (t^2) ∨ Old T n b t x ∨ x ∈ Winners T n b (t^2) →
        ∃ f ∈ S, f t = x) ∧
      (∀ t > 0, (levelAt (V := V) n b t).Nonempty → IsGreatest
        {v | ∃ f ∈ S, f t ∈ locals T n b t ∧ v = score T (f t)} (best T n b t)) ∧
      ∀ᶠ t in cofinite, AnalyticAt ℝ (best T n b) t ∧
        AnalyticAt ℝ (fun s => maximumScore T (Trace n b (s^2))) t ∧
        ∀ f ∈ S, AnalyticAt ℝ f t ∧ AnalyticAt ℝ (fun s => score T (f s)) t ∧
          ∀ᶠ s in 𝓝 t, (f s ∈ locals T n b s ↔ f t ∈ locals T n b t) ∧
            (Old T n b s (f s) ↔ Old T n b t (f t)) ∧
            (f s ∈ Winners T n b (s^2) ↔ f t ∈ Winners T n b (t^2)) := by
  have hf (t : ℝ) : (locals T n b t).Finite ∧ (locals T n b t).ncard ≤ bound V W H := by
    by_cases ht' : 0 < t
    · simpa [locals,ht',bound] using local_maxima_count ht hw (sq_pos_of_pos ht')
    simp [locals,ht']
  obtain ⟨S,hcS,hm,hex⟩ := enumerate (locals_graph T n b) hf
  refine ⟨S,hcS,fun f h => ⟨hm f h,score_along (hm f h) T⟩,?_,?_,?_⟩
  · intro t ht x hx
    apply hex
    rcases hx with h|h|h
    · exact ⟨ht,h⟩
    · exact old_local hc ht h
    exact winner_local hc ht h
  · intro t ht hn
    obtain ⟨⟨x,hx,he⟩,hb⟩ := attained T
      (hc.of_isClosed_subset (isClosed_level n b (t^2) 0) (level_subset_zero t)) hn
    have hh := old_local (T := T) hc ht (x := x) ⟨hx,he⟩
    obtain ⟨f,hf,hf'⟩ := hex _ _ hh
    refine ⟨⟨f,hf,by rwa [hf'],by rw [hf'];exact he.symm⟩,?_⟩
    rintro _ ⟨g,_,hg,rfl⟩
    exact hb _ hg.2.1
  have hv := value_nash T hc
  refine (hv.mono fun _ he => he.1).and ((hv.mono fun _ he => he.2).and ((S.eventually_all).mpr ?_))
  intro f h
  have hg := hm f h
  obtain ⟨_,ho,_,hw⟩ := four_graphs T n b hc
  have hl := (hg.along (P := fun t y => y ∈ locals T n b t) (locals_graph T n b)).partition
  have ha := (hg.along (P := Old T n b) ho).partition
  have hr := (hg.along (P := fun t y => y ∈ Winners T n b (t^2)) hw).partition
  filter_upwards [hg.nash_block,(score_along hg T).nash,hl,ha,hr] with t h1 h2 h3 h4 h5
  refine ⟨h1,h2,?_⟩
  filter_upwards [h3,h4,h5] with s e1 e2 e3 using ⟨iff_of_eq e1,iff_of_eq e2,iff_of_eq e3⟩

end Separation.Field
