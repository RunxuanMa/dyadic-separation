import Separation.Descriptions
import Separation.Value

/-! # Ordered-field graphs of the two value functions and optimizer correspondences -/
noncomputable section
namespace Separation.Field
open Geometry Distance Filter Topology Set
open scoped RealInnerProductSpace Classical
variable {E V F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype V] [Fintype F] [FiniteDimensional ℝ E]
    (T : Finset (V × V)) (n : F → E) (b : F → ℝ)
    {K : ℝ → Set (V → E)}

lemma values (hK : Formula (fun p : ℝ × (V → E) => p.2 ∈ K p.1)) :
    Formula (fun p : ℝ × ℝ => p.2 ∈ score T '' K p.1) := by
  have h : Formula (fun p : ℝ × ℝ => ∃ y : V → E, y ∈ K p.1 ∧ score T y = p.2) := by
    apply Formula.proj
    let l := fst (X := ℝ × ℝ) (Y := V → E)
    let r := snd (X := ℝ × ℝ) (Y := V → E)
    let a := fst (X := ℝ) (Y := ℝ)
    let b := snd (X := ℝ) (Y := ℝ)
    exact (hK.pull ((a.comp l).prod r)).conj (score_graph T r (b.comp l))
  exact h

lemma maxima_graph (hK : Formula (fun p : ℝ × (V → E) => p.2 ∈ K p.1))
    (hc : ∀ t, IsCompact (K t)) :
    Formula (fun p : ℝ × ℝ => (K p.1).Nonempty ∧ maximumScore T (K p.1) = p.2) := by
  have hv := values T hK
  have h : Formula (fun p : ℝ × ℝ => ∀ a : ℝ, a ∈ score T '' K p.1 → a ≤ p.2) := by
    apply Formula.all
    let l := fst (X := ℝ × ℝ) (Y := ℝ)
    let r := snd (X := ℝ × ℝ) (Y := ℝ)
    let a := fst (X := ℝ) (Y := ℝ)
    let b := snd (X := ℝ) (Y := ℝ)
    exact (hv.pull ((a.comp l).prod r)).imp (.le (.lin r) (.lin (b.comp l)))
  apply (hv.conj h).congr
  rintro ⟨t,a⟩
  constructor
  · rintro ⟨⟨x,hx,he⟩,hu⟩
    exact ⟨⟨x,hx⟩,IsGreatest.csSup_eq (s := score T '' K t) ⟨⟨x,hx,he⟩,fun _ => hu _⟩⟩
  rintro ⟨hn,he⟩
  obtain ⟨⟨x,hx,he'⟩,hu⟩ := attained T (hc t) hn
  refine ⟨⟨x,hx,he'.trans he⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact (hu y hy).trans_eq he

lemma optimizers_graph (hK : Formula (fun p : ℝ × (V → E) => p.2 ∈ K p.1))
    (hc : ∀ t, IsCompact (K t)) :
    Formula (fun p : ℝ × (V → E) => p.2 ∈ K p.1 ∧ score T p.2 = maximumScore T (K p.1)) := by
  have h : Formula (fun p : ℝ × (V → E) => ∃ r : ℝ, score T p.2 = r ∧
      (K p.1).Nonempty ∧ maximumScore T (K p.1) = r) := by
    apply Formula.proj
    let l := fst (X := ℝ × (V → E)) (Y := ℝ)
    let r := snd (X := ℝ × (V → E)) (Y := ℝ)
    let a := fst (X := ℝ) (Y := V → E)
    let b := snd (X := ℝ) (Y := V → E)
    exact (score_graph T (b.comp l) r).conj ((maxima_graph T hK hc).pull ((a.comp l).prod r))
  apply (hK.conj h).congr
  intro p
  constructor
  · rintro ⟨hy,r,hr,_,he⟩
    exact ⟨hy,hr.trans he.symm⟩
  exact fun ⟨hy,he⟩ => ⟨hy,_,he,⟨_,hy⟩,rfl⟩

theorem four_graphs (hc : IsCompact (levelAt (V := V) n b 0)) :
    Formula (fun p : ℝ × ℝ =>
      (levelAt (V := V) n b p.1).Nonempty ∧ best T n b p.1 = p.2) ∧
    Formula (fun p : ℝ × (V → E) => Old T n b p.1 p.2) ∧
    Formula (fun p : ℝ × ℝ =>
      (Trace (V := V) n b (p.1^2)).Nonempty ∧ maximumScore T (Trace n b (p.1^2)) = p.2) ∧
    Formula (fun p : ℝ × (V → E) => p.2 ∈ Winners T n b (p.1^2)) := by
  let l := fst (X := ℝ) (Y := V → E)
  let r := snd (X := ℝ) (Y := V → E)
  have h : Formula (fun p : ℝ × (V → E) => p.2 ∈ levelAt n b p.1) :=
    feasible n b r (Term.sq (.lin l)) (.const 0)
  have h' : Formula (fun p : ℝ × (V → E) => p.2 ∈ Trace n b (p.1^2)) := trace n b r l
  have hc₁ (s : ℝ) : IsCompact (levelAt (V := V) n b s) :=
    hc.of_isClosed_subset (isClosed_level n b (s^2) 0) (level_subset_zero s)
  have hc₂ (s : ℝ) : IsCompact (Trace (V := V) n b (s^2)) :=
    isCompact_trace n b (s^2) (hc₁ s)
  exact ⟨maxima_graph T h hc₁,optimizers_graph T h hc₁,
    maxima_graph (K := fun s => Trace n b (s^2)) T h' hc₂,
    optimizers_graph (K := fun s => Trace n b (s^2)) T h' hc₂⟩

end Separation.Field
