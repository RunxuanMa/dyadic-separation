import Separation.ValueGraphs

/-! # Local maxima as ordered-field formulas -/
noncomputable section
namespace Separation.Field
open Geometry Distance Filter Topology Set
open scoped RealInnerProductSpace Classical
variable {X E V F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype V] [Fintype F] [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]
    {f g : X → ℝ} {P Q : X → Prop}
    (T : Finset (V × V)) (n : F → E) (b : F → ℝ)


omit [FiniteDimensional ℝ E] in
lemma compare_scores (x y : X →L[ℝ] (V → E)) :
    Formula (fun z => score T (x z) ≤ score T (y z)) := by
  have h : Formula (fun z => ∃ p : ℝ × ℝ, score T (x z) = p.1 ∧
      score T (y z) = p.2 ∧ p.1 ≤ p.2) := by
    apply Formula.proj
    let l := fst (X := X) (Y := ℝ × ℝ)
    let r := snd (X := X) (Y := ℝ × ℝ)
    let a := (fst (X := ℝ) (Y := ℝ)).comp r
    let b := (snd (X := ℝ) (Y := ℝ)).comp r
    exact (score_graph T (x.comp l) a).conj
      ((score_graph T (y.comp l) b).conj (.le (.lin a) (.lin b)))
  apply h.congr
  intro z
  constructor
  · rintro ⟨p,hp,hq,he⟩
    rwa [hp,hq]
  exact fun h => ⟨(_, _),rfl,rfl,h⟩

theorem local_graph :
    Formula (fun p : ℝ × (V → E) => p.2 ∈ localMaxima T n b (p.1^2)) := by
  let t := fst (X := ℝ) (Y := V → E)
  let x := snd (X := ℝ) (Y := V → E)
  have h : Formula (fun p : ℝ × (V → E) => RealFeas n b (p.1^2) p.2 0 ∧
      ∃ r : ℝ, 0 < r ∧ ∀ y : V → E, (0 < r → dist y p.2 < r) →
        RealFeas n b (p.1^2) y 0 → score T y ≤ score T p.2) := by
    apply Formula.conj
    · exact feasible n b x (Term.sq (.lin t)) (.const 0)
    apply Formula.proj
    let a := fst (X := ℝ × (V → E)) (Y := ℝ)
    let r := snd (X := ℝ × (V → E)) (Y := ℝ)
    apply Formula.conj
    · exact Formula.lt (.const 0) (.lin r)
    apply Formula.all
    let l := fst (X := (ℝ × (V → E)) × ℝ) (Y := V → E)
    let y := snd (X := (ℝ × (V → E)) × ℝ) (Y := V → E)
    let z := (x.comp a).comp l
    exact (tube y z (.lin (r.comp l))).imp
      ((feasible n b y (Term.sq (.lin ((t.comp a).comp l))) (.const 0)).imp
        (compare_scores T y z))
  apply h.congr
  intro p
  constructor
  · rintro ⟨hx,r,hr,h⟩
    exact ⟨hx,r,hr,fun v hv => h _ (fun _ => by rw [dist_eq_norm,add_sub_cancel_left]; exact hv)⟩
  rintro ⟨hx,r,hr,h⟩
  refine ⟨hx,r,hr,fun y hy => ?_⟩
  simpa only [add_sub_cancel] using h (y-p.2) (by rw [← dist_eq_norm];exact hy hr)

end Separation.Field
