import Separation.Projection
import Separation.LocalGraph

/-! # Elimination of all finite real blocks in the ordered-field language -/
noncomputable section
namespace Separation.Field
open Real Signs Geometry Distance
open scoped Classical
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma Semialgebraic.congr {P Q : E → Prop} (h : Semialgebraic P) (e : ∀ x, P x ↔ Q x) :
    Semialgebraic Q := (funext fun x => propext (e x)) ▸ h

lemma project_coords {n : ℕ} {P : E → (Fin n → ℝ) → Prop}
    (h : Semialgebraic (fun z : E × (Fin n → ℝ) => P z.1 z.2)) :
    Semialgebraic (fun x => ∃ y, P x y) := by
  induction n generalizing E with
  | zero =>
    apply (h.pre (ContinuousLinearMap.inl ℝ E (Fin 0 → ℝ))).congr
    intro x
    change P x 0 ↔ _
    exact ⟨fun hx => ⟨_,hx⟩,fun ⟨y,hy⟩ => (Subsingleton.elim y 0 : y = 0) ▸ hy⟩
  | succ n ih =>
    let l := ContinuousLinearMap.fst ℝ E (Fin n → ℝ)
    let r := ContinuousLinearMap.snd ℝ E (Fin n → ℝ)
    let u := ContinuousLinearMap.fst ℝ (E × (Fin n → ℝ)) ℝ
    let v := ContinuousLinearMap.snd ℝ (E × (Fin n → ℝ)) ℝ
    let w : ((E × (Fin n → ℝ)) × ℝ) →L[ℝ] (Fin (n+1) → ℝ) :=
      ContinuousLinearMap.pi (fun i => Fin.cases v
        (fun j => (ContinuousLinearMap.proj j).comp (r.comp u)) i)
    let q (x : E) (y : Fin n → ℝ) (t : ℝ) := P x (w ((x,y),t))
    have H : Semialgebraic (fun z : E × (Fin n → ℝ) => ∃ t, q z.1 z.2 t) :=
      project_real (P := fun (z : E × (Fin n → ℝ)) t => q z.1 z.2 t) (h.pre ((l.comp u).prod w))
    apply (ih (P := fun x y => ∃ t, q x y t) H).congr
    intro x
    constructor
    · rintro ⟨y,t,ht⟩
      exact ⟨_,ht⟩
    rintro ⟨y,hy⟩
    have he : w ((x,Fin.tail y),y 0) = y := by
      funext i
      cases i using Fin.cases
      · rfl
      · rfl
    exact ⟨Fin.tail y,y 0,show P x _ from he.symm ▸ hy⟩

theorem project [FiniteDimensional ℝ F] {P : E → F → Prop}
    (h : Semialgebraic (fun z : E × F => P z.1 z.2)) :
    Semialgebraic (fun x => ∃ y, P x y) := by
  let b := (Module.finBasis ℝ F).equivFun.toContinuousLinearEquiv
  let l := ContinuousLinearMap.fst ℝ E (Fin (Module.finrank ℝ F) → ℝ)
  let r := ContinuousLinearMap.snd ℝ E (Fin (Module.finrank ℝ F) → ℝ)
  have h' := h.pre (l.prod (b.symm.toContinuousLinearMap.comp r))
  apply (project_coords (P := fun x y => P x (b.symm y)) h').congr
  intro x
  exact ⟨fun ⟨y,hy⟩ => ⟨_,hy⟩,fun ⟨y,hy⟩ => ⟨b y,by simpa using hy⟩⟩

theorem eliminate {P : E → Prop} (h : Formula P) : Semialgebraic P := by
  induction h with
  | @le X _ _ f g hf hg =>
    let a : polys X := ⟨f-g,(polys X).sub_mem hf hg⟩
    refine ⟨{a},fun x y e => ?_⟩
    have h : (0 < f x-g x) = (0 < f y-g y) := positive_sign (e a (by simp))
    simpa [sub_pos] using congrArg Not h
  | neg _ ih =>
    obtain ⟨S,hS⟩ := ih
    exact ⟨S,fun x y e => congrArg Not (hS x y e)⟩
  | conj _ _ h k =>
    obtain ⟨S,hS⟩ := h
    obtain ⟨T,hT⟩ := k
    refine ⟨S ∪ T,fun x y e => congrArg₂ And ?_ ?_⟩
    · exact hS x y (fun a ha => e a (Finset.mem_union_left _ ha))
    exact hT x y (fun a ha => e a (Finset.mem_union_right _ ha))
  | pull _ L ih => exact ih.pre L
  | @proj X Y _ _ _ _ _ R _ ih => exact project (P := R) ih

section
variable {H V W : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype V] [Fintype W] [FiniteDimensional ℝ H]
    (T : Finset (V × V)) (n : W → H) (b : W → ℝ)

/-- Both values, both maximizing correspondences and all local maxima.
A finite list of polynomial signs suffices for each graph. -/
theorem semialgebraic_graphs (hc : IsCompact (levelAt (V := V) n b 0)) :
    Semialgebraic (fun p : ℝ × ℝ =>
      (levelAt (V := V) n b p.1).Nonempty ∧ best T n b p.1 = p.2) ∧
    Semialgebraic (fun p : ℝ × (V → H) => Old T n b p.1 p.2) ∧
    Semialgebraic (fun p : ℝ × ℝ =>
      (Trace (V := V) n b (p.1^2)).Nonempty ∧ maximumScore T (Trace n b (p.1^2)) = p.2) ∧
    Semialgebraic (fun p : ℝ × (V → H) => p.2 ∈ Winners T n b (p.1^2)) ∧
    Semialgebraic (fun p : ℝ × (V → H) => p.2 ∈ localMaxima T n b (p.1^2)) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := four_graphs T n b hc
  exact ⟨eliminate h₁,eliminate h₂,eliminate h₃,eliminate h₄,eliminate (local_graph T n b)⟩

end
end Separation.Field
