import Separation.MaximaCount

/-! # Ordered-field descriptions in finite blocks of real variables

A linear functional is a finite linear combination of coordinates. A block
quantifier binds one real variable per basis vector. All atoms compare
polynomials. No closure, distance, root extraction or optimization is a
primitive operation of this language. -/
noncomputable section
namespace Separation.Field
open Geometry Distance Filter Topology Set
open scoped RealInnerProductSpace Classical
variable {X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : X → ℝ} {P Q : X → Prop}

inductive Term (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : (X → ℝ) → Prop
  | const (a : ℝ) : Term X (fun _ => a)
  | lin (L : X →L[ℝ] ℝ) : Term X L
  | add {u v} : Term X u → Term X v → Term X (fun x => u x + v x)
  | mul {u v} : Term X u → Term X v → Term X (fun x => u x * v x)

lemma Term.sum {I : Type} (S : Finset I) (u : I → X → ℝ) (h : ∀ i, Term X (u i)) :
    Term X (fun x => ∑ i ∈ S, u i x) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty];exact .const _
  | @insert i s hi ih => simp only [Finset.sum_insert hi];exact (h i).add ih

lemma Term.sq (hf : Term X f) : Term X (fun x => (f x)^2) := by
  simp only [pow_two]
  exact hf.mul hf

lemma Term.norm_sq [FiniteDimensional ℝ X] (L : X →L[ℝ] E) : Term X (fun x => ‖L x‖^2) := by
  let b := Module.finBasis ℝ X
  let u (i) := (b.coord i).toContinuousLinearMap
  let v (i) := (innerSL ℝ (L (b i))).comp L
  have he : (fun x => ‖L x‖^2) = fun x => ∑ i, u i x * v i x := by
    funext x
    rw [← real_inner_self_eq_norm_sq]
    have h := congrArg (fun y => ⟪L y,L x⟫) (b.sum_repr x)
    simp only [map_sum,map_smul,sum_inner,real_inner_smul_left] at h
    exact h.symm
  rw [he]
  exact Term.sum _ (fun i x => u i x * v i x) (fun _ => (.lin _ : Term X _).mul (.lin _))

/-- Formulas with a block of free variables of type X. -/
inductive Formula : {X : Type} → [NormedAddCommGroup X] → [NormedSpace ℝ X] →
    (X → Prop) → Prop
  | le {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → ℝ} :
      Term X f → Term X g → Formula (fun x => f x ≤ g x)
  | neg {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : X → Prop} :
      Formula P → Formula (fun x => ¬ P x)
  | conj {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P Q : X → Prop} :
      Formula P → Formula Q → Formula (fun x => P x ∧ Q x)
  | pull {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] {P : X → Prop} :
      Formula P → (L : Y →L[ℝ] X) → Formula (fun y => P (L y))
  | proj {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {P : X → Y → Prop} :
      Formula (fun z : X × Y => P z.1 z.2) → Formula (fun x => ∃ y, P x y)

lemma Formula.congr (h : Formula P) (e : ∀ x, P x ↔ Q x) : Formula Q :=
  (funext fun x => propext (e x)) ▸ h

lemma Formula.lt (h : Term X f) (k : Term X g) : Formula (fun x => f x < g x) :=
  (Formula.le k h).neg.congr fun _ => not_le

lemma Formula.eq (h : Term X f) (k : Term X g) : Formula (fun x => f x = g x) :=
  ((Formula.le h k).conj (.le k h)).congr fun _ => le_antisymm_iff.symm

lemma Formula.imp (h : Formula P) (k : Formula Q) : Formula (fun x => P x → Q x) :=
  (h.conj k.neg).neg.congr fun _ => by tauto

lemma Formula.all [FiniteDimensional ℝ Y] {R : X → Y → Prop}
    (h : Formula (fun z : X × Y => R z.1 z.2)) : Formula (fun x => ∀ y, R x y) :=
  (Formula.proj (P := fun x y => ¬ R x y) h.neg).neg.congr fun _ => by simp

lemma Formula.finite {I : Type} [Finite I] {R : X → I → Prop}
    (h : ∀ i, Formula (fun x => R x i)) : Formula (fun x => ∀ i, R x i) := by
  have he (S : Finset I) : Formula (fun x => ∀ i ∈ S, R x i) := by
    induction S using Finset.induction_on with
    | empty => exact (Formula.le (.const 0) (.const 0)).congr fun _ => by simp
    | @insert i s hi ih => exact ((h i).conj ih).congr fun _ => by simp
  letI := Fintype.ofFinite I
  exact (he Finset.univ).congr fun _ => by simp

lemma Formula.fact (p : Prop) : Formula (fun _ : X => p) := by
  by_cases hp : p
  · exact (Formula.le (.const 0) (.const 0)).congr fun _ => by simp [hp]
  exact (Formula.lt (.const 0) (.const 0)).congr fun _ => by simp [hp]

end Separation.Field
