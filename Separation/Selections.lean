import Separation.Line
import Mathlib.Order.PiLex

/-! # Definable enumeration of uniformly finite fibres -/
noncomputable section
namespace Separation.Field
open Filter Topology Set
open scoped Classical
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma Formula.disj {P Q : X → Prop} (h : Formula P) (k : Formula Q) :
    Formula (fun x => P x ∨ Q x) :=
  (h.neg.conj k.neg).neg.congr (fun x => by tauto)

lemma Formula.someIndex {I : Type} [Finite I] {P : X → I → Prop}
    (h : ∀ i, Formula (fun x => P x i)) : Formula (fun x => ∃ i, P x i) :=
  (Formula.finite (R := fun x i => ¬ P x i) (fun i => (h i).neg)).neg.congr
    (fun _ => by simp)

abbrev coord (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.toContinuousLinearMap

def key (y : E) := toLex ((Module.finBasis ℝ E).equivFun y)

lemma key_inj : Function.Injective (key (E := E)) :=
  toLex.injective.comp (Module.finBasis ℝ E).equivFun.injective

lemma vector_zero (L : X →L[ℝ] E) : Formula (fun x => L x = 0) := by
  have hp : Formula (fun x => ∀ i, coord i (L x) = 0) :=
    Formula.finite (fun i => Formula.eq (.lin ((coord i).comp L)) (.const 0))
  apply hp.congr
  intro x
  exact ⟨fun he => (Module.finBasis ℝ E).equivFun.injective
    (by rw [map_zero]; exact funext he),fun he i => by rw [he,map_zero]⟩

lemma lex_lt (L R : X →L[ℝ] E) : Formula (fun x => key (L x) < key (R x)) := by
  change Formula (fun x => ∃ i, (∀ j, j < i → coord j (L x) = coord j (R x)) ∧
    coord i (L x) < coord i (R x))
  apply Formula.someIndex
  intro i
  apply Formula.conj
  · apply Formula.finite
    intro j
    exact (Formula.fact (j < i)).imp
      (Formula.eq (.lin ((coord j).comp L)) (.lin ((coord j).comp R)))
  exact Formula.lt (.lin ((coord i).comp L)) (.lin ((coord i).comp R))

variable {R : ℝ → Set E}

def first (R : ℝ → Set E) (x : ℝ) (y : E) :=
  (y ∈ R x ∧ ∀ z, z ∈ R x → ¬ key z < key y) ∨ (¬ (R x).Nonempty ∧ y = 0)

lemma first_formula (h : Formula (fun p : ℝ × E => p.2 ∈ R p.1)) :
    Formula (fun p : ℝ × E => first R p.1 p.2) := by
  let t := fst (X := ℝ) (Y := E)
  let y := snd (X := ℝ) (Y := E)
  let l := fst (X := ℝ × E) (Y := E)
  let z := snd (X := ℝ × E) (Y := E)
  have he : Formula (fun x => (R x).Nonempty) := Formula.proj (P := fun x y => y ∈ R x) h
  unfold first
  exact (h.conj (Formula.all (R := fun p u => u ∈ R p.1 → ¬ key u < key p.2)
    ((h.pull ((t.comp l).prod z)).imp (lex_lt z (y.comp l)).neg))).disj
    ((he.neg.pull t).conj (vector_zero y))

lemma select (h : Formula (fun p : ℝ × E => p.2 ∈ R p.1)) (hf : ∀ x, (R x).Finite) :
    ∃ f : ℝ → E, Graph f ∧ ∀ x, (R x).Nonempty → f x ∈ R x := by
  have he (x) : ∃ y, first R x y := by
    by_cases hn : (R x).Nonempty
    · obtain ⟨y,hy,hm⟩ := (hf x).toFinset.exists_min_image key
        (by simpa using hn)
      exact ⟨y,.inl ⟨by simpa using hy,fun z hz => not_lt_of_ge (hm z (by simpa using hz))⟩⟩
    exact ⟨0,.inr ⟨hn,rfl⟩⟩
  choose f he using he
  refine ⟨f,(first_formula h).congr ?_,?_⟩
  · rintro ⟨x,y⟩
    change first R x y ↔ f x = y
    refine ⟨fun h => ?_,fun e => e ▸ he x⟩
    rcases he x with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rcases h with ⟨hc,hd⟩|⟨hc,hd⟩
    · exact key_inj (le_antisymm (le_of_not_gt (hb _ hc)) (le_of_not_gt (hd _ ha)))
    · exact (hc ⟨_,ha⟩).elim
    · exact (ha ⟨_,hc⟩).elim
    exact hb.trans hd.symm
  intro x hx
  exact (he x).elim And.left fun h => (h.1 hx).elim

theorem enumerate (h : Formula (fun p : ℝ × E => p.2 ∈ R p.1)) {N : ℕ}
    (hf : ∀ x, (R x).Finite ∧ (R x).ncard ≤ N) :
    ∃ S : Finset (ℝ → E), S.card ≤ N ∧ (∀ f ∈ S, Graph f) ∧
      ∀ x y, y ∈ R x → ∃ f ∈ S, f x = y := by
  induction N generalizing R with
  | zero =>
    refine ⟨∅,by simp,by simp,fun x y hy => ?_⟩
    rw [(Set.ncard_eq_zero (hf x).1).mp (Nat.eq_zero_of_le_zero (hf x).2)] at hy
    exact hy.elim
  | succ n ih =>
    obtain ⟨f,hg,hs⟩ := select h fun x => (hf x).1
    let U (x : ℝ) := {y | y ∈ R x ∧ f x ≠ y}
    have hu (x) : (U x).Finite ∧ (U x).ncard ≤ n := by
      have hl : U x ⊆ R x := fun _ hy => hy.1
      refine ⟨(hf x).1.subset hl,?_⟩
      by_cases he : (R x).Nonempty
      · have hl' : U x ⊂ R x := ⟨hl,fun e => (e (hs x he)).2 rfl⟩
        exact Nat.le_of_lt_succ ((Set.ncard_lt_ncard hl' (hf x).1).trans_le (hf x).2)
      have hz : U x = ∅ := Set.not_nonempty_iff_eq_empty.mp fun ⟨y,hy⟩ => he ⟨y,hy.1⟩
      simp [hz]
    obtain ⟨S,hc,hm,hk⟩ := ih (R := U) (h.conj (Formula.neg hg)) hu
    refine ⟨insert f S,(Finset.card_insert_le _ _).trans (Nat.succ_le_succ hc),?_,?_⟩
    · simpa only [Finset.forall_mem_insert] using And.intro hg hm
    intro x y hy
    by_cases he : f x = y
    · exact ⟨f,Finset.mem_insert_self ..,he⟩
    obtain ⟨g,hg,ht⟩ := hk x y ⟨hy,he⟩
    exact ⟨g,Finset.mem_insert_of_mem hg,ht⟩

end Separation.Field
