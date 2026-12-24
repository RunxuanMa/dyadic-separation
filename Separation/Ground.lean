import Separation.ValuePuiseux
import Mathlib.FieldTheory.AlgebraicClosure

/-! # Sign tests over the field of real algebraic numbers
A test is uniform over all evaluations fixing this ground field. Specialization
never introduces a new real constant into the test ring. -/
noncomputable section
namespace Separation.Ground
open Real Polynomial Signs
open scoped Classical

abbrev K := ↥(algebraicClosure ℚ ℝ)
abbrev incl : K →+* ℝ := algebraMap K ℝ
variable {A : Type} [CommRing A] {ι : K →+* A}
    {P Q : (A →+* ℝ) → Prop}

def Fixes (ι : K →+* A) (x : A →+* ℝ) := ∀ c : K, x (ι c) = incl c

def Test (ι : K →+* A) (P : (A →+* ℝ) → Prop) : Prop :=
  ∃ S : Finset A, ∀ x y : A →+* ℝ, Fixes ι x → Fixes ι y →
    (∀ i ∈ S, sign (x i) = sign (y i)) → P x = P y

lemma Test.congr (h : Test ι P) (he : ∀ x, Fixes ι x → (P x ↔ Q x)) : Test ι Q := by
  obtain ⟨S,hS⟩ := h
  refine ⟨S,fun x y hx hy e => ?_⟩
  rw [← propext (he _ hx),← propext (he _ hy),hS x y hx hy e]

lemma Test.conj (h : Test ι P) (k : Test ι Q) : Test ι (fun x => P x ∧ Q x) := by
  obtain ⟨S,hS⟩ := h
  obtain ⟨U,hU⟩ := k
  exact ⟨S ∪ U,fun x y hx hy e =>
    congrArg₂ And (hS x y hx hy fun a ha => e a (Finset.mem_union_left _ ha))
      (hU x y hx hy fun a ha => e a (Finset.mem_union_right _ ha))⟩

lemma Test.neg (h : Test ι P) : Test ι (fun x => ¬P x) := by
  obtain ⟨S,hS⟩ := h
  exact ⟨S,fun x y hx hy he => congrArg Not (hS x y hx hy he)⟩

lemma Test.disj (h : Test ι P) (k : Test ι Q) : Test ι (fun x => P x ∨ Q x) :=
  (h.neg.conj k.neg).neg.congr fun _ _ => by tauto

lemma Test.imp (h : Test ι P) (k : Test ι Q) : Test ι (fun x => P x → Q x) :=
  (h.conj k.neg).neg.congr fun _ _ => by tauto

lemma Test.all {I : Type} [Finite I] {R : (A →+* ℝ) → I → Prop}
    (h : ∀ i, Test ι (fun x => R x i)) : Test ι (fun x => ∀ i, R x i) := by
  letI := Fintype.ofFinite I
  choose S hS using h
  refine ⟨Finset.univ.biUnion S,fun x y hx hy he => propext (forall_congr' fun i =>
    iff_of_eq (hS i x y hx hy ?_))⟩
  exact fun a ha => he a (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩)

lemma lt (ι : K →+* A) (a b : A) : Test ι (fun x => x a < x b) := by
  refine ⟨{b-a},fun x y _ _ h => ?_⟩
  have e := positive_sign (h (b-a) (by simp))
  simpa [sub_pos] using e

lemma le (ι : K →+* A) (a b : A) : Test ι (fun x => x a ≤ x b) :=
  (lt ι b a).neg.congr fun _ _ => not_lt

lemma eq (ι : K →+* A) (a b : A) : Test ι (fun x => x a = x b) :=
  ((le ι a b).conj (le ι b a)).congr fun _ _ => le_antisymm_iff.symm

lemma extend (x : A →+* ℝ) (t : ℝ) : (eval₂RingHom x t).comp C = x := by
  ext a
  exact eval₂_C _ _

lemma real {R : (A →+* ℝ) → ℝ → Prop}
    (h : Test (C.comp ι) (fun x => R (x.comp C) (x X))) :
    Test ι (fun x => ∃ t, R x t) := by
  obtain ⟨S,hS⟩ := h
  let f : S × Bool → A[X] := fun i => if i.2 then i.1.val else -i.1.val
  obtain ⟨T,hT⟩ := all_patterns f
  have tr (x y : A →+* ℝ) (hx : Fixes ι x) (hy : Fixes ι y)
      (e : Set.range (pattern f x) = Set.range (pattern f y)) (h : ∃ t, R x t) :
      ∃ t, R y t := by
    obtain ⟨t,ht⟩ := h
    obtain ⟨u,hu⟩ := (show pattern f x t ∈ Set.range (pattern f y) by
      rw [← e];exact ⟨t,rfl⟩)
    have he (p : A[X]) (hp : p ∈ S) :
        sign (eval₂RingHom x t p) = sign (eval₂RingHom y u p) := by
      let i : S := ⟨p,hp⟩
      have h₁ := congrFun hu.symm (i,true)
      have h₂ := congrFun hu.symm (i,false)
      simp only [pattern,f,if_true,Bool.false_eq_true,if_false,Polynomial.map_neg,
        Polynomial.eval_neg] at h₁ h₂
      change sign (p.eval₂ x t) = sign (p.eval₂ y u)
      rw [eval₂_eq_eval_map,eval₂_eq_eval_map]
      exact Field.sign_pair h₁ h₂
    have hh (x : A →+* ℝ) (hx : Fixes ι x) (t : ℝ) : Fixes (C.comp ι) (eval₂RingHom x t) :=
      fun c => (eval₂_C _ _).trans (hx c)
    have hv := hS _ _ (hh x hx t) (hh y hy u) he
    dsimp only at hv
    rw [extend,extend,show eval₂RingHom x t X = t from eval₂_X _ _,
      show eval₂RingHom y u X = u from eval₂_X _ _] at hv
    exact ⟨u,hv.mp ht⟩
  exact ⟨T,fun x y hx hy e =>
    propext ⟨tr x y hx hy (hT x y e),tr y x hy hx (hT x y e).symm⟩⟩

lemma forall_real {R : (A →+* ℝ) → ℝ → Prop}
    (h : Test (C.comp ι) (fun x => R (x.comp C) (x X))) :
    Test ι (fun x => ∀ t, R x t) :=
  (real (R := fun x t => ¬ R x t) h.neg).neg.congr fun _ _ => by simp

lemma block_fin {n : ℕ} {R : (A →+* ℝ) → (Fin n → ℝ) → Prop}
    (h : ∀ {B : Type} [CommRing B] (u : A →+* B) (v : Fin n → B),
      Test (u.comp ι) (fun x => R (x.comp u) (fun i => x (v i)))) :
    Test ι (fun x => ∃ y, R x y) := by
  induction n generalizing A with
  | zero =>
    have he := h (RingHom.id A) 0
    exact he.congr fun x _ => ⟨fun hx => ⟨_,hx⟩,fun ⟨y,hy⟩ =>
      (Subsingleton.elim y (fun i => x ((0 : Fin 0 → A) i))) ▸ hy⟩
  | succ n ih =>
    let Q (x : A[X] →+* ℝ) (z : Fin n → ℝ) :=
      R (x.comp C) (Fin.cons (α := fun _ => ℝ) (x X) z)
    have he : Test (C.comp ι) (fun x => ∃ z, Q x z) := by
      apply ih
      intro B _ u v
      apply (h (u.comp C) (Fin.cons (α := fun _ => B) (u X) v)).congr
      intro x _
      have e : (fun i => x (Fin.cons (α := fun _ => B) (u X) v i)) =
          Fin.cons (α := fun _ => ℝ) (x (u X)) (fun i => x (v i)) := by
        funext i
        cases i using Fin.cases <;> rfl
      rw [e]
      rfl
    apply (real (R := fun x t => ∃ z : Fin n → ℝ, R x (Fin.cons (α := fun _ => ℝ) t z)) he).congr
    exact fun x _ => ⟨fun ⟨t,z,hz⟩ => ⟨_,hz⟩,fun ⟨y,hy⟩ => ⟨y 0,Fin.tail y,by simpa using hy⟩⟩

lemma block {I : Type} [Fintype I] {R : (A →+* ℝ) → (I → ℝ) → Prop}
    (h : ∀ {B : Type} [CommRing B] (u : A →+* B) (v : I → B),
      Test (u.comp ι) (fun x => R (x.comp u) (fun i => x (v i)))) :
    Test ι (fun x => ∃ y, R x y) := by
  let e := Fintype.equivFin I
  have he := block_fin (ι := ι) (R := fun x z => R x (z ∘ e))
    (fun u v => h u (v ∘ e))
  exact he.congr fun x _ => ⟨fun ⟨z,hz⟩ => ⟨_,hz⟩,fun ⟨y,hy⟩ =>
    ⟨y ∘ e.symm,by simpa [Function.comp_def] using hy⟩⟩

end Separation.Ground
