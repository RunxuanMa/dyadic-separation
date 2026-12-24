import Separation.SignSampling
import Separation.Field

/-! # Quantifier-free sets and projection over a single real variable

A predicate is semialgebraic if its truth value depends only on the signs of a
finite set of polynomial functions. This is the finite union of the realized
sign cells on which the predicate holds. -/
noncomputable section
namespace Separation.Field
open Real Signs
open scoped Classical
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def polys (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Subring (E → ℝ) where
  carrier := {f | Term E f}
  zero_mem' := Term.const 0
  one_mem' := Term.const 1
  add_mem' := fun h k => Term.add h k
  mul_mem' := fun h k => Term.mul h k
  neg_mem' := by
    intro f h
    change Term E (-f)
    simpa using (Term.const (-1) : Term E _).mul h

def atPoint (x : E) : polys E →+* ℝ :=
  (Pi.evalRingHom (fun _ : E => ℝ) x).comp (polys E).subtype

def Semialgebraic (P : E → Prop) : Prop :=
  ∃ S : Finset (polys E), ∀ x y, (∀ a ∈ S, sign (atPoint x a) = sign (atPoint y a)) →
    P x = P y

lemma Term.pre {f : E → ℝ} (h : Term E f) (u : F →L[ℝ] E) :
    Term F (fun x => f (u x)) := by
  induction h with
  | const => exact .const _
  | lin L => exact .lin (L.comp u)
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

lemma Semialgebraic.pre {P : E → Prop} (h : Semialgebraic P) (u : F →L[ℝ] E) :
    Semialgebraic (fun x => P (u x)) := by
  obtain ⟨S,hS⟩ := h
  let v (a : polys E) : polys F := ⟨fun x => a.val (u x),Term.pre a.property u⟩
  exact ⟨S.image v,fun x y he => hS _ _ fun a ha => he (v a) (Finset.mem_image_of_mem v ha)⟩

lemma splitTerm {f : E × ℝ → ℝ} (h : Term (E × ℝ) f) :
    ∃ p : Polynomial (polys E), ∀ x t, (p.map (atPoint x)).eval t = f (x,t) := by
  open Polynomial in
    induction h with
    | const c =>
      exact ⟨C ⟨fun _ => c,Term.const c⟩,fun _ _ => by rw [map_C,eval_C];rfl⟩
    | lin L =>
      let u := L.comp (ContinuousLinearMap.inl ℝ E ℝ)
      let a : polys E := ⟨u,Term.lin u⟩
      let b : polys E := ⟨fun _ => L (0,1),Term.const _⟩
      refine ⟨C a + C b * X,fun x t => ?_⟩
      rw [Polynomial.map_add,Polynomial.map_mul,map_C,map_C,map_X,eval_add,eval_mul,eval_C,
        eval_C,eval_X]
      change L (x,0) + L (0,1)*t = _
      rw [mul_comm,← smul_eq_mul,← map_smul,← map_add]
      simp
    | add _ _ h k =>
      obtain ⟨p,hp⟩ := h
      obtain ⟨q,hq⟩ := k
      exact ⟨p+q,fun x t => by rw [Polynomial.map_add,eval_add,hp,hq]⟩
    | mul _ _ h k =>
      obtain ⟨p,hp⟩ := h
      obtain ⟨q,hq⟩ := k
      exact ⟨p*q,fun x t => by rw [Polynomial.map_mul,eval_mul,hp,hq]⟩

lemma sign_pair {x y : ℝ} (a : (0 < x) = (0 < y)) (b : (0 < -x) = (0 < -y)) :
    sign x = sign y := by
  simp only [neg_pos] at b
  unfold Real.sign
  simp [a,b]

theorem project_real {P : E → ℝ → Prop}
    (h : Semialgebraic (fun z : E × ℝ => P z.1 z.2)) :
    Semialgebraic (fun x => ∃ t, P x t) := by
  obtain ⟨S,hS⟩ := h
  have hu (i : S) := splitTerm (E := E) (f := i.val.val) i.val.property
  choose p hp using hu
  let f : S × Bool → Polynomial (polys E) := fun i => if i.2 then p i.1 else -p i.1
  obtain ⟨T,hT⟩ := all_patterns f
  refine ⟨T,fun x y e => ?_⟩
  have tr (x y : E) (he : Set.range (pattern f (atPoint x)) = Set.range (pattern f (atPoint y)))
      (h : ∃ t, P x t) : ∃ t, P y t := by
    obtain ⟨t,ht⟩ := h
    obtain ⟨u,hu⟩ := (show pattern f (atPoint x) t ∈ Set.range (pattern f (atPoint y)) by
      rw [← he]; exact ⟨t,rfl⟩)
    refine ⟨u,(hS (y,u) (x,t) ?_).mpr ht⟩
    intro a ha
    let i : S := ⟨a,ha⟩
    have h1 := congrFun hu (i,true)
    have h2 := congrFun hu (i,false)
    simp only [pattern,f,if_true,Bool.false_eq_true,if_false,Polynomial.map_neg,
      Polynomial.eval_neg,hp] at h1 h2
    exact sign_pair h1 h2
  have he := hT (atPoint x) (atPoint y) e
  exact propext ⟨tr x y he,tr y x he.symm⟩

end Separation.Field
