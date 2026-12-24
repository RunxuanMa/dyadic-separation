import Separation.Elimination
import Mathlib.Topology.Baire.CompleteMetrizable

/-! # Definable subsets of the line and discontinuities of definable functions -/
noncomputable section
namespace Separation.Field
open Real Filter Set Topology Signs
open scoped Classical

lemma univariate {f : ℝ → ℝ} (hf : Term ℝ f) :
    ∃ p : Polynomial ℝ, ∀ x, p.eval x = f x := by
  obtain ⟨p,hp⟩ := splitTerm (hf.pre (snd (X := ℝ) (Y := ℝ)))
  exact ⟨_,hp 0⟩

lemma fixed_sign {f : ℝ → ℝ} (hf : Term ℝ f) :
    ∀ᶠ x in cofinite, ∀ᶠ y in 𝓝 x, sign (f y) = sign (f x) := by
  obtain ⟨p,hp⟩ := univariate hf
  simp_rw [← hp]
  by_cases hz : p = 0
  · simp [hz]
  have hh : ∀ᶠ x in cofinite, ¬p.IsRoot x := (Polynomial.finite_setOf_isRoot hz).compl_mem_cofinite
  filter_upwards [hh] with x hx
  have hc := (p.hasDerivAt x).continuousAt
  rcases lt_or_gt_of_ne (show p.eval x ≠ 0 from hx) with hn|hn
  · exact (hc.eventually (gt_mem_nhds hn)).mono fun _ h =>
      (sign_of_neg h).trans (sign_of_neg hn).symm
  exact (hc.eventually (lt_mem_nhds hn)).mono fun _ h =>
    (sign_of_pos h).trans (sign_of_pos hn).symm

/-- The exceptional points form a finite partition boundary. On each complementary
interval the predicate is locally constant, and hence constant. -/
theorem Formula.partition {P : ℝ → Prop} (h : Formula P) :
    ∀ᶠ x in cofinite, ∀ᶠ y in 𝓝 x, P y = P x := by
  obtain ⟨S,hS⟩ := eliminate h
  have e : ∀ᶠ x in cofinite, ∀ i : S, ∀ᶠ y in 𝓝 x,
      sign (atPoint y i.val) = sign (atPoint x i.val) :=
    eventually_all.mpr fun i => fixed_sign (f := i.val.val) i.val.property
  exact e.mono fun x hx => (eventually_all.mpr hx).mono
    fun y hy => hS y x (fun i hi => hy ⟨i,hi⟩)

lemma cofinite_dense {S : Set ℝ} (h : S ∈ cofinite) : Dense S := by
  intro x
  have h' := (nhdsWithin_le_nhds (s := Ioi x) (a := x))
  have hn : 𝓝[>] x ≤ cofinite := nhdsWithin_mono x
    (show Ioi x ⊆ {x}ᶜ from fun y hy => ne_of_gt hy) |>.trans (nhdsNE_le_cofinite x)
  exact mem_closure_iff.mpr fun U ho hx => by
    obtain ⟨y,hy,hs⟩ := (Eventually.and (p := fun y => y ∈ U) (h' (ho.mem_nhds hx))
      (hn h : ∀ᶠ y in 𝓝[>] x, y ∈ S)).exists
    exact ⟨y,hy,hs⟩

lemma Formula.of_dense {P : ℝ → Prop} (h : Formula P) (hd : Dense {x | P x}) :
    ∀ᶠ x in cofinite, P x := by
  filter_upwards [h.partition] with x hx
  obtain ⟨U,hU,ho,he⟩ := eventually_nhds_iff.mp hx
  obtain ⟨y,hy,hu⟩ := hd.exists_mem_open ho ⟨x,he⟩
  exact (hU y hu).mp hy

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def Graph (f : E → F) := Formula (fun z : E × F => f z.1 = z.2)

lemma Graph.along [FiniteDimensional ℝ F] {f : E → F} (h : Graph f)
    {P : E → F → Prop} (hp : Formula (fun z : E × F => P z.1 z.2)) :
    Formula (fun x => P x (f x)) := by
  apply (Formula.proj (P := fun x y => f x = y ∧ P x y) (Formula.conj h hp)).congr
  intro x
  simp

variable {f : ℝ → ℝ}

lemma Graph.test (h : Graph f) (x : E →L[ℝ] ℝ) {P : E → ℝ → Prop}
    (hp : Formula (fun z : E × ℝ => P z.1 z.2)) : Formula (fun t => P t (f (x t))) :=
  Graph.along (f := f ∘ x) (Formula.pull h ((x.comp fst).prod snd)) hp

lemma Graph.dense_continuity (h : Graph f) : Dense {x | ContinuousAt f x} := by
  let U (q : ℚ) := {x | (∀ᶠ y in 𝓝 x, ((q:ℝ) < f y) = (q < f x)) ∧
                        (∀ᶠ y in 𝓝 x, (f y < (q:ℝ)) = (f x < q))}
  have hu (q : ℚ) : U q ∈ cofinite := by
    have l := h.along (P := fun _ v => (q:ℝ) < v) (.lt (.const _) (.lin (snd (X := ℝ) (Y := ℝ))))
    have r := h.along (P := fun _ v => v < (q:ℝ)) (.lt (.lin (snd (X := ℝ) (Y := ℝ))) (.const _))
    exact l.partition.and r.partition
  have hd : Dense (⋂ q, U q) := dense_iInter_of_isOpen
    (fun q => isClosed_compl_iff.mp (show (U q)ᶜ.Finite from hu q).isClosed)
    (fun q => cofinite_dense (hu q))
  apply hd.mono
  intro x hx
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨q,hq,he⟩ := exists_rat_btwn ha
    exact (mem_iInter.mp hx q).1.mono fun _ e => hq.trans (e.mpr he)
  intro a ha
  obtain ⟨q,hq,he⟩ := exists_rat_btwn ha
  exact (mem_iInter.mp hx q).2.mono fun _ e => (e.mpr hq).trans he


lemma stable_test {P : ℝ → ℝ → Prop} (h : Formula (fun z : ℝ × ℝ => P z.1 z.2)) :
    Formula (fun x => ∀ q, P x q → ∀ᶠ y in 𝓝 x, P y q) := by
  have e : Formula (fun x => ∀ q, P x q → ∃ d : ℝ, 0 < d ∧ ∀ y : ℝ,
      (y-x)^2 < d^2 → P y q) := by
    apply Formula.all
    apply Formula.imp h
    apply Formula.proj
    apply Formula.conj
    · exact Formula.lt (.const 0) (.lin (snd (X := ℝ × ℝ) (Y := ℝ)))
    apply Formula.all
    let a := fst (X := (ℝ × ℝ) × ℝ) (Y := ℝ)
    let b := fst (X := ℝ × ℝ) (Y := ℝ)
    let x := ((fst (X := ℝ) (Y := ℝ)).comp b).comp a
    let q := ((snd (X := ℝ) (Y := ℝ)).comp b).comp a
    let d := (snd (X := ℝ × ℝ) (Y := ℝ)).comp a
    let y := snd (X := (ℝ × ℝ) × ℝ) (Y := ℝ)
    exact (Formula.lt (Term.sq (.lin (y-x))) (Term.sq (.lin d))).imp (h.pull (y.prod q))
  apply e.congr
  intro x
  apply forall_congr'
  intro q
  apply forall_congr'
  intro _
  rw [Metric.eventually_nhds_iff]
  apply exists_congr
  intro d
  apply and_congr_right
  intro hd
  change (∀ y, _ → _) ↔ ∀ y, _ → _
  apply forall_congr'
  intro y
  rw [Real.dist_eq,← sq_lt_sq₀ (abs_nonneg _) hd.le,sq_abs]

theorem Graph.continuity (h : Graph f) : ∀ᶠ x in cofinite, ContinuousAt f x := by
  have l := h.test (fst (X := ℝ) (Y := ℝ)) (P := fun z v => z.2 < v)
    (Formula.lt (.lin ((snd (X := ℝ) (Y := ℝ)).comp (fst (X := ℝ × ℝ) (Y := ℝ)))) (.lin (snd (X := ℝ × ℝ) (Y := ℝ))))
  have r := h.test (fst (X := ℝ) (Y := ℝ)) (P := fun z v => v < z.2)
    (Formula.lt (.lin (snd (X := ℝ × ℝ) (Y := ℝ))) (.lin ((snd (X := ℝ) (Y := ℝ)).comp (fst (X := ℝ × ℝ) (Y := ℝ)))))
  have hc := (stable_test (P := fun x q => q < f x) l).conj
    (stable_test (P := fun x q => f x < q) r)
  exact (hc.congr (Q := fun x => ContinuousAt f x) (fun _ => tendsto_order.symm)).of_dense
    h.dense_continuity

lemma Graph.linear [FiniteDimensional ℝ E] {f : ℝ → E} (h : Graph f)
    (L : E →L[ℝ] ℝ) : Graph (L ∘ f) := by
  let a := fst (X := ℝ × ℝ) (Y := E)
  let y := snd (X := ℝ × ℝ) (Y := E)
  let b := fst (X := ℝ) (Y := ℝ)
  let c := snd (X := ℝ) (Y := ℝ)
  have e : Formula (fun z : ℝ × ℝ => ∃ v, f z.1 = v ∧ L v = z.2) :=
    Formula.proj (P := fun (z : ℝ × ℝ) v => f z.1 = v ∧ L v = z.2)
      ((Formula.pull h ((b.comp a).prod y)).conj (Formula.eq (.lin (L.comp y)) (.lin (c.comp a))))
  exact e.congr (fun z => by simp)

theorem Graph.continuity_block [FiniteDimensional ℝ E] {f : ℝ → E} (h : Graph f) :
    ∀ᶠ x in cofinite, ContinuousAt f x := by
  let b := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  have h' : ∀ᶠ x in cofinite, ∀ i, ContinuousAt (fun t => b (f t) i) x := by
    exact eventually_all.mpr fun i => (h.linear ((ContinuousLinearMap.proj i).comp
      b.toContinuousLinearMap)).continuity
  filter_upwards [h'] with x hx
  have he : ContinuousAt (fun t => b (f t)) x := continuousAt_pi.mpr hx
  simpa [Function.comp_def] using (b.symm.continuous.continuousAt.comp he)

end Separation.Field
