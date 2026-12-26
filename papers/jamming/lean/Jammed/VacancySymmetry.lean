import Jammed.VacancyUnit
import Jammed.VacancyCount
import Jammed.PopulationSymmetry
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Powerset

/-! # Inequivalent centre sets after independent deletions

Coordinates are physical unit-cube coordinates. Unlabelled configurations
are finite sets. A signed permutation acts by permuting axes and optionally
reflecting each one across the middle hyperplane.
-/

noncomputable section
namespace Jammed.Vacancy
open Finset

variable {d m : ℕ}

abbrev Sym (d : ℕ) := Equiv.Perm (Fin d) × (Fin d → Bool)
abbrev Configuration (d : ℕ) := Finset (Fin d → ℝ)

private def reflect (b : Bool) (x : ℝ) := if b then 1 - x else x

def act (g : Sym d) (x : Fin d → ℝ) (i : Fin d) := reflect (g.2 i) (x (g.1 i))

def Equivalent (X Y : Configuration d) : Prop := ∃ g : Sym d, X.image (act g) = Y

private def compose (g h : Sym d) : Sym d :=
  (g.1.trans h.1, fun i => Bool.xor (g.2 i) (h.2 (g.1 i)))

private def inverse (g : Sym d) : Sym d :=
  (g.1.symm, fun i => g.2 (g.1.symm i))

private lemma act_comp (g h : Sym d) : act g ∘ act h = act (compose g h) := by
  funext x i
  simp only [Function.comp_apply, act, compose, Equiv.trans_apply]
  cases g.2 i <;> cases h.2 (g.1 i) <;> simp [reflect]

private lemma act_inv (g : Sym d) : act (inverse g) ∘ act g = id := by
  funext x i
  simp only [Function.comp_apply, act, inverse, Equiv.apply_symm_apply, id_eq]
  cases g.2 (g.1.symm i) <;> simp [reflect]

theorem equivalent_equivalence (d : ℕ) : Equivalence (Equivalent (d := d)) := by
  constructor
  · intro X
    exact ⟨(Equiv.refl _, fun _ => false), image_id'⟩
  · rintro X _ ⟨g, rfl⟩
    exact ⟨inverse g, by rw [image_image, act_inv, image_id]⟩
  · rintro X _ _ ⟨g,rfl⟩ ⟨h,rfl⟩
    exact ⟨compose h g, by rw [image_image, act_comp]⟩

def order (d : ℕ) := 2^d * d.factorial

theorem order_pos (d : ℕ) : 0 < order d :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.factorial_pos _)

theorem card_sym (d : ℕ) : Fintype.card (Sym d) = order d := by
  simp only [Sym, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, order]
  exact mul_comm _ _

def Distinct (S : Finset (Configuration d)) :=
  ∀ X ∈ S, ∀ Y ∈ S, Equivalent X Y → X = Y

theorem representatives (E : Finset (Configuration d)) :
    ∃ S : Finset (Configuration d), S ⊆ E ∧ Distinct S ∧ E.card ≤ order d * S.card := by
  let orbit (X : Configuration d) :=
    (univ : Finset (Sym d)).image fun g => X.image (act g)
  have hm (X Y) : Equivalent X Y ↔ Y ∈ orbit X := by simp [Equivalent, orbit]
  have hc (X) : (orbit X).card ≤ order d :=
    card_image_le.trans_eq ((card_univ : univ.card = Fintype.card (Sym d)).trans (card_sym d))
  obtain ⟨S, hs, hd, _, hh⟩ :=
    Population.extract (equivalent_equivalence d) orbit hm hc E
  exact ⟨S, hs, hd, hh⟩

/-- A full table and any set of independently optional sites give the
binomial count up to the order of the cube symmetry group. The set of
optional sites need not itself be invariant under that group. -/
theorem slots_count {I : Type} [DecidableEq I] {F T : Finset I} (hT : T ⊆ F)
    (P : I → Fin d → ℝ) (hi : Function.Injective P)
    (h : ∀ D ⊆ T, Jammed.Feasible m 2 (fun x : ↥(F \ D) => P x.val) ∧
      Jammed.Rigid m 2 (fun x : ↥(F \ D) => P x.val)) (k : ℕ) :
    ∃ S : Finset (Configuration d), Distinct S ∧
      (∀ X ∈ S, Realises (F.card - k) (radius m) X) ∧
      T.card.choose k ≤ order d * S.card := by
  let f (D : Finset I) := (F \ D).image (place m ∘ P)
  let E := (T.powersetCard k).image f
  have he : E.card = T.card.choose k := by
    unfold E
    rw [card_image_iff.mpr, card_powersetCard]
    intro D hD D' hD' he
    have h₁ := (mem_powersetCard.mp hD).1.trans hT
    have h₂ := (mem_powersetCard.mp hD').1.trans hT
    have he' := image_injective ((place_injective m).comp hi) he
    have hh := congrArg (fun Z => F \ Z) he'
    simpa only [sdiff_sdiff_eq_self h₁, sdiff_sdiff_eq_self h₂] using hh
  obtain ⟨S, hs, hD, hc⟩ := representatives E
  refine ⟨S,hD,?_,he.ge.trans hc⟩
  intro X hx
  obtain ⟨D, hD', rfl⟩ := mem_image.mp (hs hx)
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hD'
  obtain ⟨hf,hr⟩ := h D hsub
  exact realises_image hf hr (by rw [card_sdiff_of_subset (hsub.trans hT),hcard])

theorem independent_count {T : Finset (Point d)} (hd : 3 ≤ d) (hm : 1 ≤ m)
    (hT : Independent m T) (k : ℕ) :
    ∃ S : Finset (Configuration d), Distinct S ∧
      (∀ X ∈ S, Realises ((full d m).card - k) (radius m) X) ∧
      T.card.choose k ≤ order d * S.card := by
  let P (p : Point d) (i : Fin d) : ℝ := p i
  have hi : Function.Injective P := fun _ _ hh =>
    funext fun i => Int.cast_injective (congrFun hh i)
  exact slots_count hT.sub P hi
    (fun D h => ⟨feasible m D,rigid hd hm (Independent.mono h hT)⟩) k

end Jammed.Vacancy
