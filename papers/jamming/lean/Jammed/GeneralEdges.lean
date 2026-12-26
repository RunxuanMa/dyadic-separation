import Jammed.GeneralContacts
import Mathlib.Data.Finset.Max

/-! # From equal velocities on contacts to a rigid subfamily

This is the extreme-point step in the rigid-subpacking argument. The
maximization takes place within one class of equal velocities. Isolated
labels are excluded so that the maximizer has a neighbour.
-/

noncomputable section
namespace Jammed
open Finset
open scoped Classical

variable {I A : Type*} [Fintype A] {W q : ℝ} {x y v : I → A → ℝ}

/-- Every motion gives equal velocities to the ends of each tight pair. -/
def EqualOnContacts (W q : ℝ) (x : I → A → ℝ) : Prop :=
  ∀ v, Motion W q x v → ∀ i j, i ≠ j → DistSq x i j = q → v i = v j

/-- An endpoint of at least one tight pair. -/
def Incident (q : ℝ) (x : I → A → ℝ) (i : I) : Prop :=
  ∃ j, i ≠ j ∧ DistSq x i j = q

/-- Restriction to a subset of labels preserves the spacing conditions. -/
theorem Feasible.restrict (h : Feasible W q x) (S : Finset I) :
    Feasible W q (fun i : S => x i) :=
  ⟨fun i => h.box i, fun i j hij => h.sep i j (fun he => hij (Subtype.ext he))⟩

/-- Restriction also preserves containment of the labelled active lists. -/
theorem ActiveLE.restrict {U p : ℝ} (h : ActiveLE W q x U p y) (S : Finset I) :
    ActiveLE W q (fun i : S => x i) U p (fun i : S => y i) :=
  ⟨fun i => h.lo i, fun i => h.hi i, fun i j hij =>
    h.pair i j (fun he => hij (Subtype.ext he))⟩


/-- A moving endpoint would allow us to move just an extreme endpoint,
giving two different velocities on a contact. -/
theorem EqualOnContacts.zero [Finite I] (h : EqualOnContacts W q x) (hv : Motion W q x v)
    {i : I} (hi : Incident q x i) : v i = 0 := by
  letI := Fintype.ofFinite I
  let S := univ.filter fun k => v k = v i ∧ Incident q x k
  have hs : S.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, rfl, hi⟩⟩
  obtain ⟨k, hk, hmax⟩ := S.exists_max_image (fun l => ∑ a, x l a * v i a) hs
  obtain ⟨hk', j, hkj, he⟩ := (mem_filter.mp hk).2
  let u (l : I) := if l = k then v i else 0
  have hr (l : I) (hkl : k ≠ l) (hd : DistSq x k l = q) : 0 ≤ PairRate x u k l := by
    have hl : v l = v i := (h v hv k l hkl hd).symm.trans hk'
    have hmem : l ∈ S := mem_filter.mpr
      ⟨mem_univ _, hl, k, hkl.symm, (distSq_swap x l k).trans hd⟩
    simp only [PairRate, u, if_pos rfl, if_neg hkl.symm, Pi.zero_apply, sub_zero,
      sub_mul, sum_sub_distrib]
    exact sub_nonneg.mpr (hmax l hmem)
  have hu : Motion W q x u := by
    constructor
    · intro l a ha
      by_cases hl : l = k
      · subst l
        simpa only [u, if_pos rfl, ← hk'] using hv.lo k a ha
      · simp [u, hl]
    · intro l a ha
      by_cases hl : l = k
      · subst l
        simpa only [u, if_pos rfl, ← hk'] using hv.hi k a ha
      · simp [u, hl]
    · intro a b hab hd
      by_cases ha : a = k
      · subst a
        exact hr b hab hd
      by_cases hb : b = k
      · subst b
        rw [pairRate_swap]
        exact hr a hab.symm ((distSq_swap x k a).trans hd)
      simp [PairRate, u, ha, hb]
  simpa [u, hkj.symm] using h u hu k j hkj he

variable [Fintype I]

/-- The subfamily induced by all pair-contact endpoints. -/
def endpoints (q : ℝ) (x : I → A → ℝ) : Finset I := univ.filter (Incident q x)

@[simp] theorem mem_endpoints (i : I) : i ∈ endpoints q x ↔ Incident q x i := by
  simp [endpoints]


/-- Extending by zero off the endpoints preserves all constraints. -/
theorem EqualOnContacts.rigid_endpoints (h : EqualOnContacts W q x) :
    Rigid W q (fun i : endpoints q x => x i) := by
  intro w hw
  let u (k : I) := if hk : k ∈ endpoints q x then w ⟨k, hk⟩ else 0
  have hu : Motion W q x u := by
    constructor
    · intro k a ha
      by_cases hk : k ∈ endpoints q x
      · rw [show u k = w ⟨k, hk⟩ from dif_pos hk]
        exact hw.lo ⟨k, hk⟩ a ha
      · simp only [u, dif_neg hk, Pi.zero_apply, le_refl]
    · intro k a ha
      by_cases hk : k ∈ endpoints q x
      · rw [show u k = w ⟨k, hk⟩ from dif_pos hk]
        exact hw.hi ⟨k, hk⟩ a ha
      · simp only [u, dif_neg hk, Pi.zero_apply, le_refl]
    · intro i j hij he
      have hi : i ∈ endpoints q x := (mem_endpoints i).mpr ⟨j, hij, he⟩
      have hj : j ∈ endpoints q x :=
        (mem_endpoints j).mpr ⟨i, hij.symm, (distSq_swap x j i).trans he⟩
      simp only [PairRate, u, dif_pos hi, dif_pos hj]
      exact hw.pair ⟨i, hi⟩ ⟨j, hj⟩ (fun e => hij (congrArg Subtype.val e)) he
  intro i a
  have hz := h.zero hu ((mem_endpoints _).mp i.property)
  rw [show u i = w i from dif_pos i.property] at hz
  exact congrFun hz a

end Jammed
