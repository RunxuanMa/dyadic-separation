import Jammed.GeneralEdges
import Jammed.GeneralTopology

/-! # Minimizing the active pair list in an open neighborhood

Only the number of active ordered pairs is minimized. The walls enter the
motion test throughout, without being counted in the integer objective.
-/

noncomputable section
namespace Jammed
open Finset Filter Topology
open scoped Classical

variable {I A : Type*} [Fintype A] [Fintype I] {W q : ℝ} {x y : I → A → ℝ}

/-- Ordered contacts, so that no ordering on the label type is needed. -/
def contacts (q : ℝ) (x : I → A → ℝ) : Finset (I × I) :=
  univ.filter fun e => e.1 ≠ e.2 ∧ DistSq x e.1 e.2 = q

@[simp] theorem mem_contacts (i j : I) :
    (i, j) ∈ contacts q x ↔ i ≠ j ∧ DistSq x i j = q := by
  simp [contacts]

theorem ActiveLE.contacts_subset (h : ActiveLE W q x W q y) :
    contacts q x ⊆ contacts q y := by
  rintro ⟨i,j⟩ he
  obtain ⟨hij, hq⟩ := (mem_contacts i j).mp he
  exact (mem_contacts i j).mpr ⟨hij, h.pair i j hij hq⟩

/-- At a minimum no contact can open under a straight motion. -/
theorem equalOnContacts_of_min {U : Set (I → A → ℝ)} (ho : IsOpen U)
    (hu : x ∈ U) (hx : Feasible W q x)
    (hmin : ∀ y ∈ U, Feasible W q y → (contacts q x).card ≤ (contacts q y).card) :
    EqualOnContacts W q x := by
  intro v hv i j hij he
  by_contra hne
  have ht := tendsto_step x v
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, hpos, hU, hf, hs⟩ := (hp.and ((ht.eventually (ho.eventually_mem hu)).and
    ((hv.eventually_feasible hx).and (ht.eventually (eventually_slack W q x))))).exists
  have heq := eq_of_subset_of_card_le (hs.activeLE hx).contacts_subset (hmin _ hU hf)
  have hmem : (i,j) ∈ contacts q (x + t • v) := heq.symm ▸ (mem_contacts i j).mpr ⟨hij, he⟩
  exact (hv.open_pair hij he hne hpos).ne' ((mem_contacts i j).mp hmem).2

/-- Any open neighborhood of a feasible packing contains a feasible packing
whose admissible velocities agree at both endpoints of every active pair. -/
theorem Feasible.exists_equalOnContacts (hx : Feasible W q x)
    {U : Set (I → A → ℝ)} (ho : IsOpen U) (hu : x ∈ U) :
    ∃ y ∈ U, Feasible W q y ∧ EqualOnContacts W q y := by
  let P (n : ℕ) := ∃ y ∈ U, Feasible W q y ∧ (contacts q y).card = n
  have he : ∃ n, P n := ⟨_, x, hu, hx, rfl⟩
  obtain ⟨y, hy, hf, hm⟩ := Nat.find_spec he
  refine ⟨y, hy, hf, equalOnContacts_of_min ho hy hf ?_⟩
  intro z hz hg
  rw [hm]
  exact Nat.find_min' he ⟨z, hz, hg, rfl⟩

end Jammed
