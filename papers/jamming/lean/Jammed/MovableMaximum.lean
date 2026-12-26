import Jammed.MovableSpace

/-! # Weak but non-strict physical maxima
-/

noncomputable section
namespace Jammed.Plane.Movable
open Finset Filter Jammed.Population

variable {n t : ℕ} {X Y : Finset Pt} {z y : Fin t → Pt} {ρ : ℝ}

/-- A weak radius maximum extends across a feasible superset at the same
radius. Here the inclusion is the literal inclusion of physical points. -/
theorem local_of_subset (h : Physical.LocalMaximum ρ (tuple X)) (hX : X ⊆ Y) :
    Physical.LocalMaximum ρ (tuple Y) := by
  let ι : X → Y := fun i => ⟨i.val,hX i.property⟩
  have hi : Function.Injective ι := fun _ _ he => Subtype.ext (congrArg (fun p : Y => p.val) he)
  have hc : Continuous (fun f : Y → Bool → ℝ => fun i : X => f (ι i)) := by fun_prop
  have hnear := (hc.tendsto (tuple Y)).eventually
    (show Physical.LocalMaximum ρ (fun i : X => tuple Y (ι i)) from h)
  filter_upwards [hnear] with f hf s hs hp
  exact hf s hs ⟨fun i a => hp.walls (ι i) a,
    fun i j hij => hp.pairs (ι i) (ι j) (hi.ne hij)⟩

/-- A disk with no neighbours could move in at least one of the two
horizontal directions. The exclusion of radius one half is essential. -/
theorem neighbour (hp : Physical.Packing ρ (tuple X)) (hs : Physical.StrictMaximum ρ (tuple X))
    (hu : ρ < 1/2) (x : Pt) (hx : x ∈ X) :
    ∃ q ∈ X, dist2 x q = (2*ρ)^2 := by
  by_contra! hn
  let i : X := ⟨x,hx⟩
  let u : ℝ := if x.1 = ρ then 1 else -1
  let v : X → Bool → ℝ := fun j a => if j = i ∧ a = false then u else 0
  have hv : Motion (1-2*ρ) ((2*ρ)^2) (Physical.center ρ (tuple X)) v := by
    constructor
    · intro j a he
      by_cases h : j = i ∧ a = false
      · obtain ⟨hj,ha⟩ := h
        subst j
        subst a
        change x.1 - ρ = 0 at he
        simp [v,u,sub_eq_zero.mp he]
      · simp [v,h]
    · intro j a he
      by_cases h : j = i ∧ a = false
      · obtain ⟨hj,ha⟩ := h
        subst j
        subst a
        change x.1 - ρ = 1-2*ρ at he
        have hne : x.1 ≠ ρ := by linarith
        simp [v,u,hne]
      · simp [v,h]
    · intro j k _ he
      rw [Physical.center_dist,dist_tuple] at he
      have hj : j ≠ i := by
        intro h
        subst j
        exact hn _ k.property he
      have hk : k ≠ i := by
        intro h
        subst k
        exact hn _ j.property ((dist_comm _ _).trans he)
      simp [PairRate,v,hj,hk]
  have hz := hs.isolated.rigid (Physical.packing_iff.mp hp) v hv i false
  by_cases h : x.1 = ρ <;> simp [v,u,h] at hz

theorem Clear.no_neighbour (h : Clear ρ X y) (hr : 0 < ρ) (i : Fin t) (x : Pt)
    (hx : x ∈ joined X y) : dist2 (y i) x ≠ (2*ρ)^2 := by
  rcases mem_joined.mp hx with hx|⟨j,rfl⟩
  · exact (h.core i x hx).ne'
  · by_cases hij : i = j
    · subst j
      have hp : 0 < (2*ρ)^2 := by positivity
      simpa [dist2] using hp.ne
    · exact (h.apart i j hij).ne'

theorem Clear.not_strict (h : Clear ρ X y) (hr : 0 < ρ) (hu : ρ < 1/2)
    (ht : 0 < t) (hp : Physical.Packing ρ (tuple (joined X y))) :
    ¬ Physical.StrictMaximum ρ (tuple (joined X y)) := by
  intro hs
  let i : Fin t := ⟨0,ht⟩
  obtain ⟨q,hq,he⟩ := neighbour hp hs hu (y i) (mem_joined.mpr (.inr ⟨i,rfl⟩))
  exact h.no_neighbour hr i q hq he

/-- The core is jammed and has the same radius as the total packing.
Every choice in the full product of the open disks gives an unlabelled
set of exactly n distinct points with the asserted local maximality. -/
structure Family (n : ℕ) (ρ : ℝ) (X : Finset Pt) (z : Fin t → Pt) : Prop where
  count : X.card + t = n
  core : Jam X.card ρ X
  choices : ∀ y : Fin t → Pt, Within ρ z y →
    Clear ρ X y ∧ (joined X y).card = n ∧ Physical.Packing ρ (tuple (joined X y)) ∧
      Physical.LocalMaximum ρ (tuple (joined X y)) ∧
      ¬ Physical.StrictMaximum ρ (tuple (joined X y))

theorem Reserve.family (hz : Reserve ρ X z) (hr : 0 < ρ) (hu : ρ < 1/2)
    (ht : 0 < t) (hj : Jam X.card ρ X) (hc : X.card + t = n) : Family n ρ X z := by
  refine ⟨hc,hj,?_⟩
  intro y hy
  have h := hz.clear hr hy
  have hp := h.packing hj.2.1
  exact ⟨h,h.card.trans hc,hp,local_of_subset hj.2.2.1.localMaximum subset_union_left,
    h.not_strict hr hu ht hp⟩

end Jammed.Plane.Movable
