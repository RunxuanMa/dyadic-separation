import Separation.Generic
import Separation.Upper
import Separation.Arc

/-! # Exact order of common squared-distance gain
For Euclidean contacts A is twice the axial scalar product and D is the
difference of endpoint displacements. Only ker D ⊆ ker A is used here. -/
namespace Separation.Contact
variable {E F I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : I → E →L[ℝ] ℝ} {D : I → E →L[ℝ] F} {B : J → E →L[ℝ] ℝ}
variable {S : Finset I} {W : Finset J} {k : ℕ}

theorem Chain.witness (ch : Chain A D B S W k)
    (compat : ∀ i v, D i v = 0 → A i v = 0) : Arc.Witness A D B S W k := by
  induction ch with
  | @last S W h =>
    obtain ⟨v,hv,gen⟩ := simultaneous A B S W S A
    exact .stop v (fun i hi => lt_of_le_of_ne (hv.1 i hi)
      (fun e => h i hi (gen i hi e.symm))) hv.2
  | @next S W T U m forced pairs walls tail ih =>
    obtain ⟨v,hv,gen,genW⟩ := simultaneous_pairs A B S W D
    refine .step v ?_ ?_ ih
    · intro i hi
      by_cases h : D i v = 0
      · exact .inl ⟨(pairs i).mpr ⟨hi,gen i hi h⟩,compat i v h,h⟩
      exact .inr ⟨hv.1 i hi,.inr h⟩
    · intro j hj
      by_cases h : B j v = 0
      · exact .inl ⟨(walls j).mpr ⟨hj,genW j hj h⟩,h⟩
      exact .inr (lt_of_le_of_ne (hv.2 j hj) (Ne.symm h))

/-- The upper clause quantifies over every perturbation and every gain.
The lower clause works at every sufficiently small real radius. -/
def ExactOrder (A : I → E →L[ℝ] ℝ) (D : I → E →L[ℝ] F)
    (B : J → E →L[ℝ] ℝ) (S : Finset I) (W : Finset J) (k : ℕ) : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ z h, ‖z‖ ≤ 1 → 0 ≤ h →
    Feasible A D B S W z h → h ≤ C * ‖z‖^(2^k : ℕ)) ∧
  (∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
    ∃ z, ‖z‖ ≤ r ∧ Feasible A D B S W z (c*r^(2^k : ℕ)))

theorem Chain.exactOrder [FiniteDimensional ℝ F] (ch : Chain A D B S W k)
    (hs : S.Nonempty) (compat : ∀ i v, D i v = 0 → A i v = 0) :
    ExactOrder A D B S W k := by
  refine ⟨ch.upper hs,?_⟩
  obtain ⟨c,hc,δ,hδ,ho⟩ := (ch.witness compat).opens
  refine ⟨c,hc,δ,hδ,?_⟩
  intro r hr hd
  obtain ⟨z,hz,hp,hw⟩ := ho r hr hd
  exact ⟨z,hz,hp,hw⟩

end Separation.Contact
