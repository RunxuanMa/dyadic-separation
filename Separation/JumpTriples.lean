import Separation.SquareGrowth

/-! # Detecting many failures of midpoint convexity from finitely many samples

The estimate concerns a designated set of breaks. A break can be a continuous
change of branch. No discontinuity is asserted by this argument.
-/
noncomputable section
namespace Separation.Square.JumpTriples
open Finset
open scoped Classical

variable {r : ℕ} {f F : ℝ → ℝ} {c : Fin r → ℝ} {D : Set ℝ} {w κ ε : ℝ}

/-- Three error bounds transfer a sufficiently strict concave midpoint inequality. -/
lemma midpoint_failure {a : ℝ} (hgap : 4*ε < κ*w^2)
    (hleft : |f (a-w) - F (a-w)| ≤ ε)
    (hmid : |f a - F a| ≤ ε)
    (hright : |f (a+w) - F (a+w)| ≤ ε)
    (hcurv : F (a-w) + F (a+w) ≤ 2*F a - κ*w^2) :
    f (a-w) + f (a+w) < 2*f a := by
  linarith only [hgap,hcurv,(abs_le.mp hleft).2,(abs_le.mp hmid).1,(abs_le.mp hright).2]

/-- It suffices to know the interval rule on the sampled triples. The open
intervals can share endpoints. All selected points are distinct. -/
theorem many_breaks_on (hgap : 4*ε < κ*w^2)
    (hsep : Pairwise (fun i j => Disjoint (Set.Ioo (c i-w) (c i+w)) (Set.Ioo (c j-w) (c j+w))))
    (hleft : ∀ i, |f (c i-w) - F (c i-w)| ≤ ε)
    (hmid : ∀ i, |f (c i) - F (c i)| ≤ ε)
    (hright : ∀ i, |f (c i+w) - F (c i+w)| ≤ ε)
    (hcurv : ∀ i, F (c i-w) + F (c i+w) ≤ 2*F (c i) - κ*w^2)
    (hrule : ∀ i, Disjoint (Set.Ioo (c i-w) (c i+w)) D →
      2*f (c i) ≤ f (c i-w) + f (c i+w)) :
    ∃ s : Finset ℝ, (↑s : Set ℝ) ⊆ D ∧ s.card = r ∧
      (∀ i, ∃! x, x ∈ s ∧ x ∈ Set.Ioo (c i-w) (c i+w)) ∧
      ∃ p : Fin r → ℝ, Function.Injective p ∧ s = univ.image p ∧
        ∀ i, p i ∈ Set.Ioo (c i-w) (c i+w) := by
  have hpt (i : Fin r) : ∃ x, x ∈ Set.Ioo (c i-w) (c i+w) ∧ x ∈ D := by
    by_contra! hn
    have hd := Set.disjoint_left.mpr (fun x hx hx' => hn x hx hx')
    exact (midpoint_failure hgap (hleft i) (hmid i) (hright i) (hcurv i)).not_ge (hrule i hd)
  choose p hp hD using hpt
  have huniq (i j : Fin r) (hj : p j ∈ Set.Ioo (c i-w) (c i+w)) : i = j := by
    by_contra h
    exact Set.disjoint_left.mp (hsep h) hj (hp j)
  have hinj : Function.Injective p := by
    intro i j he
    exact huniq i j (by rw [← he];exact hp i)
  refine ⟨univ.image p,?_,?_,?_,p,hinj,rfl,hp⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact hD i
  · rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin]
  intro i
  refine ⟨p i,⟨mem_image_of_mem _ (mem_univ _),hp i⟩,?_⟩
  rintro x ⟨hx,hi⟩
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  exact congrArg p (huniq i j hi).symm

/-- A uniform test with midpoint convexity on intervals whose interiors avoid D. -/
theorem many_breaks (hw : 0 < w) (hgap : 4*ε < κ*w^2)
    (hsep : Pairwise (fun i j => Disjoint (Set.Ioo (c i-w) (c i+w)) (Set.Ioo (c j-w) (c j+w))))
    (hleft : ∀ i, |f (c i-w) - F (c i-w)| ≤ ε)
    (hmid : ∀ i, |f (c i) - F (c i)| ≤ ε)
    (hright : ∀ i, |f (c i+w) - F (c i+w)| ≤ ε)
    (hcurv : ∀ i, F (c i-w) + F (c i+w) ≤ 2*F (c i) - κ*w^2)
    (hrule : ∀ a b : ℝ, a < b → Disjoint (Set.Ioo a b) D →
      2*f ((a+b)/2) ≤ f a + f b) :
    ∃ s : Finset ℝ, (↑s : Set ℝ) ⊆ D ∧ s.card = r ∧
      (∀ i, ∃! x, x ∈ s ∧ x ∈ Set.Ioo (c i-w) (c i+w)) ∧
      ∃ p : Fin r → ℝ, Function.Injective p ∧ s = univ.image p ∧
        ∀ i, p i ∈ Set.Ioo (c i-w) (c i+w) := by
  apply many_breaks_on hgap hsep hleft hmid hright hcurv
  intro i hd
  have h := hrule (c i-w) (c i+w) (by linarith) hd
  rwa [show (c i-w + (c i+w))/2 = c i by ring] at h

end Separation.Square.JumpTriples
