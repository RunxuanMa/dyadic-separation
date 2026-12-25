import Separation.TwelveFirst
import Separation.TwelveCost
import Separation.TwelveMiddle

/-!
# Exact evaluation at the first twelve-site chart

Pass from the ordered gradient to a sum of incident projections.
Quarter turns identify the four moving marks. At the bottom mark we
recover the eleven projections evaluated in TwelveFirst.
-/
noncomputable section
namespace Separation.Square.Twelve
open Finset Real Middle
open Readout (pt)
open scoped RealInnerProductSpace

/-- Group the ordered score gradient by the moving endpoint. -/
theorem coeff_by_site (X v : Sites) :
    coeff X v = ∑ i, ∑ j, pull (X i) (X j) (v i) := by
  let g (i j : Fin 12) := ⟪X i-X j,v i-v j⟫ / ‖X i-X j‖
  have hg (i j : Fin 12) :
      -g i j = pull (X i) (X j) (v i) + pull (X j) (X i) (v j) := by
    unfold g pull
    rw [inner_sub_right,← neg_sub (X i) (X j),inner_neg_left,norm_neg]
    ring
  rw [coeff_eq, off_sum g (by simp [g]), ← sum_neg_distrib]
  simp only [← sum_neg_distrib,hg,sum_add_distrib]
  conv_lhs => lhs; rhs; rw [sum_comm]
  ring

private def turn (p : Plane) : Plane := pt (1-p 1) (p 0)
private def linearTurn (p : Plane) : Plane := pt (-p 1) (p 0)

private lemma pull_coordinates (p q v : Plane) :
    pull p q v = ((q 0-p 0)*v 0+(q 1-p 1)*v 1) /
      Real.sqrt ((q 0-p 0)^2+(q 1-p 1)^2) := by
  rw [pull,← Real.sqrt_sq (norm_nonneg (q-p)),norm_eq]
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two,mul_comm]

private lemma turn_pull (p q v : Plane) :
    pull (turn p) (turn q) (linearTurn v) = pull p q v := by
  rw [pull_coordinates,pull_coordinates]
  simp [turn,linearTurn,pt]
  ring_nf

private def X : Sites := baseII (1/3)
private def V : Sites := velII (1/3)
private def nextSide : Fin 12 → Fin 12 := ![3,4,5,6,7,8,9,10,11,0,1,2]

private lemma turn_X (i : Fin 12) : X (i+3) = turn (X i) := by
  rw [show i+3 = nextSide i by fin_cases i <;> rfl]
  fin_cases i <;> norm_num [X,baseII,nextSide,turn,pt] <;> rfl

private lemma turn_V (i : Fin 12) : V (i+3) = linearTurn (V i) := by
  rw [show i+3 = nextSide i by fin_cases i <;> rfl]
  fin_cases i <;> ext k <;> fin_cases k <;> norm_num [V,velII,nextSide,linearTurn,pt] <;> rfl

private def incident (i : Fin 12) := ∑ j, pull (X i) (X j) (V i)

private lemma turn_incident (i : Fin 12) : incident i = incident (i+3) := by
  apply Fintype.sum_equiv (Equiv.addRight 3)
  intro j
  change pull (X i) (X j) (V i) = pull (X (i+3)) (X (j+3)) (V (i+3))
  rw [turn_X, turn_X, turn_V, turn_pull]

private def skipOne : Fin 11 → Fin 12 := ![0,2,3,4,5,6,7,8,9,10,11]

private lemma neighbour_X (j : Fin 11) :
    X ((1:Fin 12).succAbove j) = pt ((neighbours j).1/3) ((neighbours j).2/3) := by
  rw [show (1:Fin 12).succAbove j = skipOne j by fin_cases j <;> rfl]
  fin_cases j <;> norm_num [X,baseII,skipOne,neighbours,pt] <;> rfl

private lemma bottom_pull (p : ℝ × ℝ) :
    pull (pt (1/3) 0) (pt (p.1/3) (p.2/3)) (pt 0 1) = projection p := by
  rw [pull_coordinates]
  simp [pt,projection]
  rw [show (p.1/3-3⁻¹)^2+(p.2/3)^2 = (1/3:ℝ)^2*((1-p.1)^2+p.2^2) by ring,
    Real.sqrt_mul (by positivity),Real.sqrt_sq (by norm_num)]
  ring

private lemma bottom_incident : incident 1 = weight := by
  unfold incident
  rw [Fin.sum_univ_succAbove _ 1, ← projection_sum]
  have h : pull (X 1) (X 1) (V 1) = 0 := by simp [pull]
  rw [h,zero_add]
  apply sum_congr rfl
  intro j _
  have x : X 1 = pt (1/3) 0 := by norm_num [X,baseII]
  rw [x,neighbour_X]
  exact bottom_pull _

/-- No extremality or regularity assumptions are used in the evaluation. -/
theorem coeff_rowII :
    coeff (rowII (1/3)) (velII (1/3)) = firstCoefficient := by
  have e : rowII (1/3) = X := by
    simp only [rowII,lifted,YII,affine,rootII.1,Real.sqrt_zero,zero_smul,add_zero,X]
  rw [e,coeff_by_site]
  change ∑ i, incident i = firstCoefficient
  have hs : ∑ i, incident i = ∑ i ∈ ({1,4,7,10} : Finset (Fin 12)), incident i := by
    symm
    apply sum_subset (subset_univ _)
    intro i _ hi
    have hv : V i = 0 := by
      fin_cases i <;> first | rfl | exact False.elim (hi (by decide))
    simp [incident,hv,pull]
  have h4 : incident 4 = weight := (turn_incident 1).symm.trans bottom_incident
  have h7 : incident 7 = weight := (turn_incident 4).symm.trans h4
  have h10 : incident 10 = weight := (turn_incident 7).symm.trans h7
  rw [hs]
  rw [sum_insert (by decide),sum_insert (by decide), sum_insert (by decide),sum_singleton,
    bottom_incident,h4,h7,h10,firstCoefficient]
  ring

end Separation.Square.Twelve
