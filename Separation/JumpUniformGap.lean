import Separation.JumpUniformOrbit
import Separation.JumpWeights

/-! # Low-potential cells with a uniform positive capacity

Select a small square on the positive side of the center and compare its
potential with every site outside radius 1/1000. No divisibility condition
on the grid size is imposed.
-/
noncomputable section
namespace Separation.Square.JumpWeights
open JumpEnergy Finset

def denseStart : ℝ := 1 - 1/8000000000000000000

theorem denseStart_nonneg : 0 ≤ denseStart := by norm_num [denseStart]
theorem denseStart_lt : denseStart < 1 := by norm_num [denseStart]

variable {m : ℕ}

private abbrev width (m : ℕ) := m/1000000000

private def near (m : ℕ) (i : Cell (width m)) : Cell m :=
  fun a => ⟨m/2 + (i a).val,by have := (i a).isLt; unfold width at this; omega⟩

private lemma near_injective (m : ℕ) : Function.Injective (near m) := by
  intro i j he
  funext a
  apply Fin.ext
  exact Nat.add_left_cancel (congrArg Fin.val (congrFun he a))

private lemma near_distance (m : ℕ) (i : Cell (width m)) :
    ‖grid m (near m i)-center‖ ≤ 2/1000000000 := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (near m i 0).isLt
  have h (a : Fin 2) : ((grid m (near m i)-center) a)^2 ≤ ((1:ℝ)/1000000000)^2 := by
    have hlo : m ≤ 2*(near m i a).val+1 := by
      change m ≤ 2*(m/2 + (i a).val)+1
      omega
    have hhi : 1000000000*(2*(near m i a).val+1) ≤ 1000000000*m+2*m := by
      change 1000000000*(2*(m/2 + (i a).val)+1) ≤ 1000000000*m+2*m
      have hh := (i a).isLt
      unfold width at hh
      omega
    have hlo' : (m:ℝ) ≤ 2*((near m i a).val:ℝ)+1 := by exact_mod_cast hlo
    have hhi' : 1000000000*(2*((near m i a).val:ℝ)+1) ≤ 1000000000*(m:ℝ)+2*m := by
      exact_mod_cast hhi
    change ((((near m i a).val:ℝ)+1/2)/m-1/2)^2 ≤ _
    apply sq_le_sq'
    · rw [le_sub_iff_add_le,le_div_iff₀ hm]
      linarith only [hlo',hm]
    rw [sub_le_iff_le_add,div_le_iff₀ hm]
    linarith only [hhi']
  nlinarith only [norm_eq (grid m (near m i)-center),h 0,h 1]

private lemma near_mass (hm : 1000000000 ≤ m) :
    1-denseStart < ∑ i ∈ univ.image (near m), prob (Cell m) i := by
  simp only [prob,sum_const,nsmul_eq_mul,card_image_of_injective _ (near_injective m),
    card_univ,card_cell,Nat.cast_pow]
  have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hw : (m:ℝ) ≤ 2000000000*(width m:ℝ) := by
    exact_mod_cast (by unfold width; omega : m ≤ 2000000000 * width m)
  rw [← div_eq_mul_inv,lt_div_iff₀ (by positivity : 0 < (m:ℝ)^2)]
  unfold denseStart
  linarith only [pow_le_pow_left₀ hp.le hw 2,sq_pos_of_pos hp]

/-- A fixed gap and a fixed amount of low-potential capacity for all grid
sizes above the stated threshold, including grids with even side length. -/
theorem full_gap (hm : 1000000000 ≤ m) (hc : 1/3 ≤ centerMean m) :
    ∃ A : Finset (Cell m), 1-denseStart < ∑ i ∈ A, prob (Cell m) i ∧
      ∀ i, 1/1000 < ‖grid m i-center‖ → ∀ j ∈ A,
        potential (grid m) (prob (Cell m)) j + 2*(1-denseStart) ≤
          potential (grid m) (prob (Cell m)) i := by
  refine ⟨_,near_mass hm,?_⟩
  intro i hi j hj
  obtain ⟨k,_,rfl⟩ := mem_image.mp hj
  have hi' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/1000) hi.le 2
  unfold denseStart
  linarith only [potential_upper m (near m k),near_distance m k,potential_lower m hc i,hi']

/-- Only the two scalar full-grid energy estimates remain as inputs. -/
theorem grid_inputs {D U : ℝ} (hm : 1000000000 ≤ m) (hc : 1/3 ≤ centerMean m)
    (hD : energy (grid m) (prob (Cell m)) ≤ D) (hU : U ≤ centerMean m) :
    let f := optimum (grid m) (prob (Cell m))
    ConcaveOn ℝ (Set.Ioc denseStart 1) (fun a => f a - 2*(1/1000)*a^2) ∧ f 1 ≤ D ∧
      ∀ a ∈ Set.Ioo denseStart 1, f a ≤ f 1 - 2*U*(1-a) + 2*(1/1000)*(1-a)^2 := by
  obtain ⟨A,hA,hgap⟩ := full_gap hm hc
  exact dense_inputs (prob_nonneg _) (sum_prob (by omega)) grid_inside denseStart_nonneg
    (by norm_num : (0:ℝ) ≤ 1/1000) hA hgap hD (fun i => hU.trans (center_min _ i))

end Separation.Square.JumpWeights
