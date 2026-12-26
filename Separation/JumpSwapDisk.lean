import Separation.JumpSwapScale
import Separation.JumpPotential
import Separation.JumpPotentialUpper
import Separation.JumpBallMin
import Separation.JumpBallCapacity

/-! # Empty disks forced by surplus packing capacity

This finite argument uses no limiting measure. A site near the minimum of
the distance potential forces a covering annulus. The covered region then
yields many low-potential sites, contradicting a multiple exchange into the
unused portion of a maximum-cardinality strict packing.
-/
noncomputable section
namespace Separation.Square.Jump
open Geometry Distance Finset
open scoped Classical
variable {n : ℕ} {x : Fin n → Plane} {t r : ℝ}

theorem empty_disk (hn : 10^12 ≤ n) (ht : 0 < t)
    (ht' : t ≤ 4/Real.sqrt n) (hs : 1/100 ≤ t*Real.sqrt n)
    (hr : 0 < r) (hr' : r ≤ 1/10) (hsml : t ≤ r^4 / 10^100)
    (hrm : Room n t) (hx : Old (allPairs (Fin n)) N B t x)
    (hcap : ∀ P : Finset Plane, Pack t P → (∀ Q, Pack t Q → Q.card ≤ P.card) →
      (1+r^2)*(n:ℝ) ≤ P.card) :
    ∃ z : Plane, Inside z ∧ ∀ i, r/10^40 ≤ ‖x i-z‖ := by
  have hxi (i) : Inside (x i) := inside_iff.mpr (hx.1.2 i)
  have hd (i j) (hij : i ≠ j) : t ≤ ‖x i-x j‖ := by
    nlinarith only [hx.1.1 i j hij,norm_nonneg (x i-x j)]
  obtain ⟨z,hz,hmin⟩ := U_minimizer hxi
  obtain ⟨P,hp,hmax⟩ := largest ht
  obtain ⟨f,D,hm⟩ := unused_sites ht hrm hp hmax hx.1
  have ht₀ := small_offset hr hr' hsml
  have hhi := far_capacity ht hs hr (by linarith only [ht₀,hr]) hp
    hm.2.2.2.1 hm.2.2.2.2.1 (hcap P hp hmax) z
  have hup (R : ℝ) (hR : t ≤ R) (j) (hj : ‖x j-z‖ ≤ R) :
      U x (x j) ≤ U x z + 16000000*n*R^2 := by
    have hb := potential_upper ht hs hR hxi hd hz hj
    rw [add_sub_cancel] at hb
    linarith only [hb,hmin (z-(x j-z))]
  have hlo (R : ℝ) (hR : 0 ≤ R) (y) (hy : Inside y) (h : R ≤ ‖y-z‖) :
      U x z + 2*(1/100000000000000000:ℝ)*n*R^2 ≤ U x y := by
    have hb := potential_strong hn hs hxi hd hy hz
    have hc := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR h 2)
      (Nat.cast_nonneg (α := ℝ) n)
    linarith only [hb,hmin ((1/2:ℝ) • (y+z)),hc]
  have hnon : 0 ≤ (n:ℝ)*r^2 := by positivity
  refine ⟨z,hz,empty_of_exchange ht ht' hs hr hr' hsml hx hp hm hz hhi ?_ ?_ ?_ ?_⟩
  · intro j hj
    linarith only [hup _ ht₀ j hj,hnon]
  · intro j hj
    linarith only [hup _ (by linarith only [ht₀,hr] : t ≤ 5*(r/10^20)) j hj,hnon]
  · intro y hy h
    linarith only [hlo _ (by positivity : 0 ≤ r/10^20) y hy h,hnon]
  intro y hy h
  linarith only [hlo _ (by positivity : 0 ≤ r/10^4) y hy h,hnon]

lemma inset_hole {R : ℝ} {z : Plane} (hR : 0 < R) (hR' : R ≤ 1)
    (hz : Inside z) (h : ∀ i, R ≤ ‖x i-z‖) :
    ∃ w : Plane, (∀ a, R/4 ≤ w a ∧ w a ≤ 1-R/4) ∧
      ∀ i, R/2 ≤ ‖x i-w‖ := by
  let w : Plane := WithLp.toLp 2 (fun a => min (1-R/4) (max (R/4) (z a)))
  have hw (a : Fin 2) : w a = min (1-R/4) (max (R/4) (z a)) := rfl
  have hdiff (a) : |w a-z a| ≤ R/4 := by
    rw [hw,abs_le]
    cases le_total (R/4) (z a) with
    | inl he =>
      rw [max_eq_right he]
      constructor
      · rw [le_sub_iff_add_le]
        exact le_min (by linarith [(hz a).2]) (by linarith)
      linarith only [min_le_right (1-R/4) (z a),hR]
    | inr he =>
      rw [max_eq_left he,min_eq_right (by linarith)]
      constructor <;> linarith [(hz a).1]
  have hb : ‖w-z‖ ≤ R/2 := by
    refine (mass_ge _).trans ?_
    simp only [mass,PiLp.sub_apply]
    linarith only [hdiff 0,hdiff 1]
  refine ⟨w,fun a => ?_,fun i => ?_⟩
  · rw [hw]
    exact ⟨le_min (by linarith) (le_max_left _ _),min_le_left _ _⟩
  linarith only [h i,hb,norm_sub_le_norm_sub_add_norm_sub (x i) w z]

theorem empty_inner_disk (hn : 10^12 ≤ n) (ht : 0 < t)
    (ht' : t ≤ 4/Real.sqrt n) (hs : 1/100 ≤ t*Real.sqrt n)
    (hr : 0 < r) (hr' : r ≤ 1/10) (hsml : t ≤ r^4 / 10^100)
    (hrm : Room n t) (hx : Old (allPairs (Fin n)) N B t x)
    (hcap : ∀ P : Finset Plane, Pack t P → (∀ Q, Pack t Q → Q.card ≤ P.card) →
      (1+r^2)*(n:ℝ) ≤ P.card) :
    ∃ w : Plane, (∀ a, r/10^40/4 ≤ w a ∧ w a ≤ 1-r/10^40/4) ∧
      ∀ i, r/10^40/2 ≤ ‖x i-w‖ := by
  obtain ⟨z,hz,h⟩ := empty_disk hn ht ht' hs hr hr' hsml hrm hx hcap
  exact inset_hole (by positivity) (by linarith) hz h

end Separation.Square.Jump
