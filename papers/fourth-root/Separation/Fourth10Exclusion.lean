import Separation.Fourth10
import Separation.FourthCompare

/-! # The ten-site line rules out both local and right-trace optimality -/
noncomputable section
namespace Separation.Fourth.Example10
open Geometry Distance
open scoped RealInnerProductSpace

theorem square_wide : Wide inward offset := by
  intro p e he
  by_contra! h
  have lin (y : Plane) (hy : ∀ i : Fin 2, 0 ≤ y i ∧ y i ≤ 1) :
      (y 0 - p 0)*e 1 = (y 1 - p 1)*e 0 := by
    have hw (f : Face) : offset f ≤ ⟪inward f,y⟫ := by
      rw [inner_inward,offset]
      split
      · exact neg_le_neg (hy _).2
      exact (hy _).1
    obtain ⟨t,ht⟩ := h y hw
    have hi (i : Fin 2) : y i - p i = t * e i := congrArg (fun z : Plane => z i) ht
    rw [hi,hi]
    ring
  let a : Plane := WithLp.toLp 2 ![1,0]
  let b : Plane := WithLp.toLp 2 ![0,1]
  have ha := lin a (by intro i;fin_cases i <;> simp [a])
  have hb := lin b (by intro i;fin_cases i <;> simp [b])
  have h0 := lin 0 (by intro i;simp)
  simp only [show a 0 = 1 from rfl,show a 1 = 0 from rfl] at ha
  simp only [show b 0 = 0 from rfl,show b 1 = 1 from rfl] at hb
  have hz : ((0:ℝ)-p 0)*e 1 = (0-p 1)*e 0 := h0
  exact he (plane_zero (by linarith only [ha,hb,hz]) (by linarith only [ha,hb,hz]))

abbrev X := position data

lemma in_trace : X ∈ Trace inward offset (level data) :=
  (mem_trace_iff X inward offset (level data)).mpr ⟨square,checked.core_empty⟩

variable {T : Finset (Fin 10 × Fin 10)}

/-- The score has a strictly better feasible tuple in every neighborhood. -/
theorem no_local_max (ht : PairList T) :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ z : Velocity 10, ‖z‖ < δ →
      Contact.Feasible (A X) D (B inward) (pairs (start data)) (walls (start data)) z 0 →
      shift T X z ≤ score T X := by
  intro h
  have hs : 0 < level data := div_pos (by norm_num) (sq_pos_of_pos checked.side_pos)
  have hd (e) (he : e ∈ T) : X e.1 ≠ X e.2 := by
    intro eq
    have hh := square.1 _ _ (ht.proper e he)
    rw [show position data e.1 = position data e.2 from eq,sub_self,norm_zero] at hh
    linarith
  have hn := negative_of_max square square_wide hd ht.existsPair ht.covers h
  obtain ⟨w,hw,hpos,hneg⟩ := line
  have hp := hn w ((cone_iff X inward (start data) w).mpr hpos) hw
  have hm := hn (-w) ((cone_iff X inward (start data) (-w)).mpr hneg) (neg_ne_zero.mpr hw)
  rw [map_neg] at hm
  linarith

theorem not_winner (ht : PairList T) : X ∉ Winners T inward offset (level data) := by
  intro hw
  exact no_local_max ht (trace_local_max T inward offset (level data)
    (Compare.compact (level data)) hw)

end Separation.Fourth.Example10
end
