import Separation.Fourth16JetLower

/-!
# Exact coefficient of the local fourth-root singularity

Adding the two inequalities along the straight three-site chain removes the
unknown middle velocity. The resulting lower bound and the residual stress
bound hold for every jet, and the explicit trial jet attains both.
-/
noncomputable section
namespace Separation.Fourth.Example16
open Deletion Geometry Distance Filter Topology
open scoped RealInnerProductSpace
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

lemma first_edge {i j : V} (ha : ((3,1),Test.edge i j) ∈ data.first) (hn : i=5 ∨ j=5)
    {t : ℝ} {v w : Motion} (h : Form (t • move data.u) v w) :
    0 ≤ (2/ell)*test data.P v (.edge i j) + 2*t^2 := by
  have hs := checked.support
  simp only [sourceCheck,Bool.and_eq_true] at hs
  have he : S0.graph.Adj i j :=
    (checked.edge_iff i j).mpr (List.all_eq_true.mp hs.1.1.1.1.2 _ ha)
  have hr : ¬Retained (M data) S0 i j := by
    rw [retained_at_zero he]
    exact fun h0 => hn.elim h0.1 h0.2
  have hf : Forced (M data) S0 i j := by
    intro y hy
    have hh : test data.P y (.edge i j)=0 := checked.vanish0 hy _ ha
    rw [calc_edge_row checked] at hh
    exact (mul_eq_zero.mp hh).resolve_left checked.side_pos.ne'
  have hh := h.first i j he hr hf
  rw [A_as_test,flex_sq he hr] at hh
  exact hh

lemma force_sum {v : Motion} {q : ℝ} (hv : ∀ i, baseSite i → v i = q • move Z i) :
    test data.P v (.edge 3 5) + test data.P v (.edge 5 8) = -24*q := by
  have h35 : diff (data.P 3) (data.P 5) = ((-2,0),(2,0)) := by decide +kernel
  have h58 : diff (data.P 5) (data.P 8) = ((-2,0),(2,0)) := by decide +kernel
  have h3 : Z 3 = ((8,4),(4,0)) := by decide +kernel
  have h8 : Z 8 = ((-6,2),(2,-2)) := by decide +kernel
  rw [test,test,h35,h58,hv 3 (by decide),hv 8 (by decide)]
  norm_num [form,move,h3,h8,val]
  ring

lemma first_lower {t : ℝ} {v w : Motion} (ht : 0 ≤ t) (h : Form (t • move data.u) v w) :
    tOpt ≤ t := by
  obtain ⟨q,hq,hv⟩ := shape_of_h1 h.h1
  have h35 := first_edge (i:=3) (j:=5) (by decide +kernel) (Or.inr rfl) h
  have h58 := first_edge (i:=5) (j:=8) (by decide +kernel) (Or.inl rfl) h
  have hh := add_nonneg h35 h58
  rw [add_add_add_comm,← mul_add,force_sum hv] at hh
  apply le_of_sq_le_sq _ ht
  rw [t_sq]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (terminal_lower h hq hv) (show (0:ℝ)≤12 by norm_num)) ell_pos.le).trans
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

def price : ℝ := -gradient T X (move data.u)

lemma price_pos : 0 < price := by
  apply neg_pos.mpr
  apply descent _ ((cone_iff X inward S0 _).mpr checked.first_motion)
  intro h
  have h5 : val (1,0) = 0 := congrArg (fun w : Motion => w 5 0) h
  norm_num [val] at h5

theorem attained_cost :
    IsLeast {q | ∃ u, jetAt inward offset (level data) X u ∧ -gradient T X u = q}
      (tOpt * price) := by
  constructor
  · refine ⟨_,(jet_form _).mpr ⟨_,_,trial⟩,?_⟩
    rw [map_smul,smul_eq_mul,price,mul_neg]
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨v,w,h⟩ := (jet_form _).mp hu
  obtain ⟨t,ht,rfl⟩ := head_eq h.h0
  rw [map_smul,smul_eq_mul,← mul_neg]
  exact mul_le_mul_of_nonneg_right (first_lower ht h) price_pos.le

def coefficient : ℝ := tOpt * price * (2*spacing)^(1/4 : ℝ)

theorem coefficient_pos : 0 < coefficient :=
  mul_pos (mul_pos t_pos price_pos) (Real.rpow_pos_of_pos (mul_pos (by norm_num) spacing_pos) _)

theorem exact_local_fourth_root :
    ∀ᶠ R : ℝ in 𝓝[>] 0,
      Tendsto (fun h => Geometry.Fourth.nearLoss T inward offset (level data) X R
        (2*spacing*h+h^2) / h ^ (1/4 : ℝ)) (𝓝[>] 0) (𝓝 coefficient) := by
  have ht : X ∈ Trace inward offset (spacing ^ 2) := by
    rw [squared]
    exact (mem_trace_iff X inward offset (level data)).mpr ⟨square,checked.core_empty⟩
  have hneg : Geometry.Fourth.Descent T inward offset (spacing ^ 2) X := by
    rw [squared]
    exact descent
  have ha : (pairs (active X inward offset (spacing ^ 2))).Nonempty := by
    rw [squared]
    exact ⟨(data.stay.1,data.stay.2),(mem_pairs _ _).mpr checked.forced1.1.1⟩
  have hd : rounds inward offset (spacing ^ 2) X = 2 := by
    rw [squared]
    exact depth_eq
  filter_upwards [Geometry.Fourth.sharpFourth listed spacing_pos ht hneg ha hd] with R hR
  obtain ⟨a,_,hm,hl⟩ := hR
  rw [squared] at hm hl
  rw [hm.unique attained_cost] at hl
  exact hl

end Separation.Fourth.Example16
end
