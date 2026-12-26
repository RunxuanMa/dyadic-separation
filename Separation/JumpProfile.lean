import Separation.JumpStability
import Separation.JumpDeficit

/-! # A limiting distribution on the band, with a uniform error estimate -/
noncomputable section
namespace Separation.Square.Jump
open JumpMesh Set Filter Topology

def massLimit (ρ A D u v : ℝ) :=
  limUnder atTop (fun n => totalMass ρ n A D u v)

variable {ρ A D a b u v z K κ C H δ M c : ℝ}

theorem Stable.converges (h : Stable ρ A D a b K) (hu : a ≤ u) (huv : u < v) (hv : v ≤ b) :
    Tendsto (fun n => totalMass ρ n A D u v) atTop (𝓝 (massLimit ρ A D u v)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
  obtain ⟨N,hN,hε'⟩ := (h.and ((root_top.const_div_atTop K).eventually_lt_const hε)).exists
  refine ⟨N,fun n hn => ?_⟩
  rw [dist_comm,Real.dist_eq]
  exact (hN n hn u v hu huv hv).trans_lt hε'

theorem Stable.uniform (h : Stable ρ A D a b K) :
    ∀ᶠ n : ℕ in atTop, ∀ u v, a ≤ u → u < v → v ≤ b →
      |totalMass ρ n A D u v - massLimit ρ A D u v| ≤ K/root n := by
  filter_upwards [h] with n hn
  intro u v hu huv hv
  apply le_of_tendsto (tendsto_const_nhds.sub (h.converges hu huv hv)).abs
  filter_upwards [eventually_ge_atTop n] with m hm
  exact hn m hm u v hu huv hv

theorem Stable.limit_bounds (h : Stable ρ A D a b K) (hd : Distribution ρ A D a b c M)
    (hu : a ≤ u) (huv : u < v) (hv : v ≤ b) :
    c*(v-u) ≤ massLimit ρ A D u v ∧ massLimit ρ A D u v ≤ M*(v-u) := by
  have ht := h.converges hu huv hv
  have hl := (root_top.const_div_atTop M).const_sub (c*(v-u))
  have hr := ((root_top.const_div_atTop 1).const_add (v-u)).const_mul M
  rw [sub_zero] at hl
  rw [add_zero] at hr
  constructor
  · exact le_of_tendsto_of_tendsto hl ht (hd.large.mono fun _ hn => (hn u v hu huv hv).2.2.2.1)
  exact le_of_tendsto_of_tendsto ht hr (hd.large.mono fun _ hn => (hn u v hu huv hv).2.2.2.2)

def readout (ρ : ℝ) (n : ℕ) (u v : ℝ) :=
  samples (scaled n (step ρ n)) u v (1/root n) / (4*(1/root n))

theorem Stable.sample_limit (h : Stable ρ A D a b K)
    (hs : ∀ᶠ n : ℕ in atTop, Shape n (step ρ n) A D κ C H δ ∧ Interior n A D a b δ)
    (hu : a ≤ u) (huv : u < v) (hv : v ≤ b) :
    Tendsto (fun n => readout ρ n u v) atTop (𝓝 (massLimit ρ A D u v)) := by
  have ht := h.converges hu huv hv
  have hl := ht.sub (root_top.const_div_atTop H)
  have hr := ht.add (root_top.const_div_atTop H)
  rw [sub_zero] at hl
  rw [add_zero] at hr
  have hb : ∀ᶠ n : ℕ in atTop,
      totalMass ρ n A D u v - H/root n ≤ readout ρ n u v ∧
      readout ρ n u v ≤ totalMass ρ n A D u v + H/root n := by
    filter_upwards [hs,eventually_gt_atTop 0,
      (root_top.const_div_atTop 1).eventually_lt_const (sub_pos.mpr huv)] with n hn hn' hgap
    have hroot : 0 < root n := by unfold root;positivity
    have e := abs_le.mp (hn.1.four_samples hn.2 hu hv (w := 1/root n) le_rfl (by linarith))
    unfold readout
    rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity),div_eq_mul_one_div H]
    constructor <;> linarith only [e.1,e.2]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr (hb.mono fun _ hn => hn.1)
    (hb.mono fun _ hn => hn.2)

theorem Stable.additive (h : Stable ρ A D a b K)
    (hs : ∀ᶠ n : ℕ in atTop, Shape n (step ρ n) A D κ C H δ ∧ Interior n A D a b δ)
    (hu : a ≤ u) (huz : u < z) (hzv : z < v) (hv : v ≤ b) :
    massLimit ρ A D u v = massLimit ρ A D u z + massLimit ρ A D z v := by
  apply tendsto_nhds_unique (h.sample_limit hs hu (huz.trans hzv) hv)
  refine ((h.sample_limit hs hu huz (hzv.le.trans hv)).add
    (h.sample_limit hs (hu.trans huz.le) hzv hv)).congr' (Eventually.of_forall fun n => ?_)
  unfold readout samples
  ring

end Separation.Square.Jump
