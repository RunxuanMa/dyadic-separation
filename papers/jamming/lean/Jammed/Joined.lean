import Jammed.Spectrum
import Jammed.LayersPhysical
import Mathlib.Order.Filter.AtTopBot.Finite

/-! # The joined density interval, with the same packing and limiting
conventions on both sides of the overlap -/

noncomputable section
namespace Jammed.Plane
open Finset Filter Topology
open Jammed.Population

def axes : Fin 2 ≃ Bool := (Fintype.equivFinOfCardEq (by simp : Fintype.card Bool = 2)).symm

theorem layers_packing {S : Finset Pt} {ρ : ℝ} (hp : Physical.Packing ρ (tuple S)) :
    Layers.Packing ρ (1-ρ) (2*ρ) (tuple S) := ⟨hp.walls,hp.pairs⟩

theorem layers_rigid {S : Finset Pt} {ρ : ℝ}
    (hr : Rigid (1-2*ρ) ((2*ρ)^2) (Physical.center ρ (tuple S))) :
    Layers.Rigid ρ (1-ρ) (2*ρ) (tuple S) := by
  intro v hv
  apply hr.eq_zero
  constructor
  · intro i a h
    apply hv.lo
    exact sub_eq_zero.mp h
  · intro i a h
    apply hv.hi
    unfold Physical.center at h
    linarith
  · intro i j _ h
    rw [Physical.center_dist] at h
    simpa only [PairRate,Physical.center,sub_sub_sub_cancel_right] using hv.edge i j h

theorem as_layers {m n : ℕ} (h : Interior n (R m)) {k : ℕ} (hk : Many m n k) :
    Layers.Locked 2 n (R m) ∧ Layers.Interior 2 n (R m) := by
  obtain ⟨f,_,hf⟩ := hk
  obtain ⟨hs,hc⟩ := hf (fun _ => false)
  let S := physical m (f (fun _ => false))
  have he : S.card = n := (physical_card _ _).trans hc
  let e := (S.equivFinOfCardEq he).symm
  obtain ⟨hR,σ,hσ,Y,hY,hp⟩ := h
  let i := (Y.equivFinOfCardEq hY).symm
  exact ⟨⟨hR,_,(layers_packing (physical_feasible hs)).relabel e.toEmbedding axes,
    (layers_rigid (physical_rigid hs)).relabel e axes⟩,
    σ,hσ,_,(layers_packing hp).relabel i.toEmbedding axes⟩

theorem position_growth {m : ℕ → ℕ} (h : ∀ᶠ n in atTop,
    n ≤ 23*(m n-1)^2 + 4*(m n-1) + 7*(m n-1-1)^2) : Tendsto m atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [h,eventually_gt_atTop (30*b^2 + 4*b)] with n hn hb
  by_contra! he
  have h1 := Nat.pow_le_pow_left (show m n - 1 ≤ b by omega) 2
  have h2 := Nat.pow_le_pow_left (show m n - 1 - 1 ≤ b by omega) 2
  omega

theorem planar_subsequence {φ : ℝ} (hφ : φ ∈ Set.Icc lower upper) :
    φ ∈ Layers.Spectrum 2 Real.pi := by
  obtain ⟨_,_,m,a,b,ht,he⟩ := Board.limit L_pos hφ
  have hm := position_growth (m := m) (he.mono (fun _ h => h.2.1))
  obtain ⟨p,hp,hmp⟩ := strictMono_subseq_of_tendsto_atTop hm
  obtain ⟨q,hq,hpq⟩ := extraction_of_eventually_atTop (hp.tendsto_atTop.eventually he)
  let N := p ∘ q
  have hn : StrictMono N := hp.comp hq
  have hmn : StrictMono (m ∘ N) := hmp.comp hq
  have hr : StrictAnti (R ∘ m ∘ N) := (radius_strictAnti L_pos).comp_strictMono hmn
  have hcast : Tendsto (fun i => (m (N i) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hmn.tendsto_atTop
  have hL : 1 ≤ L := by
    have hd : 1 < Real.sqrt 2 := by nlinarith [sqrt2,sqrt2_pos]
    unfold L H
    nlinarith [r_pos]
  have hu : Tendsto (fun i => 2*((m (N i):ℝ)*L + 1)) atTop atTop := by
    refine tendsto_atTop_mono (fun i => ?_) hcast
    nlinarith [Nat.cast_nonneg (α := ℝ) (m (N i))]
  have hz : Tendsto (R ∘ m ∘ N) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hu
  refine ⟨N,_,hn,hn.tendsto_atTop,hr,hz,?_,ht.comp hn.tendsto_atTop⟩
  intro i
  obtain ⟨h3,hrm,_,_,_,_,hab,heq⟩ := hpq i
  have hh := checkerboard (show 0 < m (p (q i)) by omega) hab
  rw [heq] at hh
  exact as_layers (room h3 hrm) hh

theorem overlap : Real.pi/4 ≤ upper := by
  have hL := L_pos
  have he : L^2 = 14 + 8*r := by
    unfold L H
    rw [mul_pow,sqrt2]
    linear_combination 2*r_sq
  have hw : L^2 ≤ 30 := by linarith only [he,r_hi]
  unfold upper
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hw Real.pi_pos.le]

/-- The full closed interval. Strict monotonicity and interiority are
part of the definition of the limiting spectrum in these modules. -/
theorem joined :
    Set.Icc lower (Real.pi / (2 * Real.sqrt 3)) ⊆ Layers.Spectrum 2 Real.pi := by
  intro φ h
  by_cases he : φ ≤ upper
  · exact planar_subsequence ⟨h.1,he⟩
  · exact Layers.disks ⟨overlap.trans (le_of_not_ge he),h.2⟩

end Jammed.Plane
