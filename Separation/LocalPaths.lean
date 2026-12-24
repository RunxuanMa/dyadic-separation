import Separation.Radial

/-! # Local paths and connected components of a compact level -/
noncomputable section
namespace Separation.Geometry
open Deletion Contact Filter Topology Set
open scoped RealInnerProductSpace Classical
variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] {n : F → E} {b : F → ℝ} {s : ℝ} {x y : V → E}

omit [Fintype F] in
lemma step_bounds {u : V → E} (hu : ‖u‖ ≤ 1) (hp : 0 < dist y x) :
    let v := (2/dist y x) • (x-y) + u
    ‖v‖ ≤ 3 ∧ ∀ a : ℝ, 0 ≤ a → a ≤ dist y x/2 → dist (y + a • v) x ≤ dist y x-a := by
  have he : ‖x-y‖ = dist y x := by rw [dist_comm,dist_eq_norm]
  have h1 : ‖(2/dist y x) • (x-y)‖ = 2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),he,div_mul_cancel₀ _ hp.ne']
  refine ⟨(norm_add_le ..).trans (by linarith),?_⟩
  intro a ha h
  have h2 : 0 ≤ 1-a*(2/dist y x) := by
    rw [← mul_div_assoc,sub_nonneg,div_le_iff₀ hp]
    linarith
  have h3 : (1-a*(2/dist y x))*dist y x = dist y x - 2*a := by
    rw [sub_mul,mul_assoc,div_mul_cancel₀ _ hp.ne']
    ring
  have h4 : y + a • ((2/dist y x) • (x-y) + u) - x =
      (1-a*(2/dist y x)) • (y-x) + a • u := by
    rw [smul_add,smul_smul,sub_smul,one_smul,← neg_sub y x,smul_neg]
    abel
  rw [dist_eq_norm (y + _) x,h4]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,
    abs_of_nonneg h2,← dist_eq_norm,h3]
  linarith [mul_le_mul_of_nonneg_left hu ha]

set_option maxHeartbeats 850000 in
lemma descent_step (hy : y ∈ Level n b s 0) (hp : 0 < dist y x)
    {u : V → E} (hu : ‖u‖ ≤ 1)
    (hv : direction n b s y ((2/dist y x) • (x-y) + u)) :
    ∃ v : V → E, ‖v‖ ≤ 3 ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ a ∈ Icc 0 δ, y+a • v ∈ Level n b s 0 ∧ dist (y+a • v) x ≤ dist y x-a := by
  let v := (2/dist y x) • (x-y) + u
  obtain ⟨h1,h2⟩ := step_bounds hu hp
  obtain ⟨δ,hδ,hf⟩ := local_chart y n b s hy
  refine ⟨v,h1,min (δ/4) (dist y x/2),by positivity,?_⟩
  intro a ha
  obtain ⟨hl,hr⟩ := le_min_iff.mp ha.2
  have hn : ‖a • v‖ < δ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha.1]
    linarith [mul_le_mul_of_nonneg_left h1 ha.1]
  exact ⟨(hf _ 0 hn le_rfl hδ).mp (Cone.ray D hv ha.1),h2 a ha.1 hr⟩

theorem local_join (hc : IsCompact (Level (V := V) n b s 0)) (x : V → E) :
    ∀ᶠ y in 𝓝 x, y ∈ Level n b s 0 → JoinedIn (Level n b s 0) y x := by
  obtain ⟨r,hr,hf⟩ := Metric.eventually_nhds_iff.mp (inward_secant x n b s)
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy hm
  apply Descent.join hc hm
  intro z hz hd hl
  obtain ⟨u,hu,hv⟩ := hf (hl.trans_lt hy) hd
  exact descent_step hz hd hu hv

theorem paths_in_piece (hc : IsCompact (Level (V := V) n b s 0))
    (hx : x ∈ Level n b s 0) (hy : y ∈ piece n b s x) :
    JoinedIn (Level n b s 0) x y := by
  let L := Level (V := V) n b s 0
  let U := {z : L | JoinedIn L x z.val}
  have hn (z : L) : ∀ᶠ w : L in 𝓝 z, JoinedIn L w.val z.val :=
    ((continuous_subtype_val.tendsto z).eventually (local_join hc z.val)).mono
      fun w h => h w.property
  have hu : IsClopen U := by
    constructor
    · apply isOpen_compl_iff.mp
      exact isOpen_iff_mem_nhds.mpr fun z hz => (hn z).mono fun w hw
        (h : JoinedIn L x w.val) => hz (h.trans hw)
    exact isOpen_iff_mem_nhds.mpr fun z (hz : JoinedIn L x z.val) =>
      (hn z).mono fun w hw => hz.trans hw.symm
  rw [piece,connectedComponentIn_eq_image hx] at hy
  obtain ⟨z,hz,rfl⟩ := hy
  exact isPreconnected_connectedComponent.subset_isClopen hu
    ⟨⟨x,hx⟩,mem_connectedComponent,JoinedIn.refl hx⟩ hz

end Separation.Geometry
