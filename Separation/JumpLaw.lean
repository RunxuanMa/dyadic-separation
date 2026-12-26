import Separation.JumpProfile

/-! # The limiting law and the cost of a local deficit in continuous turns -/
noncomputable section
namespace Separation.Square.Jump
open JumpMesh Filter Topology

structure LimitLaw (ρ A D a b c M K : ℝ) : Prop extends Distribution ρ A D a b c M where
  error : 0 < K
  bounds : ∀ u v, a ≤ u → u < v → v ≤ b →
    c*(v-u) ≤ massLimit ρ A D u v ∧ massLimit ρ A D u v ≤ M*(v-u)
  add : ∀ u z v, a ≤ u → u < z → z < v → v ≤ b →
    massLimit ρ A D u v = massLimit ρ A D u z + massLimit ρ A D z v
  samples : ∀ u v, a ≤ u → u < v → v ≤ b →
    Tendsto (fun n => readout ρ n u v) atTop (𝓝 (massLimit ρ A D u v))
  uniform : ∀ᶠ n : ℕ in atTop, ∀ u v, a ≤ u → u < v → v ≤ b →
    |totalMass ρ n A D u v - massLimit ρ A D u v| ≤ K/root n

variable {ρ A D a b c M K u v : ℝ}

theorem limit_law_exists (hd : Density ρ) :
    ∃ A D a b c M K : ℝ, LimitLaw ρ A D a b c M K := by
  obtain ⟨A,D,κ,C,hA,hAD,hD,hk,hC,hcurve⟩ := curve_exists hd
  obtain ⟨H,δ,hH,hδ,hce⟩ := ceiling_exists hd hA hD hC
  obtain ⟨a,b,ha,hab,hb,hi⟩ := interior_exists hAD hδ
  have hs : ∀ᶠ n : ℕ in atTop, Shape n (step ρ n) A D κ C H δ ∧ Interior n A D a b δ := by
    filter_upwards [hcurve,hce,hi,eventually_ge_atTop 2] with n h₁ h₂ h₃ hn
    have hn' : 0 < n := by omega
    exact ⟨⟨hn,step_pos hd.1 hn',by linarith,density_room hd hn' (by linarith) hD,
      hk,hC,hH,h₁,h₂⟩,h₃⟩
  have h := distribution_of_shape hA ha hab hb hD hk hC hH hs
  obtain ⟨K,hK,hst⟩ := stable_of_shape hd h hH hs
  exact ⟨A,D,a,b,_,_,K,h,hK,fun _ _ => hst.limit_bounds h,fun _ _ _ => hst.additive hs,
    fun _ _ => hst.sample_limit hs,hst.uniform⟩

namespace LimitLaw

variable (h : LimitLaw ρ A D a b c M K)
include h

theorem turn_discrepancy :
    ∀ᶠ n : ℕ in atTop, ∀ u v, a ≤ u → u < v → v ≤ b →
      |turnMass ρ n A D u v - massLimit ρ A D u v| * root n ≤
        K + ((eventsOn n (spacingWindow ρ n u v)).card:ℝ)*M := by
  filter_upwards [h.large,h.uniform,eventually_gt_atTop 0] with n hn ht hn'
  intro u v hu huv hv
  have hr : 0 < root n := by unfold root;positivity
  obtain ⟨hp,_,hj,_⟩ := hn u v hu huv hv
  have he := ht u v hu huv hv
  unfold totalMass at he
  rw [← le_div_iff₀ hr,add_div,mul_div_assoc,abs_le]
  rw [abs_le] at he
  constructor <;> linarith only [hp,hj,he.1,he.2]

theorem turn_limit {N : ℕ → ℕ} (hn : StrictMono N) (hu : a ≤ u) (huv : u < v) (hv : v ≤ b)
    (hj : Tendsto (fun k => (J (N k):ℝ)/root (N k)) atTop (𝓝 0)) :
    Tendsto (fun k => turnMass ρ (N k) A D u v) atTop (𝓝 (massLimit ρ A D u v)) := by
  have ht := ((root_top.comp hn.tendsto_atTop).const_div_atTop K).add (hj.mul_const M)
  rw [zero_mul,add_zero] at ht
  have hl := ht.const_sub (massLimit ρ A D u v)
  have hr := ht.const_add (massLimit ρ A D u v)
  rw [sub_zero] at hl
  rw [add_zero] at hr
  have he : ∀ᶠ k in atTop,
      |turnMass ρ (N k) A D u v - massLimit ρ A D u v| ≤ K/root (N k)+(J (N k):ℝ)/root (N k)*M := by
    filter_upwards [hn.tendsto_atTop.eventually h.turn_discrepancy,
      hn.tendsto_atTop.eventually (eventually_gt_atTop 0)] with k hk hk'
    have hroot : 0 < root (N k) := by unfold root;positivity
    rw [div_mul_eq_mul_div,← add_div,le_div_iff₀ hroot]
    exact (hk u v hu huv hv).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (event_count_le _ _)) h.upper.le))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr ?_ ?_
  · filter_upwards [he] with k hk
    dsimp
    linarith only [(abs_le.mp hk).1]
  filter_upwards [he] with k hk
  dsimp
  linarith only [(abs_le.mp hk).2]

theorem jumps_of_discrepancy {N : ℕ → ℕ} {U V : ℕ → ℝ} (hn : StrictMono N)
    (hw : ∀ᶠ k in atTop, a ≤ U k ∧ U k < V k ∧ V k ≤ b)
    (he : Tendsto (fun k =>
      |turnMass ρ (N k) A D (U k) (V k) - massLimit ρ A D (U k) (V k)| * root (N k))
        atTop atTop) :
    Tendsto (fun k => J (N k)) atTop atTop := by
  refine tendsto_atTop.mpr fun m => ?_
  filter_upwards [hn.tendsto_atTop.eventually h.turn_discrepancy,hw,
    he.eventually (eventually_ge_atTop (K+(m:ℝ)*M))] with k hk hW hm
  obtain ⟨hu,huv,hv⟩ := hW
  have hi := hm.trans (hk _ _ hu huv hv)
  have hm' := (mul_le_mul_iff_left₀ h.upper).mp (le_of_add_le_add_left hi)
  exact (Nat.cast_le.mp hm').trans (event_count_le _ _)

end LimitLaw
end Separation.Square.Jump
