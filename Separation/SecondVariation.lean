import Separation.Coefficient

/-! # Uniform Taylor expansion by rationalizing the exact pair distances -/
noncomputable section
namespace Separation.Geometry
open scoped RealInnerProductSpace
open Deletion Filter Topology Set Distance Contact
variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E]
  {T : Finset (V × V)} {n : F → E} {b : F → ℝ} {s : ℝ} {x : V → E}
  {K : Set (V → E)} {d : ℝ → ℝ} {k : ℕ}

def radial (p q : E) := ⟪p,q⟫ / ‖p‖
def transverseSq (p q : E) := ‖q‖^2 - radial p q ^ 2
def curvature (T : Finset (V × V)) (x v : V → E) :=
  ∑ e ∈ T, transverseSq (D e x) (D e v) / (2 * ‖D e x‖)

omit [FiniteDimensional ℝ E] in
lemma transverseSq_eq {p : E} (hp : p ≠ 0) (q : E) :
    transverseSq p q = ‖q - (radial p q / ‖p‖) • p‖^2 := by
  have hn := norm_ne_zero_iff.mpr hp
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm p q,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs,transverseSq,radial]
  field_simp
  ring

omit [FiniteDimensional ℝ E] in
lemma norm_expansion {p : E} (hp : p ≠ 0) {l : Filter ℝ} (hl : l ≤ 𝓝[>] 0)
    {f : ℝ → E} {v : E} (hf : Tendsto f l (𝓝 v)) :
    Tendsto (fun h => (‖p + h • f h‖ - ‖p‖ - h * radial p (f h)) / h^2)
      l (𝓝 (transverseSq p v / (2 * ‖p‖))) := by
  have hn := norm_pos_iff.mpr hp
  have ht : Tendsto (fun h : ℝ => h) l (𝓝 0) := tendsto_id.mono_left (hl.trans nhdsWithin_le_nhds)
  have hpos : ∀ᶠ h : ℝ in l, 0 < h := hl self_mem_nhdsWithin
  have hr : Tendsto (fun h => radial p (f h)) l (𝓝 (radial p v)) :=
    (tendsto_const_nhds.inner hf).div_const _
  have hd := (((ht.smul hf).const_add p).norm.add_const ‖p‖).add (ht.mul hr)
  simp only [zero_smul,add_zero,zero_mul,← two_mul] at hd
  refine (((hf.norm.pow 2).sub (hr.pow 2)).div hd (by positivity)).congr' ?_
  filter_upwards [hpos,hd.eventually_const_lt (by positivity : 0 < 2*‖p‖)] with h hh he
  simp only [Pi.div_apply]
  generalize f h = q at *
  have hu : ‖p + h • q‖^2 = ‖p‖^2 + 2 * h * (radial p q * ‖p‖) + h^2 * ‖q‖^2 := by
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_of_nonneg hh.le,
      radial,div_mul_cancel₀ _ hn.ne']
    ring
  rw [div_eq_div_iff he.ne' (by positivity)]
  linarith only [hu]

omit [Fintype V] [FiniteDimensional ℝ E] in
theorem second_variation (hx : ∀ e ∈ T, x e.1 ≠ x e.2)
    {l : Filter ℝ} (hl : l ≤ 𝓝[>] 0) {f : ℝ → V → E} {v : V → E}
    (hf : Tendsto f l (𝓝 v)) :
    Tendsto (fun h => (score T (x + h • f h) - score T x - h * gradient T x (f h)) / h^2)
      l (𝓝 (curvature T x v)) := by
  simp only [score,gradient_apply,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_div,
    Pi.add_apply,Pi.smul_apply,add_sub_add_comm,← smul_sub,curvature]
  apply tendsto_finset_sum
  intro e he
  exact norm_expansion (sub_ne_zero.mpr (hx e he)) hl ((D e).continuous.continuousAt.tendsto.comp hf)

/-- A bound valid eventually on every ultrafilter has a uniform constant
whenever increasing the constant preserves the assertion. -/
lemma uniform_eventual {P : ℝ → ℝ → Prop} {l : Filter ℝ}
    (hmono : ∀ a b, a ≤ b → ∀ h, P a h → P b h)
    (hu : ∀ u : Ultrafilter ℝ, (u : Filter ℝ) ≤ l → ∃ C : ℝ, ∀ᶠ h in (u : Filter ℝ), P C h) :
    ∃ C : ℝ, ∀ᶠ h in l, P C h := by
  by_contra! hn
  let F := fun C => l ⊓ 𝓟 {h | ¬ P C h}
  have hdir : Directed (· ≥ ·) F := by
    intro a b
    refine ⟨max a b,inf_le_inf_left _ (principal_mono.mpr ?_),
      inf_le_inf_left _ (principal_mono.mpr ?_)⟩
    · exact fun h he ha => he (hmono _ _ (le_max_left _ _) h ha)
    exact fun h he hb => he (hmono _ _ (le_max_right _ _) h hb)
  have hnb : ∀ i, (F i).NeBot := fun i => frequently_iff_neBot.mp (by simpa using hn i)
  haveI := iInf_neBot_of_directed hdir hnb
  obtain ⟨u,hle⟩ := Ultrafilter.exists_le (⨅ i, F i)
  have hf (i) := hle.trans (iInf_le F i)
  obtain ⟨C,hC⟩ := hu u ((hf 0).trans inf_le_left)
  have he : ∀ᶠ h in (u : Filter ℝ), ¬P C h := le_principal_iff.mp ((hf C).trans inf_le_right)
  exact (he.and hC).exists.elim fun _ p => p.1 p.2

end Separation.Geometry
