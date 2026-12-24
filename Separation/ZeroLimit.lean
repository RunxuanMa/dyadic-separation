import Separation.Vertex

/-! # Compactness and the attained coefficient at zero -/
noncomputable section
namespace Separation.Geometry
open scoped RealInnerProductSpace
open Deletion Filter Topology Set Distance Contact
variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E]
  {T : Finset (V × V)} {n : F → E} {b : F → ℝ} {s : ℝ} {x : V → E}
  {K : Set (V → E)} {d : ℝ → ℝ} {k : ℕ}

open Finset
open scoped Classical
variable {v : V → E} {a : ℝ}

omit [Fintype V] [Fintype F] [FiniteDimensional ℝ E] in
lemma ZeroData.feasible (H : ZeroData T n b) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ y, Old T n b h y := by
  obtain ⟨r,hr,x,hx⟩ := H.room
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [ht.eventually_lt_const hr,hp] with h hl hh
  have hy : x ∈ levelAt n b h := ⟨fun i j hij => (add_le_add (pow_le_pow_left₀ hh.le hl.le 2) (le_refl (0:ℝ))).trans (hx.1 i j hij),hx.2⟩
  exact (attained T (H.compact.of_isClosed_subset (isClosed_level n b (h^2) 0)
    (level_subset_zero h)) ⟨x,hy⟩).1

omit [Fintype V] [Fintype F] [FiniteDimensional ℝ E] in
lemma ZeroData.someCost (H : ZeroData T n b) : (zeroCosts T n b).Nonempty := by
  obtain ⟨r,hr,y,hy⟩ := H.room
  obtain ⟨x,hx,he⟩ := (attained T H.compact ⟨y,level_subset_zero r hy⟩).1
  let v := r⁻¹ • (y-x)
  have hm : x + r • v = y := by rw [show r • v = y-x from smul_inv_smul₀ hr.ne' _,add_sub_cancel]
  exact ⟨_,x,v,⟨hx,he⟩,launch_of_feasible hr (hm.symm ▸ hy : x + r • v ∈ levelAt n b r),rfl⟩

omit [FiniteDimensional ℝ E] in
lemma bound_cost (H : ZeroData T n b) (ha : a ∈ zeroCosts T n b) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, zeroLoss T n b h ≤ h*a := by
  obtain ⟨x,v,hx,hv,rfl⟩ := ha
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  filter_upwards [hp,launch_ray hx.1 hv] with h hh hy
  have h1 := zero_support T x v hh.le
  rw [hx.2] at h1
  unfold zeroLoss
  linarith [H.max hy]

omit [Fintype V] [Fintype F] [FiniteDimensional ℝ E] in
lemma limit_wall {α : Type*} {l : Filter α} [l.NeBot] {t : α → ℝ} {f : α → V → E}
    (hp : ∀ᶠ a in l, 0 < t a) (hf : Tendsto f l (𝓝 v))
    (he : ∀ᶠ a in l, x+t a • f a ∈ levelAt n b 0) : WallDir n b x v := by
  intro i j h
  apply ge_of_tendsto ((tendsto_const_nhds (x := n j)).inner (tendsto_pi_nhds.mp hf i))
  filter_upwards [hp,he] with a h1 h2
  have h3 := h2.2 i j
  rw [Pi.add_apply,Pi.smul_apply,inner_add_right,real_inner_smul_right,h] at h3
  exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ t a * ⟪n j,f a i⟫) h1

lemma zero_bound (H : ZeroData T n b) (hx : Old T n b 0 x)
    {u : Ultrafilter ℝ} (hl : (u : Filter ℝ) ≤ 𝓝[>] 0) {z : ℝ → V → E}
    (hz : Tendsto z (u : Filter ℝ) (𝓝 0))
    (hy : ∀ᶠ h in (u : Filter ℝ), Old T n b h (x + z h)) :
    ∃ M : ℝ, ∀ᶠ h in (u : Filter ℝ), ‖z h‖ ≤ M*h := by
  by_cases h0 : ∀ᶠ h in (u : Filter ℝ), ‖z h‖ ≤ 0
  · exact ⟨0,h0.mono fun _ he => by rwa [zero_mul]⟩
  have hp : ∀ᶠ h in (u : Filter ℝ), 0 < ‖z h‖ :=
    (Ultrafilter.eventually_not.mpr h0).mono fun _ he => lt_of_not_ge he
  let f := fun h => ‖z h‖⁻¹ • z h
  have eq (h) (hh : 0 < ‖z h‖) : ‖z h‖ • f h = z h := smul_inv_smul₀ hh.ne' _
  have one : ∀ᶠ h in (u : Filter ℝ), ‖f h‖ = 1 := hp.mono fun h he => by
    unfold f
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr he.le),
      inv_mul_cancel₀ he.ne']
  obtain ⟨v,hf⟩ := ultraLimit (one.mono fun _ h => h.le)
  have hn : v ≠ 0 := by
    have hv : ‖v‖ = 1 := tendsto_nhds_unique hf.norm (tendsto_const_nhds.congr' (one.mono fun _ h => h.symm))
    exact norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
  have hw := limit_wall (x := x) (n := n) (b := b) hp hf ((hp.and hy).mono fun h he => by
    rw [eq h he.1];exact level_subset_zero _ he.2.1)
  have hpos := zero_strict H hx hw hn
  have ht := cost_limit (show Tendsto (fun h => ‖z h‖) (u : Filter ℝ) (𝓝 0) by
    simpa using hz.norm) hp hf T x
  obtain ⟨a,ha⟩ := H.someCost
  refine ⟨a/(zeroCost T x v/2),?_⟩
  filter_upwards [hp,hy,(bound_cost H ha).filter_mono hl,ht.eventually_const_lt
    (half_lt_self hpos)] with h hh he h1 h2
  rw [eq h hh,hx.2,he.2,lt_div_iff₀ hh] at h2
  rw [div_mul_eq_mul_div,le_div_iff₀ (half_pos hpos)]
  unfold zeroLoss at h1
  linarith

lemma zero_compact (H : ZeroData T n b) (u : Ultrafilter ℝ) (hl : (u : Filter ℝ) ≤ 𝓝[>] 0) :
    ∃ x v f, Old T n b 0 x ∧ Launch n b x v ∧ Tendsto f (u : Filter ℝ) (𝓝 v) ∧
      (∀ᶠ h in (u : Filter ℝ), Old T n b h (x+h • f h)) ∧
      Tendsto (fun h => zeroLoss T n b h / h) (u : Filter ℝ) (𝓝 (zeroCost T x v)) ∧
      IsLeast (zeroCosts T n b) (zeroCost T x v) := by
  let l := (u : Filter ℝ)
  have hp : ∀ᶠ h : ℝ in l, 0 < h := hl self_mem_nhdsWithin
  have ht : Tendsto (fun h : ℝ => h) l (𝓝 0) := tendsto_id.mono_left (hl.trans nhdsWithin_le_nhds)
  obtain ⟨a,ha⟩ := H.someCost
  obtain ⟨y,hy⟩ := selectEventually (H.feasible.filter_mono hl)
  obtain ⟨x,hx,hxy⟩ := compactLimit H.compact (y := y)
    (hy.mono fun _ h => level_subset_zero _ h.1)
  have ho : Old T n b 0 x := by
    have h1 := (ht.mul_const a).const_sub (best T n b 0)
    rw [zero_mul,sub_zero] at h1
    refine ⟨hx,le_antisymm (H.max hx) (le_of_tendsto_of_tendsto h1
      ((score_continuous T).continuousAt.tendsto.comp hxy) ?_)⟩
    filter_upwards [hy,(bound_cost H ha).filter_mono hl] with h he h2
    unfold zeroLoss at h2
    change best T n b 0 - h*a ≤ score T (y h)
    rw [he.2];linarith
  let z := fun h => y h - x
  let f := fun h : ℝ => h⁻¹ • z h
  have hz : Tendsto z l (𝓝 0) := by simpa [z] using hxy.sub_const x
  obtain ⟨M,hM⟩ := zero_bound H ho hl hz (hy.mono fun h he => by simpa [z])
  have hb : ∀ᶠ h in l, ‖f h‖ ≤ M := by
    filter_upwards [hp,hM] with h hh hm
    unfold f
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hh.le),inv_mul_le_iff₀ hh,mul_comm h]
    exact hm
  obtain ⟨v,hv⟩ := ultraLimit (u := u) hb
  have he : ∀ᶠ h in l, Old T n b h (x+h • f h) := by
    filter_upwards [hp,hy] with h hh h1
    rw [show h • f h = z h from smul_inv_smul₀ hh.ne' _,show x+z h = y h by simp [z]]
    exact h1
  have hv' : Launch n b x v := by
    refine ⟨limit_wall hp hv (he.mono fun _ h => level_subset_zero _ h.1),?_⟩
    intro i j hij heq
    apply ge_of_tendsto (((tendsto_pi_nhds.mp hv i).sub (tendsto_pi_nhds.mp hv j)).norm)
    filter_upwards [hp,he] with h hh h1
    exact (launch_of_feasible hh h1.1).2 i j hij heq
  have hm : Tendsto (fun h => zeroLoss T n b h / h) l (𝓝 (zeroCost T x v)) := by
    refine (cost_limit ht hp hv T x).congr' ?_
    filter_upwards [he] with h hh
    rw [ho.2,hh.2,zeroLoss]
  refine ⟨x,v,f,ho,hv',hv,he,hm,⟨⟨x,v,ho,hv',rfl⟩,?_⟩⟩
  intro r hr
  apply le_of_tendsto hm
  filter_upwards [hp,(bound_cost H hr).filter_mono hl] with h hh h1
  rwa [div_le_iff₀ hh,mul_comm r]

end Separation.Geometry
