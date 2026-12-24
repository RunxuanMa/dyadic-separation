import Separation.Monomials

/-! # Persistence of a finite list of distinct regular real zeros -/
noncomputable section
namespace Separation.Quadratic
open Set Filter Topology
variable {X I J : Type*} {u : I → X → ℝ} {m : ℕ}


section
variable {Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {f g : X → Y} {x : X} {A B : X →L[ℝ] Y}

lemma persists (hx : f x = 0) (hf : HasStrictFDerivAt f A x) (ha : Function.Surjective A)
    (hg : HasStrictFDerivAt g B x) {U : Set X} (hu : U ∈ 𝓝 x) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ y ∈ U, f y = t • g y := by
  let G : ℝ × X → ℝ × Y := fun p => (p.1,f p.2 - p.1 • g p.2)
  have h1 := hasStrictFDerivAt_fst (𝕜 := ℝ) (p := ((0:ℝ),x))
  have h2 := hasStrictFDerivAt_snd (𝕜 := ℝ) (p := ((0:ℝ),x))
  have hd := h1.prodMk ((hf.comp ((0:ℝ),x) h2).sub (h1.smul (hg.comp ((0:ℝ),x) h2)))
  have he : Filter.map G (𝓝 ((0:ℝ),x)) = 𝓝 (G (0,x)) := by
    apply hd.map_nhds_eq_of_surj
    apply LinearMap.range_eq_top.mpr
    rintro ⟨a,y⟩
    obtain ⟨w,hw⟩ := ha (y+a • g x)
    refine ⟨(a,w),Prod.ext rfl ?_⟩
    change A w - ((0:ℝ) • B w + a • g x) = y
    rw [hw,zero_smul,zero_add,add_sub_cancel_right]
  have ht : Tendsto (fun t : ℝ => (t,(0:Y))) (𝓝[>] 0) (𝓝 (G (0,x))) := by
    have ht' : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa [G,hx] using ht'.prodMk_nhds (tendsto_const_nhds (x := (0:Y)))
  rw [← he] at ht
  have hU : Prod.snd ⁻¹' U ∈ 𝓝 ((0:ℝ),x) := continuous_snd.continuousAt.preimage_mem_nhds hu
  filter_upwards [ht (image_mem_map (m := G) hU)] with t h
  obtain ⟨⟨a,y⟩,hy,he⟩ := h
  change (a,f y-a • g y) = (t,0) at he
  obtain ⟨rfl,hh⟩ := Prod.mk.inj he
  exact ⟨y,hy,sub_eq_zero.mp hh⟩

theorem persists_distinct [Fintype J] (z : J → X) (hinj : Function.Injective z)
    (h : ∀ j, f (z j) = 0 ∧ ∃ A : X →L[ℝ] Y, HasStrictFDerivAt f A (z j) ∧ Function.Surjective A)
    (hg : ∀ x, ∃ B : X →L[ℝ] Y, HasStrictFDerivAt g B x) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ w : J → X, Function.Injective w ∧ ∀ j, f (w j) = t • g (w j) := by
  let U (j : J) := {y | ∀ k, j ≠ k → dist y (z j) < dist y (z k)}
  have hu (j) : U j ∈ 𝓝 (z j) := by
    apply eventually_all.mpr
    intro k
    by_cases hh : j = k
    · exact Eventually.of_forall fun _ h => (h hh).elim
    have hh' : dist (z j) (z j) < dist (z j) (z k) := by
      rwa [dist_self,dist_pos,hinj.ne_iff]
    exact ((continuous_id.dist (continuous_const (y := z j))).continuousAt.eventually_lt
      ((continuous_id.dist (continuous_const (y := z k))).continuousAt) hh').mono fun _ h _ => h
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j, ∃ y ∈ U j, f y = t • g y := by
    apply eventually_all.mpr
    intro j
    obtain ⟨hx,A,hf,ha⟩ := h j
    obtain ⟨B,hB⟩ := hg (z j)
    exact persists hx hf ha hB (hu j)
  filter_upwards [hp] with t ht
  choose w hw he using ht
  refine ⟨w,?_,he⟩
  intro j k hjk
  by_contra hn
  have h1 := hw j k hn
  rw [hjk] at h1
  exact (hw k j (Ne.symm hn)).not_ge h1.le

end

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype I]
lemma diagonal_strict (u : I → X →L[ℝ] ℝ) (x : X) :
    ∃ B : X →L[ℝ] (I → ℝ), HasStrictFDerivAt (fun y i => (u i y)^2) B x := by
  let B (i) := (u i x) • u i + (u i x) • u i
  refine ⟨ContinuousLinearMap.pi B,?_⟩
  apply (hasStrictFDerivAt_pi (φ := fun i y => (u i y)^2) (φ' := B)).mpr
  intro i
  simpa only [B,sq,← Pi.mul_def] using
    ((u i).hasStrictFDerivAt (x := x)).mul (u i).hasStrictFDerivAt

end Separation.Quadratic
