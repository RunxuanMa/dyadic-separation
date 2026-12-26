import Jammed.AlphabetPose

/-! # From the contact cone to isolation and path rigidity

The finite-dimensional compactness argument is the fixed-rim analogue
of the normalized secant proof for the box. Sup norms are used only for
normalization. The inequalities use squared Euclidean distances.
-/

noncomputable section
namespace Jammed.Plane.Alphabet
open Filter Topology Metric

variable {S : Finset Pt}

private theorem limit_cone {u : ℕ → Pose S} {v : Pose S} {t : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 v)) (ht : Tendsto t atTop (𝓝 0))
    (hp : ∀ n, 0 < t n) (hf : ∀ n, Candidate S (original S + t n • u n)) :
    Cone S v := by
  constructor
  · intro i
    have he (n) : u n (anchor S i) = 0 := by
      have h := (hf n).rim i
      change rimAt i + t n • u n (anchor S i) = rimAt i at h
      have h' : t n • u n (anchor S i) = 0 := add_left_cancel (h.trans (add_zero _).symm)
      exact (smul_eq_zero.mp h').resolve_left (hp n).ne'
    exact tendsto_nhds_unique (tendsto_pi_nhds.mp hu (anchor S i)) (by simp [he])
  · intro p q hd
    have hne : p ≠ q := by rintro rfl; norm_num [dist2] at hd
    have h₁ : Continuous (fun w : Pose S => dot (p.val-q.val) (w p-w q)) := by
      unfold dot
      fun_prop
    have h₂ : Continuous (fun w : Pose S => dist2 (w p) (w q)) := by
      unfold dist2
      fun_prop
    have h := ((tendsto_const_nhds (x := (2 : ℝ))).mul ((h₁.tendsto v).comp hu)).add
      (ht.mul ((h₂.tendsto v).comp hu))
    have hl : 0 ≤ 2 * dot (p.val-q.val) (v p-v q) + 0 * dist2 (v p) (v q) := by
      apply ge_of_tendsto h
      refine Eventually.of_forall fun n => ?_
      have he := (hf n).sep p q hne
      rw [step_dist,hd,le_add_iff_nonneg_right] at he
      exact nonneg_of_mul_nonneg_right he (hp n)
    linarith only [hl]

theorem isolated_of_fixed (hf : Fixed S) : Isolated S := by
  by_contra hn
  have hc : original S ∈ closure {y | Candidate S y ∧ y ≠ original S} := by
    rw [mem_closure_iff_frequently]
    intro h
    apply hn
    filter_upwards [h] with y hy hfy
    exact by_contradiction fun he => hy ⟨hfy,he⟩
  obtain ⟨y,hy,hl⟩ := mem_closure_iff_seq_limit.mp hc
  let t (n : ℕ) := ‖y n - original S‖
  let u (n : ℕ) := (t n)⁻¹ • (y n-original S)
  have hp (n : ℕ) : 0 < t n := norm_pos_iff.mpr (sub_ne_zero.mpr (hy n).2)
  have hu (n : ℕ) : u n ∈ sphere 0 1 := by
    rw [mem_sphere,dist_zero_right]
    exact (norm_smul_of_nonneg (inv_nonneg.mpr (hp n).le) _).trans (inv_mul_cancel₀ (hp n).ne')
  have ht : Tendsto t atTop (𝓝 0) := by
    simpa [t] using (hl.sub (tendsto_const_nhds (x := original S))).norm
  have hcan (n : ℕ) : Candidate S (original S + t n • u n) := by
    dsimp only [u]
    rw [smul_inv_smul₀ (hp n).ne',add_comm,sub_add_cancel]
    exact (hy n).1
  obtain ⟨v,hv,f,hf',hv'⟩ := (isCompact_sphere (0 : Pose S) 1).tendsto_subseq hu
  have hh := limit_cone hv' (ht.comp hf'.tendsto_atTop)
    (fun n => hp (f n)) (fun n => hcan (f n))
  rw [cone_zero hf hh,mem_sphere,dist_self] at hv
  exact zero_ne_one hv

/-- Separation from all other feasible positions forces every continuous
motion, including one with no initial derivative, to be constant. -/
theorem still_of_isolated (hi : Isolated S) : Still S := by
  intro d hd x hx h₀ hcan t ht
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hi
  have hc := isPreconnected_Icc.image x hx
  let u := ball (original S) ε
  let v := ({original S} : Set (Pose S))ᶜ
  have him : original S ∈ x '' Set.Icc 0 d := ⟨0,⟨le_rfl,hd.le⟩,h₀⟩
  have hu : original S ∈ u := mem_ball_self hε
  have hsub : x '' Set.Icc 0 d ⊆ u ∪ v := by
    intro y _
    by_cases hy : y = original S
    · exact .inl (hy.symm ▸ hu)
    · exact .inr hy
  by_contra hn
  obtain ⟨_,⟨s,hs,rfl⟩,ha,hb⟩ := hc u v isOpen_ball isClosed_singleton.isOpen_compl
    hsub ⟨_,him,hu⟩ ⟨_,⟨t,ht,rfl⟩,hn⟩
  exact hb (hball ha (hcan s hs))

end Jammed.Plane.Alphabet
