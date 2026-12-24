import Separation.TrapezoidComparison

/-! # The global trapezoid optimum and its fourth-root remainder -/
noncomputable section
namespace Separation.Trapezoid
open Geometry Distance Square Filter Topology
open scoped Classical
variable {x : Triple} {t h : ℝ} {p q r : Plane}


def rise (h : ℝ) := Real.sqrt ((1+h)^2 - 1)
def slide (h : ℝ) := Real.sqrt (2*rise h)
def diagonal (h : ℝ) := Real.sqrt (1+(1-slide h)^2)
def formula (h : ℝ) := 2*(1+h)+diagonal h

lemma parameters :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Params (1+h) (rise h) (slide h) (diagonal h) := by
  have hz : Continuous slide := by unfold slide rise;fun_prop
  have h0 : slide 0 < 1/10 := by norm_num [slide,rise]
  filter_upwards [self_mem_nhdsWithin,
    (hz.continuousAt.eventually_lt continuousAt_const h0).filter_mono nhdsWithin_le_nhds] with h hh he
  have hh' : 0 < h := hh
  have ht : 0 < (1+h)^2 - 1 := by nlinarith
  have ha : 0 < rise h := Real.sqrt_pos.mpr ht
  refine ⟨by linarith,ha,Real.sqrt_pos.mpr (by positivity : 0 < 2 * rise h),he.le,?_,?_,?_,?_⟩
  · rw [rise,Real.sq_sqrt ht.le]
    ring
  · rw [slide,Real.sq_sqrt (by positivity)]
  · rw [diagonal,Real.sq_sqrt (by positivity)]
  unfold diagonal
  positivity

lemma converges : Tendsto formula (𝓝[>] 0) (𝓝 (total base)) := by
  have hc : Continuous formula := by unfold formula diagonal slide rise;fun_prop
  have h0 : formula 0 = total base := by norm_num [base_score,formula,diagonal,slide,rise]
  exact h0 ▸ ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)

lemma near_base {u : Filter ℝ} {y : ℝ → Triple} (hy : Tendsto y u (𝓝 base)) :
    ∀ᶠ h in u, Near (y h) := by
  have coord (i : Fin 3) (j : Fin 2) :
      Tendsto (fun h => y h i j) u (𝓝 (base i j)) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) j).tendsto _).comp
      (tendsto_pi_nhds.mp hy i)
  exact ((coord 0 0).eventually_lt_const (by norm_num)).and
    (((coord 0 1).eventually_lt_const (by norm_num)).and
    (((coord 1 0).eventually_const_lt (by norm_num)).and
    (((coord 1 1).eventually_lt_const (by norm_num)).and
    (((coord 2 0).eventually_lt_const (by norm_num)).and
      ((coord 2 1).eventually_const_lt (by norm_num))))))

lemma global_compare (u : Ultrafilter ℝ) (hl : (u : Filter ℝ) ≤ 𝓝[>] 0) :
    ∀ᶠ h in (u : Filter ℝ), ∀ x, feasible (1+h) x → formula h ≤ total x →
      Orbit x (trial (rise h) (slide h)) := by
  by_contra hn
  have bad := Ultrafilter.eventually_not.mpr hn
  push_neg at bad
  obtain ⟨y,hy⟩ := selectEventually bad
  have hk : ∀ᶠ h in (u : Filter ℝ), y h ∈ levelAt N B 0 :=
    hy.mono fun _ h => ⟨by simp,fun i => inside_iff.mp (h.1.1 i).1⟩
  obtain ⟨x,hx,ht⟩ := compactLimit (u := u) (y := y) (square_compact _) hk
  have hcont : Continuous total := (score_continuous _).div_const _
  have hscore : total base ≤ total x := le_of_tendsto_of_tendsto (converges.mono_left hl)
    ((hcont.tendsto _).comp ht) (hy.mono fun _ h => h.2.1)
  have hfeas : feasible 1 x := by
    constructor
    · intro i
      have hlin (j : Fin 2) : Tendsto (fun h => y h i j) (u : Filter ℝ) (𝓝 (x i j)) :=
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) j).tendsto _).comp (tendsto_pi_nhds.mp ht i)
      exact ⟨inside_iff.mpr (hx.2 i),le_of_tendsto ((hlin 0).add ((hlin 1).div_const 2))
        (hy.mono fun _ h => (h.1.1 i).2)⟩
    intro i j hij
    have hp : ∀ᶠ h : ℝ in (u : Filter ℝ), 0 < h := hl self_mem_nhdsWithin
    apply ge_of_tendsto (((tendsto_pi_nhds.mp ht i).sub (tendsto_pi_nhds.mp ht j)).norm)
    filter_upwards [hp,hy] with h hh he using (le_add_of_nonneg_right hh.le).trans (he.1.2 i j hij)
  obtain ⟨e,he⟩ := (plateau le_rfl one_pos).2 x hfeas hscore
  let z := fun a => y a ∘ e.symm
  have hz : Tendsto z (u : Filter ℝ) (𝓝 base) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa [z,he] using tendsto_pi_nhds.mp ht (e.symm i)
  obtain ⟨h,⟨⟨hf,hs,hn⟩,hp⟩,hd⟩ := ((hy.and (parameters.filter_mono hl)).and (near_base hz)).exists
  have ha : feasible (1+h) (z h) := ⟨fun i => hf.1 _,fun i j hij => hf.2 _ _ (e.symm.injective.ne hij)⟩
  have eq := compare hp ha hd (hs.trans_eq (reindex (y h) e.symm).symm)
  apply hn
  refine ⟨e,?_⟩
  rw [← eq]
  funext i
  simp [z]

theorem global_optimum :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Optimal (1+h) (trial (rise h) (slide h)) ∧ optimum (1+h) = formula h := by
  have hall : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x, feasible (1+h) x → formula h ≤ total x →
      Orbit x (trial (rise h) (slide h)) := by
    apply (tendsto_principal (f := id) (s := {h | ∀ x, feasible (1+h) x → formula h ≤ total x →
      Orbit x (trial (rise h) (slide h))})).mp
    exact (tendsto_iff_ultrafilter _ _ _).mpr fun u hu => tendsto_principal.mpr (global_compare u hu)
  filter_upwards [parameters,hall] with h hp ha
  obtain ⟨hf,he⟩ := hp.realized
  have ho : Optimal (1+h) (trial (rise h) (slide h)) := ⟨hf,fun x hx hs => ha x hx (he.ge.trans hs)⟩
  exact ⟨ho,ho.value.trans he⟩

theorem initial_value (ht : t ≤ 1) : optimum t = 2+Real.sqrt 2 := by
  rw [← base_score]
  apply IsGreatest.csSup_eq
  refine ⟨⟨base,base_feasible ht,rfl⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (square_bound hx.1).1


lemma radial_error {a : ℝ} (hh : 0 < h) (hl : h ≤ 1) (ha : 0 < a)
    (he : (1+h)^2 = 1+a^2) :
    a ≤ 2 * Real.sqrt h ∧ h ≤ Real.sqrt h ∧
      0 ≤ Real.sqrt a - Real.sqrt (Real.sqrt (2*h)) ∧
      Real.sqrt a - Real.sqrt (Real.sqrt (2*h)) ≤ Real.sqrt h := by
  have h1 := Real.sq_sqrt hh.le
  have hp := Real.sqrt_nonneg h
  have h2 := Real.sq_sqrt (show 0 ≤ 2*h by positivity)
  have hn := Real.sqrt_nonneg (2*h)
  have ht : Real.sqrt (2*h) ≤ a := by nlinarith
  have hm : a ≤ Real.sqrt (2*h) + h := by nlinarith
  have hb := Real.sqrt_le_sqrt ht
  refine ⟨by nlinarith,by nlinarith,sub_nonneg.mpr hb,?_⟩
  have hb' := sub_nonneg.mpr hb
  nlinarith only [Real.sq_sqrt ha.le,Real.sq_sqrt hn,h1,hp,hm,
    mul_nonneg hb' (Real.sqrt_nonneg (Real.sqrt (2*h)))]

lemma diag_error {a c d t : ℝ} (H : Params t a c d) :
    0 ≤ d - (Real.sqrt 2 - Real.sqrt a) ∧ d - (Real.sqrt 2 - Real.sqrt a) ≤ a := by
  have hc := H.hc
  have ha := H.ha
  have ha' : a ≤ 1 := by nlinarith [H.eq2,H.small]
  have hs := Real.sq_sqrt ha.le
  have ht := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hu : Real.sqrt 2 * Real.sqrt a = c := by
    apply (sq_eq_sq₀ (by positivity) hc.le).mp
    rw [mul_pow,hs,ht,H.eq2]
  have hm := sub_nonneg.mpr (Real.sqrt_le_sqrt (show a ≤ 2 by linarith))
  have hd : 1 ≤ d := by nlinarith [H.hd,H.diag,sq_nonneg (1-c)]
  have he : d^2 - (Real.sqrt 2 - Real.sqrt a)^2 = a := by
    linarith [H.diag,H.eq2]
  have hq : 0 ≤ d - (Real.sqrt 2 - Real.sqrt a) := by nlinarith only [hd,he,ha,hm]
  exact ⟨hq,by linarith [mul_nonneg hq (add_nonneg (sub_nonneg.mpr hd) hm)]⟩

theorem quartic_error :
    ∀ᶠ h : ℝ in 𝓝[>] 0, |optimum 1 - optimum (1+h) - (2:ℝ)^(1/4:ℝ) * h^(1/4:ℝ)| ≤
      4 * Real.sqrt h := by
  filter_upwards [parameters,global_optimum,self_mem_nhdsWithin,
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with h hp ho hh hl
  have h0 : 0 < h := hh
  have h1 : h < 1 := hl
  have he : (2:ℝ)^(1/4:ℝ) * h^(1/4:ℝ) = Real.sqrt (Real.sqrt (2*h)) := by
    rw [← Real.mul_rpow (by norm_num) h0.le,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity)]
    norm_num
  rw [initial_value le_rfl,ho.2,formula,he]
  obtain ⟨ha,hb,hc,hd⟩ := radial_error h0 h1.le hp.ha hp.eq1
  obtain ⟨hl₁,hl₂⟩ := diag_error hp
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Separation.Trapezoid
