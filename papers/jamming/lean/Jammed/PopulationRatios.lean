import Jammed.PopulationBoard

/-! # Checkerboard population ratios from the physical density -/

noncomputable section
namespace Jammed.Population.Entropy
open Filter Topology Board

def divisor (x : ℝ) := 39+3*x

def target (L x : ℝ) := (divisor x/2)*Real.pi/(4*L^2)

variable {x L : ℝ} {m k : ℕ → ℕ}

theorem divisor_pos (hx : 0 ≤ x) : 0 < divisor x := by unfold divisor; positivity

theorem target_band (hL : 0 < L) (hx : x ∈ Set.Icc (0:ℝ) 7) :
    target L x ∈ Set.Icc ((39/2)*Real.pi/(4*L^2)) (30*Real.pi/(4*L^2)) := by
  unfold target divisor
  constructor <;> apply div_le_div_of_nonneg_right _ (by positivity) <;>
    apply mul_le_mul_of_nonneg_right _ Real.pi_pos.le <;> linarith only [hx.1,hx.2]

private theorem sqrt_top : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_sqrt_mul zero_lt_one b] with n hn
  simpa only [one_mul] using hn

theorem index_ratios (hL : 0 < L) (hx : 0 ≤ x)
    (ht : Tendsto (fun n => density L n (m n)) atTop (𝓝 (target L x))) :
    Tendsto (fun n => (m n:ℝ)^2/n) atTop (𝓝 (2/divisor x)) ∧
    Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 0) := by
  have hd := divisor_pos hx
  let P := Real.pi / (4*L^2)
  have hP : 0 < P := by unfold P; positivity
  have hT : 0 < target L x := by unfold target; positivity
  have h₁ : Tendsto (fun n => P / density L n (m n)) atTop (𝓝 (2/divisor x)) := by
    rw [show 2/divisor x = P / target L x by unfold target P; field_simp]
    exact tendsto_const_nhds.div ht hT.ne'
  have h₂ := h₁.sqrt.sub (tendsto_const_nhds.div_atTop (a := 1/L) sqrt_top)
  rw [sub_zero] at h₂
  have h₃ : Tendsto (fun n : ℕ => (m n:ℝ)/Real.sqrt n) atTop
      (𝓝 (Real.sqrt (2/divisor x))) := by
    apply h₂.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hx' : 0 < point (1/L) n (m n) := by unfold point; positivity
    have he : P / density L n (m n) = (point (1/L) n (m n))^2 := by
      rw [density_eq hL hn]
      change P / (P / (point (1/L) n (m n))^2) = _
      field_simp
    rw [he,Real.sqrt_sq hx'.le,point,add_div,add_sub_cancel_right]
  constructor
  · have he := h₃.pow 2
    rw [Real.sq_sqrt (by positivity)] at he
    exact he.congr' (Eventually.of_forall fun n =>
      by rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg n)])
  · exact (h₃.div_atTop sqrt_top).congr' (Eventually.of_forall fun n =>
      by rw [div_div,← sq,Real.sq_sqrt (Nat.cast_nonneg n)])

private theorem full_estimate {j : ℕ} (hj : 3 ≤ j) :
    (j:ℝ)^2 ≤ 2*F j ∧ 2*(F j:ℝ) ≤ (j:ℝ)^2 + 4*j := by
  have hh := base_bound (show 2 ≤ j by omega)
  unfold base at hh
  exact ⟨by exact_mod_cast half_full (show 2 ≤ j by omega),
    by exact_mod_cast show 2*F j ≤ j^2+4*j by omega⟩

private theorem optional_count {j : ℕ} (hj : 3 ≤ j) :
    (H j:ℝ) = 2*(j:ℝ)^2-2*j+1-F j := by
  have he : (F j:ℝ)+Q j = (j:ℝ)^2 := by exact_mod_cast full_add_open j
  rw [H,Nat.cast_add,Nat.cast_pow,Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one]
  linarith only [he]

theorem site_ratios (hL : 0 < L) (hx : 0 ≤ x)
    (ht : Tendsto (fun n => density L n (m n)) atTop (𝓝 (target L x)))
    (hm : ∀ᶠ n in atTop, 3 ≤ m n) :
    Tendsto (fun n => (F (m n):ℝ)/n) atTop (𝓝 (1/divisor x)) ∧
    Tendsto (fun n => (H (m n):ℝ)/n) atTop (𝓝 (3/divisor x)) := by
  obtain ⟨ha,hb⟩ := index_ratios hL hx ht
  have hl := ha.div_const 2
  rw [show 2/divisor x/2 = 1/divisor x by ring] at hl
  have hu := hl.add (hb.const_mul 2)
  rw [mul_zero,add_zero] at hu
  have hf : Tendsto (fun n => (F (m n):ℝ)/n) atTop (𝓝 (1/divisor x)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
    · filter_upwards [hm,eventually_gt_atTop (0:ℕ)] with n h hn
      field_simp
      linarith only [(full_estimate h).1]
    · filter_upwards [hm,eventually_gt_atTop (0:ℕ)] with n h hn
      field_simp
      linarith only [(full_estimate h).2]
  have he := (((ha.const_mul 2).sub (hb.const_mul 2)).add
    (tendsto_const_nhds.div_atTop (a := (1:ℝ)) tendsto_natCast_atTop_atTop)).sub hf
  rw [show 2*(2/divisor x)-2*0+0-1/divisor x = 3/divisor x by ring] at he
  refine ⟨hf,he.congr' ?_⟩
  filter_upwards [hm] with n h
  rw [optional_count h]
  ring

theorem weight_ratios (hL : 0 < L) (hx : 0 ≤ x)
    (ht : Tendsto (fun n => density L n (m n)) atTop (𝓝 (target L x)))
    (hm : ∀ᶠ n in atTop, 3 ≤ m n ∧ base (m n) + k n = n) :
    Tendsto (fun n => H (m n)) atTop atTop ∧
    Tendsto (fun n => (k n:ℝ) / H (m n)) atTop (𝓝 x) := by
  obtain ⟨ha,hb⟩ := index_ratios hL hx ht
  obtain ⟨hf,hh⟩ := site_ratios hL hx ht (hm.mono fun _ he => he.1)
  have hd := divisor_pos hx
  have h₃ : 0 < 3/divisor x := by positivity
  constructor
  · apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    apply (hh.pos_mul_atTop h₃ tendsto_natCast_atTop_atTop).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact div_mul_cancel₀ _ (by positivity)
  have hk : Tendsto (fun n => (k n:ℝ) / n) atTop (𝓝 (x*(3/divisor x))) := by
    have he := (((ha.const_mul 16).add (hb.const_mul 4)).add (hf.const_mul 7)).const_sub 1
    have hlim : 1-(16*(2/divisor x)+4*0+7*(1/divisor x)) = x*(3/divisor x) := by
      field_simp
      unfold divisor
      ring
    rw [hlim] at he
    apply he.congr'
    filter_upwards [hm,eventually_gt_atTop (0:ℕ)] with n hi hn
    have hpop : 16*(m n:ℝ)^2 + 4*m n + 7*F (m n) + k n = n := by
      exact_mod_cast hi.2
    field_simp
    linarith only [hpop]
  have hq := hk.div hh h₃.ne'
  rw [mul_div_cancel_right₀ _ h₃.ne'] at hq
  apply hq.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ (by positivity : (n:ℝ) ≠ 0)]

end Jammed.Population.Entropy
