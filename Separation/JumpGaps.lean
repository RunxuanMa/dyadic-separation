import Separation.JumpGrowth

/-! # How tightly continuous turns must be spaced if genuine jumps are rare

The interval may depend on n. The condition involves no information about
the number of turns outside that interval.
-/
noncomputable section
namespace Separation.Square.Jump
open JumpWeights JumpMesh Filter Set Topology

def turnFree (n : ℕ) (d a b : ℝ) : Prop :=
  ∀ x ∈ Ioo a b, ¬ Turn n (x*d)

def localJ (n : ℕ) (d a b : ℝ) : ℕ :=
  {x | x ∈ Ioo a b ∧ Event n (x*d)}.ncard

lemma observed_eq (n : ℕ) {d a b : ℝ} (h : turnFree n d a b) :
    (observed n d a b).ncard = localJ n d a b := by
  unfold localJ
  apply congrArg Set.ncard
  ext x
  exact ⟨fun hx => ⟨hx.1,Or.resolve_right hx.2 (h x hx.1)⟩,
    fun hx => ⟨hx.1, Or.inl hx.2⟩⟩

theorem localJ_le (n : ℕ) {d a b : ℝ} (hd : 0 < d) :
    localJ n d a b ≤ J n := by
  have hi : Function.Injective (fun s : ℝ => s*d) := fun _ _ hh => mul_right_cancel₀ hd.ne' hh
  unfold localJ J
  rw [← ncard_image_of_injective _ hi]
  apply ncard_le_ncard _ (event_finite n)
  rintro _ ⟨x,hx,rfl⟩
  exact hx.2

/-- On any turn-free subinterval (a,b) of a common dense regime, a
length-dependent lower bound counts genuine jumps inside that interval.
A moving window can shrink to zero and still force many jumps. -/
theorem gap_bound {ρ : ℝ} (hd : Density ρ) :
    ∃ A c : ℝ, 0 < A ∧ A < 1 ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ a b, A ≤ a → a < b → b < 1 → turnFree n (step ρ n) a b →
        c*(b-a)*(n:ℝ)^((1:ℝ)/4) ≤ (localJ n (step ρ n) a b:ℝ)+1 := by
  obtain ⟨s₀,k,h₀,h₁,hk,hc⟩ := benchmark_bend
  obtain ⟨A,hA,hA'⟩ := exists_between h₁
  have hA₀ := h₀.trans hA
  have hC : 0 < approxConstant ρ A := by unfold approxConstant;positivity
  refine ⟨A,Real.sqrt k/(4*Real.sqrt (approxConstant ρ A)),hA₀,hA',by positivity,?_⟩
  filter_upwards [eventually_small hd.1,eventually_ge_atTop 2,hc] with n hs hn h
  intro a b ha hab hb hf
  have hn₀ : 0 < n := by omega
  have hh := square_error_floor hn (step_pos hd.1 hn₀) (hA₀.trans_le ha) hab
    (density_room hd hn₀ ((hA₀.trans_le ha).trans hab) hb)
    (h a b (hA.trans_le ha) hb)
    (fun _ hx => approximation hd hn hs hA₀ (ha.trans hx.1) (hx.2.trans_lt hb))
  rw [observed_eq n hf] at hh
  rw [← root_eq,div_mul_eq_mul_div]
  exact root_bound hk hC hn₀ hh

/-- A sufficient test for unbounded J even if K is much larger than n^(1/4). -/
theorem jumps_of_long_gaps {ρ : ℝ} (hd : Density ρ)
    (hg : ∀ A : ℝ, 0 < A → A < 1 → ∀ M : ℝ,
      ∃ᶠ n : ℕ in atTop, ∃ a b, A ≤ a ∧ a < b ∧ b < 1 ∧ turnFree n (step ρ n) a b ∧
        M < (b-a)*(n:ℝ)^((1:ℝ)/4)) :
    ∀ m : ℕ, ∃ n ≥ m, m < J n := by
  obtain ⟨A,c,hA,hA',hc,he⟩ := gap_bound hd
  intro m
  obtain ⟨n,⟨a,b,ha,hab,hb,hf,hbig⟩,hn,hn',hu⟩ :=
    ((hg A hA hA' (((m:ℝ)+1)/c)).and_eventually
      ((eventually_ge_atTop m).and ((eventually_gt_atTop 0).and he))).exists
  have hj := hu a b ha hab hb hf
  have h' : (m:ℝ) < localJ n (step ρ n) a b := by linarith [(div_lt_iff₀ hc).mp hbig]
  exact ⟨n,hn,lt_of_lt_of_le (by exact_mod_cast h') (localJ_le _ (step_pos hd.1 hn'))⟩

end Separation.Square.Jump
