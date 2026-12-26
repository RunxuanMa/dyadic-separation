import Separation.JumpBudget

/-! # Separate bounds for jumps, vertical right tangents and finite slope losses

The alternatives concern the true square optimum. Slopes are measured for
the unordered score as a function of unscaled spacing.
-/
noncomputable section
namespace Separation.Square.Jump
open JumpMesh Filter Set Topology

private lemma local_cost {n : ℕ} {ρ M C κ l : ℝ} (hn : 0 < n)
    (hρ : 0 < ρ) (hM : 0 < M) (hM' : 8*C ≤ κ*M^2)
    (he : κ*(M/root n)^2 ≤ 4*(C/Real.sqrt n) +
      2*(M/root n)*step ρ n*l/(n:ℝ)^2) :
    κ*M/(4*Real.sqrt ρ)*(n:ℝ)^2*root n ≤ l := by
  have hr : 0 < root n := by unfold root; positivity
  have hs : 0 < Real.sqrt n := by positivity
  have hs' : (root n)^2 = Real.sqrt n := Real.sq_sqrt hs.le
  rw [div_pow, hs', step] at he
  have hp : 0 < 2*(M/root n)*(Real.sqrt ρ / Real.sqrt n)/(n:ℝ)^2 := by positivity
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = κ*M^2/(2*Real.sqrt n) := by field_simp; ring
    _ ≤ _ := by
      have ht : 8*C/Real.sqrt n ≤ κ*M^2/Real.sqrt n :=
        div_le_div_of_nonneg_right hM' hs.le
      rw [div_mul_eq_mul_div,show κ*M^2/(2*Real.sqrt n) = (κ*M^2/Real.sqrt n)/2 by ring]
      rw [← mul_div_assoc κ] at he
      rw [mul_div_assoc 8] at ht
      linarith only [ht,he]

private lemma windows {a b d w : ℝ} (hd : 0 < d) (hw : 0 < w)
    {r : ℕ} (hr : (r:ℝ) ≤ (b-a)/(2*w)) :
    ∃ x : Fin r → ℝ, (∀ i, a ≤ x i-w ∧ x i+w ≤ b) ∧
      Pairwise (fun i j => Disjoint (Ioo ((x i-w)*d) ((x i+w)*d))
        (Ioo ((x j-w)*d) ((x j+w)*d))) := by
  let x (i : Fin r) := a+(2*(i.val:ℝ)+1)*w
  refine ⟨x,fun i => ⟨?_,?_⟩,?_⟩
  · unfold x
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) hw.le]
  · have hi : (i.val:ℝ)+1 ≤ r := by exact_mod_cast i.isLt
    unfold x
    linarith [mul_le_mul_of_nonneg_right hi hw.le, (le_div_iff₀ (by positivity)).mp hr]
  · have order (i j : Fin r) (h : i < j) : (x i+w)*d ≤ (x j-w)*d := by
      apply mul_le_mul_of_nonneg_right _ hd.le
      have hi : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
      unfold x
      linarith [mul_le_mul_of_nonneg_right hi hw.le]
    intro i j h
    apply Set.disjoint_left.mpr
    intro y hy₁ hy₂
    rcases lt_or_gt_of_ne h with h'|h'
    · exact (not_lt_of_ge (order i j h')) (hy₂.1.trans hy₁.2)
    · exact (not_lt_of_ge (order j i h')) (hy₁.1.trans hy₂.2)

/-- Finite slope losses are discounted by n^(9/4), without counting
the number of finite turns. Vertical turns are counted separately. -/
theorem weighted_lower_bound :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      c*root n ≤ (J n:ℝ) + (V n:ℝ) + L n / (B*(n:ℝ)^2*root n) := by
  obtain ⟨ρ,hd⟩ := density_exists
  have hρ := hd.1
  obtain ⟨a,κ,C,_,ha,hκ,hC,he⟩ := loss_barrier hd
  obtain ⟨b,hab,hb⟩ := exists_between ha
  let M := Real.sqrt (8*C/κ)
  have hM : 0 < M := by unfold M; positivity
  have hM' : 8*C ≤ κ*M^2 := by
    unfold M
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hκ.ne']
  let q := (b-a)/(2*M)
  have hq : 0 < q := by unfold q; have := sub_pos.mpr hab; positivity
  refine ⟨q/2,κ*M/(4*Real.sqrt ρ),by positivity,by positivity,?_⟩
  filter_upwards [he,eventually_gt_atTop 0,root_top.eventually (eventually_ge_atTop (2/q))]
    with n h hn hbig
  have hr : 0 < root n := by unfold root; positivity
  let r := ⌊q*root n⌋₊
  have hrl : q/2*root n ≤ (r:ℝ) := by
    have hx : q*root n < (r:ℝ)+1 := Nat.lt_floor_add_one _
    linarith [(div_le_iff₀ hq).mp hbig]
  have hru : (r:ℝ) ≤ (b-a)/(2*(M/root n)) := by
    have hx : (r:ℝ) ≤ q*root n := Nat.floor_le (by positivity)
    apply hx.trans_eq
    unfold q
    field_simp
  obtain ⟨x,hx,hs⟩ := windows (step_pos hρ hn) (by positivity) hru
  apply hrl.trans
  refine interval_budget (by positivity) hs ?_
  intro i hj hv
  apply local_cost hn hρ hM hM'
  exact h (x i) (M/root n) (by positivity) (hx i).1 ((hx i).2.trans_lt hb) hj hv

/-- At each sufficiently large population at least one of the three
mechanisms is large, with a single absolute constant. -/
theorem jump_trichotomy :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c*(n:ℝ)^((1:ℝ)/4) ≤ J n ∨ c*(n:ℝ)^((1:ℝ)/4) ≤ V n ∨
      c*(n:ℝ)^2*Real.sqrt n ≤ L n := by
  obtain ⟨c,B,hc,hB,he⟩ := weighted_lower_bound
  refine ⟨min (c/3) (c/3*B),by positivity,?_⟩
  filter_upwards [he,eventually_gt_atTop 0] with n h hn
  have hr : 0 < root n := by unfold root; positivity
  rw [← root_eq]
  by_contra! hh
  have hj := hh.1.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)
  have hv := hh.2.1.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)
  have hl : L n / (B*(n:ℝ)^2*root n) < c/3*root n := by
    rw [div_lt_iff₀ (by positivity)]
    calc
      _ < _ := hh.2.2
      _ ≤ c/3*B*(n:ℝ)^2*Real.sqrt n := by
        gcongr
        exact min_le_right _ _
      _ = _ := by
        rw [show Real.sqrt n = (root n)^2 from
          (Real.sq_sqrt (Real.sqrt_nonneg (n:ℝ))).symm]
        ring
  linarith only [h,hj,hv,hl]

/-- Even arbitrarily many finite turns are compatible with this
sufficient criterion for arbitrarily many genuine jumps. -/
theorem jumps_of_small_losses
    (hs : ∀ δ : ℝ, 0 < δ → ∃ᶠ n : ℕ in atTop,
      (V n:ℝ) < δ*(n:ℝ)^((1:ℝ)/4) ∧ L n < δ*(n:ℝ)^2*Real.sqrt n) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in atTop, c*(n:ℝ)^((1:ℝ)/4) ≤ J n := by
  obtain ⟨c,hc,he⟩ := jump_trichotomy
  refine ⟨c,hc,?_⟩
  exact ((hs c hc).and_eventually he).mono fun _ h =>
    h.2.resolve_right (not_or.mpr ⟨h.1.1.not_ge,h.1.2.not_ge⟩)

end Separation.Square.Jump
