import TaylorScore

/-! Reduction to linearized scores with explicit error budgets. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Filter Jump

variable {j : ℕ}

/-- The finite estimate used for the first-order model has 0.0002 of
slack before reaching the bound used by the choice lemma. -/
def FirstCurvature (p : Params j) : Prop :=
  ∃ c : ℝ, 4 ≤ c ∧ ∀ m : ℤ, Safe j m 40 → ∀ d : ℤ, Label (P j) (X j) m d →
    firstWeight p (m+X j) + firstWeight p (m-X j) - 2*firstWeight p m
      ≤ (22018/10000 - (d:ℝ))*c

theorem weight_transfer :
    ∀ᶠ j in atTop, ∀ p : Params j, FirstCurvature p → WeightBound p := by
  filter_upwards [firstWeight_error (by norm_num : (0:ℝ) < 1/5000)] with j he
  rintro p ⟨c,hc,h⟩
  refine ⟨c,hc,?_⟩
  intro m hm d hd
  linarith [h m hm d hd, weight_le p (m+X j),weight_le p (m-X j),he p m]

/-- This upper bound allows relabelling and square symmetries of a challenger.
Only equality of the scores is used here. -/
def FirstPair (p : Params j) (y : Config (population j)) (A : ℝ) : Prop :=
  ∃ y' : Config (population j), total y' = total y ∧ Close j A y' ∧
  ∃ m e : ℤ, 0 ≤ e ∧ Away (W j) m (e+45) ∧ Safe j m 80 ∧
    P j - 3*X j - e ≤ 2*m ∧ 2*m ≤ X j + e ∧
    (k j:ℝ) * (2 * work (ref j) y' - work (ref j) (p.points m) -
      work (ref j) (p.points (m+X j))) ≤ 1/50

theorem pair_transfer (A : ℝ) :
    ∀ᶠ j in atTop, ∀ (p : Params j) (y : Config (population j)),
      FirstPair p y A → PairBound p y := by
  filter_upwards [small_error A (1/100) (by norm_num : (0:ℝ) < 1/100)] with j h
  rintro p y ⟨y',he,hy,m,e,he',ha,hb,hv,hz,hs⟩
  refine ⟨m,e,he',ha,hb,hv,hz,?_⟩
  have h₁ := weight_le p m
  have h₂ := weight_le p (m+X j)
  unfold firstWeight firstOrder at h₁ h₂
  rw [← he]
  linarith [((h y' hy).2)]

theorem infinite_of_first_variations (A : ℝ)
    (est : ∀ᶠ j in atTop, ∃ p : Params j, FirstCurvature p ∧
      ∀ y, Above (spacing j p.u) y → FirstPair p y A) :
    {n : ℕ | 0 < J n}.Infinite := by
  apply infinite_of_estimates
  filter_upwards [est,weight_transfer,pair_transfer A] with j h h₁ h₂
  obtain ⟨p,hc,hp⟩ := h
  exact ⟨p,h₁ p hc,fun y hy => h₂ p y (hp y hy)⟩

end Separation.Square.InfiniteJumps.Grid
