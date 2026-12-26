import PairCost

/-! Strict local comparison on every fixed multiple of the cubic displacement scale. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Filter Jump
variable {j : ℕ}

theorem close_pair (A : ℝ) :
    ∀ᶠ j in atTop, ∀ (p : Params j) (y : Config (population j)),
    Above (spacing j p.u) y → Close j A y → PairBound p y := by
  let B := max 100 A
  have hb : 100 ≤ B := le_max_left _ _
  filter_upwards [eventually_ge_atTop 3,ordered_eventually B,challenger_cheap hb,
    pair_transfer B] with j hj ho hc ht
  intro p y hy ha
  have hl : Close j B y := fun i => (ha i).trans (le_max_right _ _)
  obtain ⟨f,hf⟩ := reads_exist hj p y
  have hh := hc p f (hf.challenger hj hy (ho y hl) hb hl)
  exact ht p y (hh.first hj (strict_inside hy) rfl hl (hf.realizes hj))

/-- A genuine quantitative exclusion for all challengers in this neighborhood. -/
theorem local_advantage (A : ℝ) :
    ∀ᶠ j in atTop, ∀ (p : Params j) (y : Config (population j)),
    Above (spacing j p.u) y → Close j A y →
    ∃ l, Duplicate (P j) (X j) l ∧ Fits (spacing j p.u) (p.points l) ∧
      target j ≤ total (p.points l) - total y := by
  filter_upwards [eventually_ge_atTop 3,weightBound,close_pair A] with j hj hw ht
  intro p y hy hc
  obtain ⟨l,hl,ha⟩ := improve hj p (hw p) (ht p y hy hc)
  exact ⟨l,hl,p.fits hj hl,ha⟩

/-- Only the geometric step. A relabeling and a square symmetry suffice.
The definition also allows replacement by a higher-scoring close competitor. -/
def MatchedAt (p : Params j) (A : ℝ) : Prop :=
  ∀ y : Config (population j), Above (spacing j p.u) y →
    ∃ y' : Config (population j), Above (spacing j p.u) y' ∧
      Close j A y' ∧ total y ≤ total y'

theorem event_of_matching (A : ℝ) :
    ∀ᶠ j in atTop, ∀ p : Params j, MatchedAt p A →
    Event (population j) (spacing j p.u) ∧
      target j ≤ drop (population j) (spacing j p.u) := by
  filter_upwards [eventually_ge_atTop 3,local_advantage A] with j hj hh
  intro p h
  obtain ⟨ht,hr⟩ := p.interior hj
  apply event_of_advantage (by have := population_lower j; omega) ht hr (target_pos j)
  intro y hy
  obtain ⟨y',hy',hc,he⟩ := h y hy
  obtain ⟨l,_,hf,hs⟩ := hh p y' hy' hc
  exact ⟨p.points l,hf,by linarith⟩

def Matching : Prop :=
  ∃ A : ℝ, ∃ᶠ j in atTop, ∃ p : Params j, MatchedAt p A

theorem infinite_of_matching (h : Matching) : {n : ℕ | 0 < J n}.Infinite := by
  obtain ⟨A,ha⟩ := h
  intro hf
  obtain ⟨b,hb⟩ := hf.bddAbove
  obtain ⟨j,⟨p,hp⟩,hj,he⟩ := (ha.and_eventually
    ((eventually_ge_atTop b).and (event_of_matching A))).exists
  have hm : population j ≤ b := hb (J_pos.mpr ⟨_,(he p hp).1⟩)
  have := population_lower j
  omega

end Separation.Square.InfiniteJumps.Grid
