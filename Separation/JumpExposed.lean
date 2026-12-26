import Separation.JumpBudget

/-! # Supporting lines at jumps and continuous turns

For each slope we retain the earliest contact with an upper supporting
line on the entire closed observation interval. This lets us discard
turns lying strictly below its upper concave envelope.
-/
noncomputable section
namespace Separation.Square.Jump
open Geometry Distance Filter Topology Set
open scoped Classical
variable {n : ℕ} {t a m b p : ℝ}

/-- The intended use has `a < t < b`. -/
def exposed (n : ℕ) (a b t : ℝ) : Prop :=
  ∃ p : ℝ, ∀ x ∈ Icc a b, value n x - p*x ≤ value n t-p*t

def exposedWindow (n : ℕ) (A D : ℝ) (W : Set ℝ) :=
  {t | t ∈ W ∧ exposed n A D t}

def exposedPart (n : ℕ) (A D u v : ℝ) :=
  ∑ t ∈ (finiteTurns n).filter (fun t => t ∈ Ioo u v ∧ exposed n A D t),
    (leftRate n t - rightRate n t)

lemma exposed.restrict {u v : ℝ} (he : exposed n a b t) (hu : a ≤ u) (hv : v ≤ b) :
    exposed n u v t := by
  obtain ⟨p,hp⟩ := he
  exact ⟨p,fun _ hx => hp _ (Icc_subset_Icc hu hv hx)⟩

/-- The earliest point of support is interior if an interior value beats
both endpoints. At a continuous contact the left slope is strictly larger
than the slope of the line, and any finite right slope is at most that slope. -/
theorem exposed_first_max (hn : 2 ≤ n) (ha : 0 < a) (ham : a < m) (hmb : m < b)
    (hb : Room n b)
    (hu : value n a-p*a < value n m-p*m) (hv : value n b-p*b < value n m-p*m) :
    ∃ t ∈ Ioo a b, (∀ x ∈ Icc a b, value n x-p*x ≤ value n t-p*t) ∧
      (∀ x ∈ Icc a b, x < t → value n x-p*x < value n t-p*t) ∧
      (Event n t ∨ (Turn n t ∧ p < leftRate n t ∧ (vertical n t ∨ rightRate n t ≤ p))) := by
  obtain ⟨s,hs,hs'⟩ := hb
  have hab := ham.trans hmb
  have hf := hs'.mono (nested (ha.trans hab).le hs.le)
  have H := zero_eligible (Fin n) (by simpa using hn)
  let g := fun x => value n x - p*x
  have hc : UpperSemicontinuousOn (value n) (Icc a b) := by
    intro x hx c hxc
    have huc := (upper_semicontinuous H).mono (t := Icc a b) fun u hu =>
      ⟨(ha.trans_le hu.1).le,hf.mono (nested (ha.trans_le hu.1).le hu.2)⟩
    unfold value at hxc
    filter_upwards [huc x hx (2*c) (by linarith)] with r hr
    unfold value
    linarith
  have hg : UpperSemicontinuousOn g (Icc a b) := by
    simp only [g,sub_eq_add_neg]
    exact hc.add (continuous_const.mul continuous_id).neg.continuousOn.upperSemicontinuousOn
  obtain ⟨y,_,hy⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le)
    (continuous_const.mul continuous_id : Continuous (fun u => p*u)).continuousOn
  have hbd (x : ℝ) (hx : x ∈ Icc a b) : g x ≤ value n a - p*y := by
    have hax := H.antitone ha.le hx.1 (hf.mono (nested (ha.trans_le hx.1).le hx.2))
    exact sub_le_sub (div_le_div_of_nonneg_right hax (by norm_num)) (hy hx)
  obtain ⟨t,ht,hmax,hmin⟩ := first_max hg hbd ⟨ham.le,hmb.le⟩ hu hv
  refine ⟨t,ht,hmax,hmin,?_⟩
  by_cases he : Event n t
  · exact Or.inl he
  have ht' := ha.trans ht.1
  have hr : Room n t := ⟨b,ht.2,hf⟩
  obtain ⟨l,hd,hsup⟩ := left_support hn ht' hr
  have ht0 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  obtain ⟨h,h₀,h₁,h₂⟩ :=
    (hpos.and ((ht0.eventually_lt_const (sub_pos.mpr ht.1)).and hsup)).exists
  have hleft := hmin (t-h) ⟨by linarith,by linarith [ht.2]⟩ (by linarith)
  unfold g at hleft
  have hpl : p < l := (mul_lt_mul_iff_right₀ h₀).mp (by linarith only [hleft,h₂])
  have hq : ∀ᶠ h in 𝓝[>] (0:ℝ), quotient n t h ≤ p := by
    filter_upwards [hpos,ht0.eventually_lt_const (sub_pos.mpr ht.2)] with u hu' hv'
    have hright := hmax (t+u) ⟨by linarith [ht.1],by linarith⟩
    unfold g at hright
    exact (div_le_iff₀ hu').mpr (by linarith only [hright])
  have hright := right_alternative n t p hq
  have hT : Turn n t := ⟨ht',hr,continuous_of_no_event hn ht' hr he,l,hd,
    hright.imp_right fun ⟨r,hr',hlim⟩ => ⟨r,hr'.trans_lt hpl,hlim⟩⟩
  refine Or.inr ⟨hT,hpl.trans_eq hd.limUnder_eq.symm,?_⟩
  rcases hright with h|⟨r,hrp,hd'⟩
  · exact Or.inl ⟨hT,h⟩
  exact Or.inr (hd'.limUnder_eq.trans_le hrp)

/-- Downward turns with an upper supporting line on the full interval. -/
def exposedTurns (n : ℕ) (a b : ℝ) :=
  (turnsIn n a b).filter (exposed n a b)

lemma mem_exposedTurns : t ∈ exposedTurns n a b ↔
    t ∈ Ioo a b ∧ Turn n t ∧ exposed n a b t := by
  rw [exposedTurns,Finset.mem_filter,mem_turnsIn,and_assoc]

/-- Applied when the interval contains no exposed vertical turns. -/
def exposedLoss (n : ℕ) (a b : ℝ) :=
  ∑ t ∈ exposedTurns n a b, (leftRate n t - rightRate n t)

theorem exposed_slope_cover (hn : 2 ≤ n) (ha : 0 < a) (ham : a < m) (hmb : m < b)
    (hb : Room n b)
    (hj : ∀ t ∈ Ioo a b, exposed n a b t → ¬ Event n t)
    (hv : ∀ t ∈ Ioo a b, exposed n a b t → ¬ vertical n t)
    (hp : (value n b-value n m)/(b-m) < p)
    (hp' : p < (value n m-value n a)/(m-a)) :
    ∃ t ∈ exposedTurns n a b, rightRate n t ≤ p ∧ p < leftRate n t := by
  obtain ⟨t,ht,hmax,_,he⟩ := exposed_first_max (p := p) hn ha ham hmb hb
    (by linarith only [(lt_div_iff₀ (sub_pos.mpr ham)).mp hp'])
    (by linarith only [(div_lt_iff₀ (sub_pos.mpr hmb)).mp hp])
  have hex : exposed n a b t := ⟨p,hmax⟩
  obtain ⟨hT,hL,hR⟩ := he.resolve_left (hj t ht hex)
  exact ⟨t,mem_exposedTurns.mpr ⟨ht,hT,hex⟩,hR.resolve_left (hv t ht hex),hL⟩

/-- Only exposed finite downward turns are needed to pay for the difference
of adjacent secant slopes. Nonexposed jumps and turns are unconstrained. -/
theorem exposed_slope_loss_bound (hn : 2 ≤ n) (ha : 0 < a) (ham : a < m) (hmb : m < b)
    (hb : Room n b)
    (hj : ∀ t ∈ Ioo a b, exposed n a b t → ¬ Event n t)
    (hv : ∀ t ∈ Ioo a b, exposed n a b t → ¬ vertical n t) :
    (value n m-value n a)/(m-a) - (value n b-value n m)/(b-m) ≤
      exposedLoss n a b := by
  refine cover_length _ (rightRate n) (leftRate n) ?_
    (fun _ hp => exposed_slope_cover hn ha ham hmb hb hj hv hp.1 hp.2)
  intro t ht
  obtain ⟨hi,hT,hex⟩ := mem_exposedTurns.mp ht
  obtain ⟨l,hd,hr⟩ := hT.2.2.2
  obtain ⟨r,hrl,hd'⟩ := hr.resolve_left (fun h => hv _ hi hex ⟨hT,h⟩)
  exact hd'.limUnder_eq.trans_le (hrl.le.trans_eq hd.limUnder_eq.symm)

end Separation.Square.Jump
