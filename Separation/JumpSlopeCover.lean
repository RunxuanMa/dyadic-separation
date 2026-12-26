import Separation.JumpGlue
import Separation.JumpCount

/-! # Slopes covered by the singularities of the square optimum

Every slope strictly between the two adjacent secants is witnessed by a
jump or by a downward turn straddling that slope. If there is neither a
jump nor a vertical right tangent, the total finite slope loss dominates
the difference of the secants.
-/
noncomputable section
namespace Separation.Square.Jump
open Geometry Distance Filter Topology Set
open scoped Classical
variable {n : ℕ} {t a m b p : ℝ}

/-- The peak selected for each slope lies strictly inside the observation
window. Both difference quotients have the same orientation. -/
theorem slope_cover (hn : 2 ≤ n) (ha : 0 < a) (ham : a < m) (hmb : m < b)
    (hb : Room n b)
    (hp : (value n b-value n m)/(b-m) < p)
    (hp' : p < (value n m-value n a)/(m-a)) :
    ∃ t ∈ Ioo a b, Event n t ∨ (Turn n t ∧
      ∃ l : ℝ, p < l ∧ Tendsto (quotient n t) (𝓝[<] 0) (𝓝 l) ∧
        (Tendsto (quotient n t) (𝓝[>] 0) atBot ∨
          ∃ r : ℝ, r ≤ p ∧ Tendsto (quotient n t) (𝓝[>] 0) (𝓝 r))) := by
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
  have hu : g a < g m := by unfold g; linarith only [(lt_div_iff₀ (sub_pos.mpr ham)).mp hp']
  have hv : g b < g m := by unfold g; linarith only [(div_lt_iff₀ (sub_pos.mpr hmb)).mp hp]
  obtain ⟨t,ht,hmax,hmin⟩ := first_max hg hbd ⟨ham.le,hmb.le⟩ hu hv
  refine ⟨t,ht,?_⟩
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
  refine Or.inr ⟨⟨ht',hr,continuous_of_no_event hn ht' hr he,l,hd,?_⟩,l,hpl,hd,hright⟩
  exact hright.imp_right fun ⟨r,hr',hlim⟩ => ⟨r,hr'.trans_lt hpl,hlim⟩

/-- Finite interval cover bound by removing an interval that reaches the
left endpoint. No measure-theoretic assumptions enter this estimate. -/
private lemma cover_length {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (h : ∀ i ∈ s, u i ≤ v i)
    (hc : ∀ p ∈ Ioo a b, ∃ i ∈ s, u i ≤ p ∧ p < v i) :
    b-a ≤ ∑ i ∈ s, (v i-u i) := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    by_cases hab : a < b
    · have he : ∀ᶠ p in 𝓝[>] a, ∀ i ∈ s, a < u i → p < u i := by
        refine (eventually_all_finset s).mpr fun i _ => ?_
        by_cases h' : a < u i
        · exact (eventually_nhdsWithin_of_eventually_nhds
            (eventually_lt_nhds h')).mono fun _ ht _ => ht
        exact Eventually.of_forall fun _ hi => (h' hi).elim
      have ho : ∀ᶠ p in 𝓝[>] a, p ∈ Ioo a b :=
        (show ∀ᶠ p in 𝓝[>] a, a < p from self_mem_nhdsWithin).and
          (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hab))
      obtain ⟨p,hp,he'⟩ := (ho.and he).exists
      obtain ⟨i,hi,h1,h2⟩ := hc p hp
      have hu : u i ≤ a := le_of_not_gt fun h' => h1.not_gt (he' i hi h')
      have hc' (x : ℝ) (hx : x ∈ Ioo (v i) b) :
          ∃ j ∈ s.erase i, u j ≤ x ∧ x < v j := by
        obtain ⟨j,hj,hxj,hy⟩ := hc x ⟨(hp.1.trans h2).trans hx.1,hx.2⟩
        exact ⟨j,Finset.mem_erase.mpr ⟨fun heq => hx.1.not_ge (heq ▸ hy.le),hj⟩,hxj,hy⟩
      have hs := ih _ (Finset.erase_ssubset hi) (fun j hj => h j (Finset.mem_of_mem_erase hj)) hc'
      rw [← Finset.add_sum_erase s _ hi]
      linarith only [hu,hs]
    exact le_trans (sub_nonpos.mpr (le_of_not_gt hab))
      (Finset.sum_nonneg fun i hi => sub_nonneg.mpr (h i hi))

/-- Downward turns in the open spacing window, with no endpoint term. -/
def turnsIn (n : ℕ) (a b : ℝ) : Finset ℝ :=
  ((turn_finite n).inter_of_right (Ioo a b)).toFinset

lemma mem_turnsIn : t ∈ turnsIn n a b ↔ t ∈ Ioo a b ∧ Turn n t :=
  Set.Finite.mem_toFinset _

/-- These real limits are used only for continuous turns with finite slopes. -/
def leftRate (n : ℕ) (t : ℝ) : ℝ := limUnder (𝓝[<] 0) (quotient n t)
def rightRate (n : ℕ) (t : ℝ) : ℝ := limUnder (𝓝[>] 0) (quotient n t)

theorem finite_turn_cover (hn : 2 ≤ n) (ha : 0 < a) (ham : a < m) (hmb : m < b)
    (hb : Room n b)
    (hj : ∀ t ∈ Ioo a b, ¬ Event n t)
    (hv : ∀ t ∈ Ioo a b, Turn n t → ¬ Tendsto (quotient n t) (𝓝[>] 0) atBot)
    (hp : (value n b-value n m)/(b-m) < p)
    (hp' : p < (value n m-value n a)/(m-a)) :
    ∃ t ∈ turnsIn n a b, rightRate n t ≤ p ∧ p < leftRate n t := by
  obtain ⟨t,ht,he⟩ := slope_cover hn ha ham hmb hb hp hp'
  obtain ⟨hT,l,hl,hd,hr⟩ := he.resolve_left (hj _ ht)
  obtain ⟨r,hrp,hd'⟩ := hr.resolve_left (hv _ ht hT)
  exact ⟨t,mem_turnsIn.mpr ⟨ht,hT⟩,hd'.limUnder_eq.trans_le hrp,hl.trans_eq hd.limUnder_eq.symm⟩

/-- A lower bound on the total loss at finite downward turns, whenever
neither a genuine jump nor a negative infinite right derivative occurs. -/
theorem slope_loss_bound (hn : 2 ≤ n) (ha : 0 < a) (ham : a < m) (hmb : m < b)
    (hb : Room n b)
    (hj : ∀ t ∈ Ioo a b, ¬ Event n t)
    (hv : ∀ t ∈ Ioo a b, Turn n t → ¬ Tendsto (quotient n t) (𝓝[>] 0) atBot) :
    (value n m-value n a)/(m-a) - (value n b-value n m)/(b-m) ≤
      ∑ t ∈ turnsIn n a b, (leftRate n t - rightRate n t) := by
  refine cover_length _ (rightRate n) (leftRate n) ?_
    (fun _ hp => finite_turn_cover hn ha ham hmb hb hj hv hp.1 hp.2)
  intro t ht
  obtain ⟨hi,hT⟩ := mem_turnsIn.mp ht
  obtain ⟨l,hd,hr⟩ := hT.2.2.2
  obtain ⟨r,hrl,hd'⟩ := hr.resolve_left (hv _ hi hT)
  exact hd'.limUnder_eq.trans_le (hrl.le.trans_eq hd.limUnder_eq.symm)

end Separation.Square.Jump
