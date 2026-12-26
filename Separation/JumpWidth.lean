import Separation.JumpTiltCover
import Separation.JumpLocalBudget

/-! # Width of slope intervals supported on a fixed observation band

The same set of trial spacings is used to define support at every point.
An unexposed turn thus contributes zero, even if its right slope is infinite.
-/
noncomputable section
namespace Separation.Square.Jump
open Set Filter Topology
open scoped Classical

def supports (n : ℕ) (A D t : ℝ) : Set ℝ :=
  {p | ∀ x ∈ Icc A D, value n x-p*x ≤ value n t-p*t}

def width (n : ℕ) (A D t : ℝ) :=
  sSup (supports n A D t) - sInf (supports n A D t)

def turnWidth (n : ℕ) (A D : ℝ) (W : Set ℝ) :=
  ∑ t ∈ (turn_finite n).toFinset.filter (· ∈ W), width n A D t

variable {n : ℕ} {A D a m b e t p R : ℝ}

lemma width_bounds (hdiam : ∀ p ∈ supports n A D t, ∀ q ∈ supports n A D t, p-q ≤ R)
    (hp : p ∈ supports n A D t) :
    sInf (supports n A D t) ≤ p ∧ p ≤ sSup (supports n A D t) :=
  ⟨csInf_le ⟨p-R,fun q hq => by linarith only [hdiam p hp q hq]⟩ hp,
    le_csSup ⟨p+R,fun q hq => by linarith only [hdiam q hq p hp]⟩ hp⟩

lemma width_nonneg (hdiam : ∀ p ∈ supports n A D t, ∀ q ∈ supports n A D t, p-q ≤ R) :
    0 ≤ width n A D t := by
  by_cases hs : (supports n A D t).Nonempty
  · obtain ⟨p,hp⟩ := hs
    obtain ⟨hl,hr⟩ := width_bounds hdiam hp
    exact sub_nonneg.mpr (hl.trans hr)
  rw [width,not_nonempty_iff_eq_empty.mp hs,Real.sSup_empty,Real.sInf_empty,sub_zero]

lemma width_le (hR : 0 ≤ R)
    (hdiam : ∀ p ∈ supports n A D t, ∀ q ∈ supports n A D t, p-q ≤ R) :
    width n A D t ≤ R := by
  by_cases hs : (supports n A D t).Nonempty
  · rw [width,sub_le_iff_le_add]
    refine csSup_le hs fun p hp => ?_
    have h : p-R ≤ sInf (supports n A D t) :=
      le_csInf hs fun q hq => by linarith only [hdiam p hp q hq]
    linarith only [h]
  rwa [width,not_nonempty_iff_eq_empty.mp hs,Real.sSup_empty,Real.sInf_empty,sub_zero]

/-- The right endpoint may also be used in a finite closed cover.
Enlarge every interval by the same positive increment, then send it to zero. -/
lemma closed_cover_length {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (h : ∀ i ∈ s, u i ≤ v i)
    (hc : ∀ p ∈ Ioo a b, ∃ i ∈ s, u i ≤ p ∧ p ≤ v i) :
    b-a ≤ ∑ i ∈ s, (v i-u i) := by
  have h0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun δ : ℝ => ∑ i ∈ s, (v i+δ-u i)) (𝓝[>] 0)
      (𝓝 (∑ i ∈ s, (v i-u i))) := by
    refine tendsto_finset_sum _ fun i _ => ?_
    simpa only [add_zero] using (h0.const_add (v i)).sub_const (u i)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ' : 0 < δ := hδ
  refine cover_length s u (fun i => v i+δ)
    (fun i hi => (h i hi).trans (le_add_of_nonneg_right hδ'.le)) ?_
  intro p hp
  obtain ⟨i,hi,hu,hv⟩ := hc p hp
  exact ⟨i,hi,hu,hv.trans_lt (lt_add_of_pos_right _ hδ')⟩

private def widthTurns (n : ℕ) (W : Set ℝ) :=
  (turn_finite n).toFinset.filter (· ∈ W)

private lemma event_iff {W : Set ℝ} : t ∈ eventsOn n W ↔ Event n t ∧ t ∈ W := by
  simp [eventsOn]

private lemma turn_iff {W : Set ℝ} : t ∈ widthTurns n W ↔ Turn n t ∧ t ∈ W := by
  simp [widthTurns]

/-- Charge every selected point the full width of its globally supporting
slopes. Local finite and vertical turns are treated together. -/
theorem width_cover (hn : 2 ≤ n) (hA : 0 < A) (hD : Room n D)
    (hl : A ≤ a) (ham : a < m) (hmb : m < b) (hr : b ≤ D)
    (he : 0 ≤ e) (h : MidError (value n) A D e)
    (hdiam : ∀ t ∈ Ioo a b, ∀ p ∈ supports n A D t, ∀ q ∈ supports n A D t, p-q ≤ R) :
    (value n m-value n a-e)/(m-a) - (value n b-value n m+e)/(b-m) ≤
      (∑ t ∈ eventsOn n (Ioo a b), width n A D t) + turnWidth n A D (Ioo a b) := by
  let E := eventsOn n (Ioo a b)
  let T := widthTurns n (Ioo a b)
  have hd : Disjoint E T := by
    refine Finset.disjoint_left.mpr fun t h₁ h₂ => ?_
    have hE : Event n t := (event_iff.mp h₁).1
    have hT : Turn n t := (turn_iff.mp h₂).1
    exact hE.not_continuous hT.2.2.1
  change _ ≤ (∑ t ∈ E, width n A D t) + ∑ t ∈ T, width n A D t
  rw [← Finset.sum_union hd]
  refine closed_cover_length (E ∪ T) (fun t => sInf (supports n A D t))
    (fun t => sSup (supports n A D t)) ?_ ?_
  · intro t ht
    have hi : t ∈ Ioo a b := (Finset.mem_union.mp ht).elim
      (fun h' => (event_iff.mp h').2) (fun h' => (turn_iff.mp h').2)
    exact sub_nonneg.mp (width_nonneg (hdiam t hi))
  intro p hp
  obtain ⟨t,ht,hs,hb⟩ := tilt_cover hn hA hD hl ham hmb hr he h hp.1 hp.2
  refine ⟨t,Finset.mem_union.mpr ?_,width_bounds (hdiam t ht) hs⟩
  rcases hb with hE|⟨hT,_⟩
  · exact Or.inl (event_iff.mpr ⟨hE,ht⟩)
  exact Or.inr (turn_iff.mpr ⟨hT,ht⟩)

theorem width_budget (hn : 2 ≤ n) (hA : 0 < A) (hD : Room n D)
    (hl : A ≤ a) (ham : a < m) (hmb : m < b) (hr : b ≤ D)
    (he : 0 ≤ e) (h : MidError (value n) A D e)
    {R : ℝ} (hR : 0 ≤ R)
    (hdiam : ∀ t ∈ Ioo a b, ∀ p ∈ supports n A D t, ∀ q ∈ supports n A D t, p-q ≤ R) :
    (value n m-value n a-e)/(m-a) - (value n b-value n m+e)/(b-m) ≤
      ((eventsOn n (Ioo a b)).card:ℝ)*R + turnWidth n A D (Ioo a b) := by
  refine (width_cover hn hA hD hl ham hmb hr he h hdiam).trans
    (add_le_add ?_ le_rfl)
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun t ht => width_le hR (hdiam t (event_iff.mp ht).2)

end Separation.Square.Jump
