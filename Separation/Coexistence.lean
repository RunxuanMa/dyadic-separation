import Separation.Multipliers

/-! # An upward slope change forces inequivalent optimizers -/
noncomputable section
namespace Separation.Geometry
open scoped RealInnerProductSpace
open Deletion Filter Topology Set Distance Contact
variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E]
  {T : Finset (V × V)} {n : F → E} {b : F → ℝ} {s : ℝ} {x : V → E}
  {K : Set (V → E)} {d : ℝ → ℝ} {k : ℕ}


/-- Allow the entire affine symmetry group of the constrained objective.
In particular one can relabel sites or apply a container isometry diagonally. -/
def congruent (T : Finset (V × V)) (n : F → E) (b : F → ℝ) (x y : V → E) :=
  ∃ φ : (V → E) ≃ᵃ[ℝ] (V → E), φ x = y ∧ (∀ z, score T (φ z) = score T z) ∧
    ∀ t z, φ z ∈ levelAt n b t ↔ z ∈ levelAt n b t

omit [FiniteDimensional ℝ E] in
theorem transport (H : LeftData T n b s) {y : V → E}
    (hx : Old T n b s x) (hy : Old T n b s y) (he : congruent T n b x y) (v : V → E) :
    ∃ w, gradient T y w = gradient T x v ∧
      (Motion n b s x v → Motion n b s y w) ∧ (Advance n b s x v → Advance n b s y w) := by
  obtain ⟨φ,hφ,hs,hf⟩ := he
  let w := φ.linear v
  have h (t : ℝ) : φ (x+t • v) = y+t • w := by
    have hh := φ.map_vadd x (t • v)
    simpa only [vadd_eq_add,map_smul,hφ,add_comm,w] using hh
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  refine ⟨w,?_,?_,?_⟩
  · apply neg_injective
    have h1 := loss_limit (Distance.derivative (H.sep hx)) ht hp (tendsto_const_nhds (x := v))
    have h2 := loss_limit (Distance.derivative (H.sep hy)) ht hp (tendsto_const_nhds (x := w))
    refine tendsto_nhds_unique h2 (h1.congr' (Eventually.of_forall fun t => ?_))
    simp only [add_zero,shift,hx.2,hy.2,← h,hs]
  · intro hv
    have hm : ∀ᶠ t : ℝ in 𝓝[>] 0, y+t • w ∈ levelAt n b (s-t) := by
      filter_upwards [left_ray H.pos hx.1 hv] with t hh
      rwa [← h,hf]
    have hh := (hp.and hm).mono fun _ he => relaxed he.1 he.2
    refine ⟨fun i hi => ?_,fun j hj => ?_⟩
    · have hl := (ht.mul_const (‖D i w‖^2)).const_add (A y i w)
      rw [zero_mul,add_zero] at hl
      rw [← neg_mul]
      exact ge_of_tendsto hl (hh.mono fun _ h => h.1 i hi)
    obtain ⟨_,_,hw⟩ := hh.exists
    exact hw j hj
  intro hv
  apply advance_limit (l := 𝓝[>] 0) le_rfl (tendsto_const_nhds (x := w))
  filter_upwards [advance_ray H.pos hx.1 hv] with t hh
  rwa [← h,hf]

variable {l r : ℝ}

/-- The left quotient is written with its signed denominator. -/
def slopes (T : Finset (V × V)) (n : F → E) (b : F → ℝ) (s l r : ℝ) :=
  Tendsto (fun h => (best T n b (s-h) - best T n b s) / (-h)) (𝓝[>] 0) (𝓝 l) ∧
  Tendsto (fun h => (best T n b (s+h) - best T n b s) / h) (𝓝[>] 0) (𝓝 r)

lemma slope_programs (H : LeftData T n b s)
    (hr : ∃ t, s < t ∧ (levelAt (V := V) n b t).Nonempty) (hs : slopes T n b s l r) :
    IsGreatest (derivatives T n b s) (-l) ∧ IsGreatest (rightSlopes T n b s) r := by
  obtain ⟨a,ha,_⟩ := left_first H
  have he : a = -l := tendsto_nhds_unique (left_slope H ha)
    (hs.1.neg.congr' (Eventually.of_forall fun _ => by simp [gainLeft,div_neg]))
  exact ⟨he ▸ ha,finite_right_slope H hr hs.2⟩

/-- The exact two endpoints of the total pair multiplier interval on a single orbit. -/
theorem multiplier_range (H : LeftData T n b s)
    (hr : ∃ t, s < t ∧ (levelAt (V := V) n b t).Nonempty) (hs : slopes T n b s l r)
    (hx : Old T n b s x) (ho : ∀ y, Old T n b s y → congruent T n b y x) :
    IsLeast (totals T x n b s) (-l) ∧ IsGreatest (totals T x n b s) (-r) ∧
    l-r = (-r)-(-l) := by
  obtain ⟨ha,hb⟩ := slope_programs H hr hs
  obtain ⟨y,v,hy,hv,he⟩ := ha.1
  obtain ⟨z,w,hz,hw,hf⟩ := hb.1
  obtain ⟨v',hv',hm,_⟩ := transport H hy hx (ho y hy) v
  obtain ⟨w',hw',_,hn⟩ := transport H hz hx (ho z hz) w
  have hl := hv'.trans he
  have ht := hw'.trans hf
  refine ⟨?_,?_,by ring⟩
  · rw [← hl]
    exact least_multiplier (hm hv) (fun u hu => (ha.2 ⟨x,u,hx,hu,rfl⟩).trans hl.ge)
  rw [← ht]
  exact greatest_multiplier (hn hw) (fun u hu => (hb.2 ⟨x,u,hx,hu,rfl⟩).trans ht.ge)

/-- The two witnesses separately realize the extreme directional programs. -/
theorem inequivalent_optimizers (H : LeftData T n b s)
    (hr : ∃ t, s < t ∧ (levelAt (V := V) n b t).Nonempty) (hs : slopes T n b s l r)
    (hup : l < r) :
    ∃ x y, Old T n b s x ∧ Old T n b s y ∧ ¬ congruent T n b x y := by
  obtain ⟨ha,hb⟩ := slope_programs H hr hs
  obtain ⟨x,v,hx,hv,he⟩ := ha.1
  obtain ⟨y,w,hy,hw,hf⟩ := hb.1
  refine ⟨x,y,hx,hy,fun h => ?_⟩
  obtain ⟨v',hv',hm,_⟩ := transport H hx hy h v
  obtain ⟨c,hc⟩ := totals_nonempty H hy
  have h1 := dual_bound hc (backward_iff.mpr (hm hv))
  have h2 := dual_bound hc (forward_iff.mpr hw)
  linarith

end Separation.Geometry
