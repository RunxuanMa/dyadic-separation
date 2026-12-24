import Separation.ZeroLimit

/-! # The endpoint expansion and no-collision criterion -/
noncomputable section
namespace Separation.Geometry
open scoped RealInnerProductSpace
open Deletion Filter Topology Set Distance Contact
variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E]
  {T : Finset (V × V)} {n : F → E} {b : F → ℝ} {s : ℝ} {x : V → E}
  {K : Set (V → E)} {d : ℝ → ℝ} {k : ℕ}

open Finset
open scoped Classical
variable {a : ℝ}

lemma zero_remainder (H : ZeroData T n b) (ha : IsLeast (zeroCosts T n b) a) :
    ∃ C : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0, 0 ≤ h*a - zeroLoss T n b h ∧
      h*a - zeroLoss T n b h ≤ C*h^2 := by
  apply uniform_eventual (fun _ _ h _ hh => ⟨hh.1,hh.2.trans
    (mul_le_mul_of_nonneg_right h (sq_nonneg _))⟩)
  intro u hl
  obtain ⟨x,v,f,hx,_,hf,hy,_,_⟩ := zero_compact H u hl
  have ht := second_variation (split_sep T x) hl hf
  have hp : ∀ᶠ h : ℝ in (u : Filter ℝ), 0 < h := hl self_mem_nhdsWithin
  refine ⟨curvature (splitPairs T x) x v + 1,?_⟩
  filter_upwards [hp,hy,(bound_cost H ha.1).filter_mono hl,ht.eventually_lt_const (lt_add_one _)]
    with h hh he hb hu
  rw [div_lt_iff₀ (sq_pos_of_pos hh)] at hu
  have hlo : a ≤ zeroCost T x (f h) := ha.2 ⟨x,_,hx,launch_of_feasible hh he.1,rfl⟩
  refine ⟨sub_nonneg.mpr hb,?_⟩
  rw [zeroLoss,← hx.2,← he.2,score_ray T x (f h) hh.le,old_split T x]
  unfold zeroCost at hlo
  linarith only [hu,mul_le_mul_of_nonneg_left hlo hh.le]

theorem zero_coefficient (H : ZeroData T n b) :
    ∃ a, IsLeast (zeroCosts T n b) a ∧ 0 ≤ a ∧
      Tendsto (fun h => zeroLoss T n b h / h) (𝓝[>] 0) (𝓝 a) ∧
      ∃ C : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0, 0 ≤ h*a - zeroLoss T n b h ∧
        h*a - zeroLoss T n b h ≤ C*h^2 := by
  obtain ⟨x,v,_,hx,hv,_,_,_,ha⟩ := zero_compact H _ (Ultrafilter.of_le _)
  refine ⟨_,ha,?_,?_,zero_remainder H ha⟩
  · by_cases h : v = 0
    · simp [zeroCost,h,score]
    exact (zero_strict H hx hv.1 h).le
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro u hl
  obtain ⟨_,_,_,_,_,_,_,ht,he⟩ := zero_compact H u hl
  rwa [ha.unique he]

omit [FiniteDimensional ℝ E] in
lemma no_repetition (H : ZeroData T n b) (ha : IsLeast (zeroCosts T n b) a) :
    (a = 0 ↔ ∃ x, Old T n b 0 x ∧ Function.Injective x) ∧
    (a = 0 → ∀ᶠ h : ℝ in 𝓝[>] 0, zeroLoss T n b h = 0) := by
  have hn : 0 ≤ a := by
    obtain ⟨x,v,hx,hv,he⟩ := ha.1
    rw [← he]
    by_cases h : v = 0
    · simp [zeroCost,h,score]
    exact (zero_strict H hx hv.1 h).le
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro h
    obtain ⟨x,v,hx,hv,he⟩ := ha.1
    have hv0 : v = 0 := by
      by_contra he'
      exact (zero_strict H hx hv.1 he').ne (he.trans h).symm
    refine ⟨x,hx,?_⟩
    intro i j hij
    by_contra hne
    have ht := hv.2 i j hne hij
    norm_num [hv0] at ht
  · rintro ⟨x,hx,hi⟩
    have h : Launch n b x 0 :=
      ⟨by simp [WallDir],fun i j hne he => (hne (hi he)).elim⟩
    exact le_antisymm (ha.2 ⟨x,0,hx,h,by simp [zeroCost,score]⟩) hn
  intro he
  filter_upwards [bound_cost H ha.1,H.feasible] with h hh h1
  obtain ⟨x,hx⟩ := h1
  rw [he,mul_zero] at hh
  exact le_antisymm hh (sub_nonneg.mpr (hx.2.ge.trans (H.max (level_subset_zero _ hx.1))))

end Separation.Geometry
