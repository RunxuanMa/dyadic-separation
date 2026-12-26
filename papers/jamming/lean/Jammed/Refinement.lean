import Jammed.RefinementAllocation
import Jammed.RefinementDensity

/-! # A linear family of interior radii and an O(1/n) density mesh

The arithmetic selection theorem `parameters` is unconditional. The
geometric construction enters `band` and `many_radii` only through the
explicit interface `Geometry`. The constants apply to compact subintervals
of the open band, whereas the original square arrays also reach its ends.
-/

noncomputable section
namespace Jammed.Plane.Refinement
open Finset Filter Jammed.Population

theorem parameters {a b : ℝ} (ha : lower < a) (hab : a < b) (hb : b < upper) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∃ K : Finset ℕ, ∃ f : ℕ → Pair,
        c * n ≤ (K.card:ℝ) ∧ Set.InjOn (fun k => radius (f k)) (↑K : Set ℕ) ∧
        (∀ k ∈ K, Enough n (f k).1 (f k).2 ∧ Interior n (radius (f k)) ∧
          fraction n (radius (f k)) ∈ Set.Icc a b) ∧
        (∀ φ ∈ Set.Icc a b, ∃ k ∈ K, |fraction n (radius (f k)) - φ| ≤ C/n) := by
  let u := Real.sqrt (kappa/b)
  let v := Real.sqrt (kappa/a)
  have hκ := kappa_pos
  have ha' : (39/2)*kappa < a := by
    unfold kappa
    rw [← mul_div_assoc]
    exact ha
  have hb' : b < 30*kappa := by
    unfold kappa
    rw [← mul_div_assoc]
    exact hb
  have hA : 0 < a := lt_trans (by positivity) ha'
  have hB := hA.trans hab
  have hgu : g < u := Real.sqrt_lt_sqrt (by norm_num)
    ((div_lt_div_iff₀ (by norm_num : (0:ℝ) < 30) hB).mpr (by linarith only [hb']))
  have hu : 0 < u := g_pos.trans hgu
  have huv : u < v := root_anti hκ hA hab
  have hv := hu.trans huv
  have hv2 : 39*v^2 < 2 := by
    rw [show v^2 = kappa/a from Real.sq_sqrt (by positivity),← mul_div_assoc,div_lt_iff₀ hA]
    linarith only [ha']
  obtain ⟨hε,he,_,_⟩ := allowance_bounds hgu hv2
  have herr : 0 < Population.error kappa u v := by unfold Population.error; positivity
  refine ⟨(v-u)*allowance u v/16,Population.error kappa u v*(12/allowance u v),
    by have := sub_pos.mpr huv; positivity,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),uniform_grid hε (he.trans_lt hgu) huv (1/L),
    allocate_band hgu huv hv2] with n hn hgrid halloc
  obtain ⟨K,f,hcard,hi,hm,hcov⟩ := hgrid
  refine ⟨K,f,hcard,fun i hi' j hj heq => hi hi' hj (side_eq heq),?_,?_⟩
  · intro k hk
    obtain ⟨hp,ht⟩ := hm k hk
    have hen := halloc (f k).1 (f k).2 hp ht
    refine ⟨hen,room hen.1 hen.2.2.1,?_⟩
    rw [fraction_eq hn]
    exact profile_mem hκ hA hB ht
  · intro φ hφ
    have ht := root_mem hκ hA hφ
    obtain ⟨k,hk,hk'⟩ := hcov _ ht
    have herr' := profile_bound hκ hu (hm k hk).2 ht
    rw [profile_sqrt hκ (hA.trans_le hφ.1)] at herr'
    refine ⟨k,hk,?_⟩
    rw [fraction_eq hn,mul_div_assoc]
    exact herr'.trans (mul_le_mul_of_nonneg_left hk' herr.le)

/-- The lower bound on inequivalent witnesses is uniform over all selected
radii and all sufficiently large populations. -/
theorem band (hg : Geometry) {a b : ℝ} (ha : lower < a) (hab : a < b) (hb : b < upper) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∃ D : Finset ℝ, c * n ≤ (D.card:ℝ) ∧
        (∀ ρ ∈ D, Interior n ρ ∧ fraction n ρ ∈ Set.Icc a b ∧ Rich n ρ c) ∧
        (∀ φ ∈ Set.Icc a b, ∃ ρ ∈ D, |fraction n ρ - φ| ≤ C/n) := by
  obtain ⟨c,C,hc,hC,he⟩ := parameters ha hab hb
  let d := min c (Real.log 2 / 120)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : 0 < d := lt_min hc (by positivity)
  refine ⟨d,C,hd,hC,?_⟩
  filter_upwards [he,rich_event hg (show d ≤ Real.log 2 / 120 from min_le_right _ _)]
    with n h hr
  obtain ⟨K,f,hcard,hi,hmem,hcov⟩ := h
  refine ⟨K.image (fun k => radius (f k)),?_,?_,?_⟩
  · rw [card_image_of_injOn hi]
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n)) hcard
  · intro ρ hρ
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hρ
    obtain ⟨⟨hm,hp,_,hF,i,j,_,hh,heq⟩,hint,hf⟩ := hmem k hk
    exact ⟨hint,hf,hr _ _ i j hm hp hF hh heq⟩
  · intro φ hφ
    obtain ⟨k,hk,hdist⟩ := hcov φ hφ
    exact ⟨_,mem_image_of_mem _ hk,hdist⟩

theorem many_radii (hg : Geometry) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∃ D : Finset ℝ, c * n ≤ (D.card:ℝ) ∧
        ∀ ρ ∈ D, Interior n ρ ∧ Rich n ρ c := by
  obtain ⟨a,ha,ha'⟩ := exists_between lower_lt_upper
  obtain ⟨b,hab,hb⟩ := exists_between ha'
  obtain ⟨c,_,hc,_,he⟩ := band hg ha hab hb
  refine ⟨c,hc,?_⟩
  filter_upwards [he] with n h
  obtain ⟨D,hd,hh,_⟩ := h
  exact ⟨D,hd,fun ρ hρ => ⟨(hh ρ hρ).1,(hh ρ hρ).2.2⟩⟩

end Jammed.Plane.Refinement
