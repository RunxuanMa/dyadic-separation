import Jammed.UniformControl
import Jammed.Expanded

/-! # Simultaneous rates over a compact density interval

The strip allowance is chosen after the strict rate threshold. The
arithmetic progression of approximants remains long enough to provide
linearly many distinct radii and a mesh of order 1/n in packing fraction.
-/

noncomputable section
namespace Jammed.Plane.Uniform
open Finset Filter Refinement Jammed.Population Jammed.Population.Entropy

theorem rich {n m p : ℕ} {c : ℝ} (en : Enough n m p)
    (hl : Real.exp (c*n) ≤ Uniform.count n m p) : Rich n (R' m p) c := by
  have h₃ := en.1
  obtain ⟨D,hj,hsep,hcard⟩ :=
    (Expanded.realized m p en.1 en.2.1).inventory (by omega) (extra n m p)
  rw [extra_eq en] at hj
  refine ⟨D,hj,hsep,hl.trans ?_⟩
  rw [Uniform.count,lowerCount,div_le_iff₀' (by norm_num : (0:ℝ) < 8)]
  exact_mod_cast hcard

/-- The same set of radii has all three properties. Each multiplicity
counts actual jammed disk sets modulo the square's eight symmetries. -/
def Mesh (a b c : ℝ) : Prop :=
  ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∃ D : Finset ℝ, d * n ≤ (D.card:ℝ) ∧
      (∀ ρ ∈ D, Interior n ρ ∧ fraction n ρ ∈ Set.Icc a b ∧ Rich n ρ c) ∧
      (∀ φ ∈ Set.Icc a b, ∃ ρ ∈ D, |fraction n ρ - φ| ≤ C/n)

theorem band {a b c : ℝ} (ha : lower < a) (hab : a < b) (hb : b < upper)
    (hc : c < minimum a b) : Mesh a b c := by
  let u := Real.sqrt (kappa/b)
  let v := Real.sqrt (kappa/a)
  have hκ := kappa_pos
  have ha' : (39/2)*kappa < a := by rwa [← lower_eq]
  have hb' : b < 30*kappa := by rwa [← upper_eq]
  have hA : 0 < a := lt_trans (by positivity) ha'
  have hB := hA.trans hab
  have hgu : g < u := Real.sqrt_lt_sqrt (by norm_num)
    ((div_lt_div_iff₀ (by norm_num : (0:ℝ) < 30) hB).mpr (by linarith only [hb']))
  have hu := g_pos.trans hgu
  have huv : u < v := root_anti hκ hA hab
  have hv := hu.trans huv
  have hv2 : 39*v^2 < 2 := by
    rw [show v^2 = kappa/a from Real.sq_sqrt (by positivity),← mul_div_assoc,div_lt_iff₀ hA]
    linarith only [ha']
  obtain ⟨_,_,he,hmin⟩ := minimum_attained ha hab.le hb
  have hc' (t : ℝ) (ht : t ∈ Set.Icc u v) :
      profile kappa t ∈ Set.Ioo lower upper ∧ c < value (profile kappa t) := by
    have hy := profile_mem hκ hA hB ht
    exact ⟨⟨ha.trans_le hy.1,hy.2.trans_lt hb⟩,(hc.trans_eq he.symm).trans_le (hmin _ hy)⟩
  obtain ⟨δ,hδ,hctl⟩ := control hu hc'
  obtain ⟨hpos,hg,_,_⟩ := allowance_bounds hgu hv2
  let ε := min δ (allowance u v)
  have hε : 0 < ε := lt_min hδ hpos
  have heu : ε < u := (min_le_right _ _).trans_lt (hg.trans_lt hgu)
  have herr : 0 < Population.error kappa u v := by unfold Population.error; positivity
  refine ⟨(v-u)*ε/16,Population.error kappa u v*(12/ε),
    by have := sub_pos.mpr huv; positivity,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),uniform_grid hε heu huv (1/L),
    allocate_band hgu huv hv2,hctl] with n hn hgrid halloc hr
  obtain ⟨K,f,hcard,hi,hm,hcov⟩ := hgrid
  have hinj : Set.InjOn (fun k => radius (f k)) (↑K : Set ℕ) :=
    fun _ hi' _ hj heq => hi hi' hj (side_eq heq)
  refine ⟨K.image (fun k => radius (f k)),?_,?_,?_⟩
  · rw [card_image_of_injOn hinj]
    exact hcard
  · intro ρ hρ
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hρ
    obtain ⟨hp,ht⟩ := hm k hk
    have hen := halloc (f k).1 (f k).2
      (hp.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _))) ht
    have hcoun := hr _ _ hen
      (hp.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _))) ht
    refine ⟨Refinement.room hen.1 hen.2.2.1,?_,rich hen hcoun⟩
    rw [fraction_eq hn]
    exact profile_mem hκ hA hB ht
  · intro φ hφ
    have ht := root_mem hκ hA hφ
    obtain ⟨k,hk,hk'⟩ := hcov _ ht
    have herr' := profile_bound hκ hu (hm k hk).2 ht
    rw [profile_sqrt hκ (hA.trans_le hφ.1)] at herr'
    refine ⟨_,mem_image_of_mem _ hk,?_⟩
    rw [fraction_eq hn,mul_div_assoc]
    exact herr'.trans (mul_le_mul_of_nonneg_left hk' herr.le)

end Jammed.Plane.Uniform
