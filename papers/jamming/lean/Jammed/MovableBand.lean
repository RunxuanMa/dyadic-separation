import Jammed.MovableBuild
import Jammed.Linear

/-! # The same physical radii realize both kinds of maximum
-/

noncomputable section
namespace Jammed.Plane.Movable
open Finset Filter Jammed.Population

open Refinement

/-- Quantitative simultaneous result on any compact interior density band.
Every radius in the net has both exponentially many fully jammed realizations
and exponentially many cores admitting a product of independent open disks. -/
theorem band {a b : ℝ} (ha : lower < a) (hab : a < b) (hb : b < upper) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∃ D : Finset ℝ, c*n ≤ (D.card:ℝ) ∧
        (∀ ρ ∈ D, Interior n ρ ∧ fraction n ρ ∈ Set.Icc a b ∧
          Rich n ρ c ∧ RichFree n ρ c) ∧
        (∀ φ ∈ Set.Icc a b, ∃ ρ ∈ D, |fraction n ρ - φ| ≤ C/n) := by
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
  obtain ⟨q,hq,hbudget⟩ := budget_event hgu huv hv2
  let c := min ((v-u)*allowance u v/16) (min q (Real.log 2/120))
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < c := lt_min (by have := sub_pos.mpr huv; positivity)
    (lt_min hq (by positivity))
  have hcq : c ≤ q := (min_le_right _ _).trans (min_le_left _ _)
  have hce : c ≤ Real.log 2/120 := (min_le_right _ _).trans (min_le_right _ _)
  have herr : 0 < Population.error kappa u v := by unfold Population.error; positivity
  refine ⟨c,Population.error kappa u v*(12/allowance u v),hc,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),uniform_grid hε (he.trans_lt hgu) huv (1/L),
    hbudget,Refinement.rich_event Expanded.realized_geometry hce, free_event hcq hce]
    with n hn hgrid halloc hstrict hweak
  obtain ⟨K,f,hcard,hi,hm,hcov⟩ := hgrid
  have inj : Set.InjOn (fun k => Refinement.radius (f k)) (↑K : Set ℕ) :=
    fun _ hk _ hj heq => hi hk hj (side_eq heq)
  refine ⟨K.image (fun k => Refinement.radius (f k)),?_,?_,?_⟩
  · rw [card_image_of_injOn inj]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n)).trans hcard
  · intro ρ hρ
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hρ
    obtain ⟨hp,ht⟩ := hm k hk
    obtain ⟨⟨h₁,h₂,hroom,hF,i,j,_,hij,heq⟩,hbud⟩ := halloc (f k).1 (f k).2 hp ht
    refine ⟨Refinement.room h₁ hroom,?_,hstrict _ _ i j h₁ h₂ hF hij heq,
      hweak _ _ (Expanded.realized _ _ h₁ h₂) (by omega) hbud hF⟩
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

theorem many_radii :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∃ D : Finset ℝ, c*n ≤ (D.card:ℝ) ∧
        ∀ ρ ∈ D, Interior n ρ ∧ Rich n ρ c ∧ RichFree n ρ c := by
  obtain ⟨a,ha,ha'⟩ := exists_between lower_lt_upper
  obtain ⟨b,hab,hb⟩ := exists_between ha'
  obtain ⟨c,_,hc,_,he⟩ := band ha hab hb
  refine ⟨c,hc,?_⟩
  filter_upwards [he] with n h
  obtain ⟨D,hd,hh,_⟩ := h
  exact ⟨D,hd,fun ρ hρ => ⟨(hh ρ hρ).1,(hh ρ hρ).2.2⟩⟩

end Jammed.Plane.Movable
