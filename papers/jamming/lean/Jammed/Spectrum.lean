import Jammed.Strict
import Jammed.PopulationBoard
import Jammed.PopulationMultiplicity

/-! # Quantitative density mesh in the closed planar band

The witnesses are sets of physical radii and sets of actual, unlabeled
point sets in the unit square. Every member is isolated and is a strict
local radius maximum. All radius comparisons are at the same population.
-/

noncomputable section
namespace Jammed.Plane
open Finset Filter Topology
open Jammed.Population

def fraction (n : ℕ) (ρ : ℝ) := (n:ℝ) * Real.pi * ρ^2
def lower := (39/2) * Real.pi / (4*L^2)
def upper := 30 * Real.pi / (4*L^2)

def Rich (n : ℕ) (ρ c : ℝ) : Prop :=
  ∃ S : Finset (Finset Pt), (∀ X ∈ S, Jam n ρ X) ∧
    (∀ X ∈ S, ∀ Y ∈ S, Equivalent 1 X Y → X = Y) ∧
    Real.exp (c * n) ≤ S.card

theorem rich_event {c d : ℝ} (hc : 0 < c) (hd : d ≤ c * Real.log 2 / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ m a b : ℕ, 0 < m → c * n ≤ Board.F m →
      a+b ≤ Board.H m → Board.base m + 4*a + 7*b = n → Rich n (R m) d := by
  filter_upwards [eventually_gt_atTop (0:ℕ),exponential_representatives hc] with n hn he
  intro m a b hm hb ha hcnt
  have hs := checkerboard hm ha
  rw [hcnt] at hs
  obtain ⟨f,hf,hj⟩ := hs.physical hm hn
  have hr : c * n ≤ ((Board.F m + b : ℕ) : ℝ) :=
    hb.trans (by exact_mod_cast Nat.le_add_right (Board.F m) b)
  obtain ⟨S,hS,hor,hcard⟩ := he _ hr 1 f hf
  refine ⟨S,?_,hor,le_trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg n))) hcard⟩
  intro X hX
  obtain ⟨t,rfl⟩ := hS _ hX
  exact hj t

/-- A simultaneous theorem for the number of interior radii, multiplicity
at each radius and approximation of every density in the closed interval. -/
theorem band {a b : ℝ} (ha : lower ≤ a) (hab : a < b) (hb : b ≤ upper) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∃ D : Finset ℝ, c * Real.sqrt n ≤ (D.card:ℝ) ∧
        (∀ ρ ∈ D, Interior n ρ ∧ fraction n ρ ∈ Set.Icc a b ∧ Rich n ρ c) ∧
        (∀ φ ∈ Set.Icc a b, ∃ ρ ∈ D, |fraction n ρ - φ| ≤ C / Real.sqrt n) := by
  obtain ⟨c,C,hc,hC,he⟩ := Board.mesh_room L_pos ha hab hb
  let d := min c (c * Real.log 2 / 2)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : 0 < d := lt_min hc (by positivity)
  have hd' : d ≤ c * Real.log 2 / 2 := min_le_right _ _
  refine ⟨d,C,hd,hC,?_⟩
  filter_upwards [he,rich_event hc hd'] with n h hrich
  obtain ⟨M,hM,hI,hs,ht⟩ := h
  refine ⟨M.image R,?_,?_,?_⟩
  · rw [card_image_of_injOn (show Set.InjOn R (↑M : Set ℕ) from hI)]
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)) hM
  · intro ρ hρ
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hρ
    obtain ⟨h3,hr,_,hi,hf,i,j,_,hij,heq⟩ := hs m hm
    exact ⟨room h3 hr,hi,hrich m i j (by omega) hf hij heq⟩
  · intro φ hφ
    obtain ⟨m,hm,hdist⟩ := ht φ hφ
    exact ⟨R m,mem_image_of_mem _ hm,hdist⟩

theorem lower_lt_upper : lower < upper := by
  have hL := L_pos
  unfold lower upper
  apply div_lt_div_of_pos_right _ (by positivity)
  exact mul_lt_mul_of_pos_right (by norm_num) Real.pi_pos

theorem many_radii :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∃ D : Finset ℝ, c * Real.sqrt n ≤ (D.card:ℝ) ∧
        ∀ ρ ∈ D, Interior n ρ ∧ Rich n ρ c := by
  obtain ⟨c,_,hc,_,he⟩ := band le_rfl lower_lt_upper le_rfl
  refine ⟨c,hc,?_⟩
  filter_upwards [he] with n h
  obtain ⟨D,hd,hh,_⟩ := h
  exact ⟨D,hd,fun ρ hρ => ⟨(hh ρ hρ).1,(hh ρ hρ).2.2⟩⟩

/-- Both endpoints included, along every sufficiently large integer n. -/
theorem all_sizes {φ : ℝ} (hφ : φ ∈ Set.Icc lower upper) :
    ∃ c : ℝ, 0 < c ∧ ∃ ρ : ℕ → ℝ,
      Tendsto (fun n => fraction n (ρ n)) atTop (𝓝 φ) ∧
      ∀ᶠ n : ℕ in atTop, Interior n (ρ n) ∧ Rich n (ρ n) c := by
  obtain ⟨c,hc,m,_,_,ht,he⟩ := Board.limit L_pos hφ
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨c * Real.log 2 / 2,by positivity,fun i => R (m i),ht,?_⟩
  filter_upwards [he,rich_event hc le_rfl] with n h hrich
  obtain ⟨hm,hr,_,_,hf,_,hij,heq⟩ := h
  exact ⟨room hm hr,hrich _ _ _ (by omega) hf hij heq⟩

end Jammed.Plane
