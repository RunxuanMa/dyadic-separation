import Separation.JumpTriangleCapacity
import Separation.JumpSlicePair
import Separation.JumpSwapDisk
import Separation.JumpMesh

/-! # Many distinct contact directions are necessary for a global jump

The constants are conservative. In the density window bounded away from
triangular saturation the number of directions grows at least as sqrt n.
This applies to each nonempty blocked subset of each global optimizer.
-/
noncomputable section
namespace Separation.Square.Jump
open Geometry Distance Cube JumpMesh Filter Topology
open scoped Classical
variable {n : ℕ} {x : Fin n → Plane} {I : Finset (Fin n)} {t r : ℝ}

lemma event_scale (hn : 2 ≤ n) (he : Event n t) :
    t ≤ 4/Real.sqrt n ∧ t*Real.sqrt n ≤ 4 := by
  obtain ⟨_,h,h'⟩ := window hn he
  have hp : 0 < n := by omega
  exact ⟨(le_div_iff₀ (by positivity)).mpr (by linarith),by linarith⟩

/-- The surplus may be certified by *any* strict packings. -/
theorem surplus_directions (hn : 10^12 ≤ n) (he : Event n t)
    (hx : Old (allPairs (Fin n)) N B t x)
    (hi : I.Nonempty) (hb : Blocked x (t^2) I)
    (hr : 0 < r) (hr' : r ≤ 1/10) (hsml : t ≤ r^4 / 10^100)
    (hcap : ∀ P : Finset Plane, Pack t P → (∀ Q, Pack t Q → Q.card ≤ P.card) →
      (1+r^2)*(n:ℝ) ≤ P.card) :
    r*Real.sqrt n ≤ 10^42*(((directions x t I).card:ℝ)+1) := by
  have hn' : 2 ≤ n := by omega
  have hS := event_scale hn' he
  obtain ⟨z,hz,hh⟩ := empty_disk hn he.1 hS.1 (window hn' he).1.le hr hr' hsml he.2.1 hx hcap
  have hc := Slice.hole_directions hb hi hz he.1
    (show r/10^40 ≤ 1 by linarith only [hr']) hh
  have ht := mul_le_mul_of_nonneg_left hS.2
    (show 0 ≤ 4*(2*((directions x t I).card:ℝ)+1) by positivity)
  linarith only [mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg n),ht,
    Nat.cast_nonneg (α := ℝ) (directions x t I).card]

private lemma scale_cases {b m : ℝ} (hn : 0 < n)
    (hb : b ≤ 1) (ht : t ≤ 4/Real.sqrt n)
    (h : ∀ r : ℝ, 0 < r → r ≤ 1/10 → t ≤ r^4/10^100 → 4*r^2 ≤ b →
      r*Real.sqrt n ≤ 10^42*(m+1)) :
    b ≤ 10^90 * (1/root n + (m+1)^2/n) := by
  have hp : 0 < (n:ℝ) := by positivity
  have hs : 0 < Real.sqrt n := by positivity
  have hq : 0 < root n := by unfold root; positivity
  by_cases hb' : 0 < b
  · let r := Real.sqrt b/10
    have hr : 0 < r := by unfold r; positivity
    have hr2 : r^2 = b/100 := by
      unfold r
      rw [div_pow,Real.sq_sqrt hb'.le]
      norm_num
    have hr' : r ≤ 1/10 := by nlinarith
    by_cases hsmall : t ≤ r^4/10^100
    · have hd := h r hr hr' hsmall (by linarith)
      have he := pow_le_pow_left₀ (by positivity) hd 2
      rw [mul_pow,hr2,Real.sq_sqrt hp.le,mul_pow] at he
      have hm' : b ≤ 10^90*((m+1)^2/n) := by
        rw [← mul_div_assoc,le_div_iff₀ hp]
        linarith only [he,sq_nonneg (m+1)]
      linarith only [hm',show 0 ≤ 1/root n by positivity]
    · have hh := (lt_div_iff₀ hs).mp ((lt_of_not_ge hsmall).trans_le ht)
      rw [show r^4 = b^2/10000 by rw [show r^4 = (r^2)^2 by ring,hr2];ring] at hh
      have hbq : b ≤ 10^90*(1/root n) := by
        rw [← mul_div_assoc,le_div_iff₀ hq]
        apply le_of_sq_le_sq _ (by positivity)
        rw [mul_pow,show root n ^ 2 = Real.sqrt n from Real.sq_sqrt hs.le]
        linarith only [hh]
      linarith only [hbq,show 0 ≤ (m+1)^2/n by positivity]
  exact (le_of_not_gt hb').trans (by positivity)

/-- Uniform estimate in the original spacing, including spacings
approaching triangular saturation. The definition of directions counts
a pair and its reversal only once. -/
theorem direction_bound (hn : 10^12 ≤ n) (he : Event n t)
    (hx : Old (allPairs (Fin n)) N B t x)
    (hi : I.Nonempty) (hb : Blocked x (t^2) I) :
    1-alpha*n*t^2 ≤ (10:ℝ)^90 *
      (1/root n + (((directions x t I).card:ℝ)+1)^2/n) := by
  refine scale_cases (by omega) ?_ (event_scale (by omega) he).1 ?_
  · have ha := alpha_pos
    exact sub_le_self _ (by positivity)
  intro r hr hr' hs ha
  exact surplus_directions hn he hx hi hb hr hr' hs
    (triangle_capacity (by omega) he.1 hr hr' hs ha)

theorem directions_grow {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, Event n t →
      alpha*n*t^2 ≤ 1-ε → ∀ x, Old (allPairs (Fin n)) N B t x →
      (∃ I : Finset (Fin n), I.Nonempty ∧ Blocked x (t^2) I) ∧
      ∀ I : Finset (Fin n), I.Nonempty → Blocked x (t^2) I →
        c*Real.sqrt n ≤ (directions x t I).card := by
  let c := Real.sqrt (ε/(2*10^90))/2
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_⟩
  have ht : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    tendsto_atTop.mpr fun b => by
      filter_upwards [eventually_ge_atTop ⌈b^2⌉₊] with n hn
      exact Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (by exact_mod_cast hn))
  filter_upwards [eventually_ge_atTop (10^12 : ℕ),
    root_top.eventually (eventually_ge_atTop (2*10^90/ε)),
    ht.eventually (eventually_ge_atTop (1/c))] with n hn hq hs
  intro t he ha x hx
  refine ⟨event_blocked (by omega) he hx,?_⟩
  intro I hi hb
  have hd := direction_bound hn he hx hi hb
  have hn' : 0 < n := by omega
  have h₀ : 0 < root n := by unfold root; positivity
  have h₁ : 10^90*(1/root n) ≤ ε/2 := by
    rw [← mul_div_assoc,div_le_iff₀ h₀]
    linarith only [(div_le_iff₀ hε).mp hq]
  have h₂ : ε/(2*10^90) ≤ (((directions x t I).card:ℝ)+1)^2/n := by
    linarith only [h₁,hd,ha]
  have h₃ : 2*c*Real.sqrt n ≤ ((directions x t I).card:ℝ)+1 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,show 2*c=Real.sqrt (ε/(2*10^90)) by unfold c;ring,
      Real.sq_sqrt (by positivity),Real.sq_sqrt (Nat.cast_nonneg _)]
    exact (le_div_iff₀ (by positivity)).mp h₂
  linarith only [h₃,(div_le_iff₀ hc).mp hs]

end Separation.Square.Jump
