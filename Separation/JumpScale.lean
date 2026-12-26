import Separation.JumpRate
import Separation.JumpCapacity

/-! # Calibrating the spacing by the common packing density

The strict capacity bounds suffice. No explicit value of the packing
density or uniqueness of any maximum packing is required.
-/
noncomputable section
namespace Separation.Square.Jump
open Geometry Filter Topology
variable {ρ s t : ℝ} {n : ℕ} {P : Finset Plane}

def step (ρ : ℝ) (n : ℕ) : ℝ := Real.sqrt ρ / Real.sqrt n

lemma step_pos (hρ : 0 < ρ) (hn : 0 < n) : 0 < step ρ n := by
  unfold step
  positivity

lemma step_sq (hρ : 0 < ρ) (n : ℕ) : (step ρ n)^2 = ρ/n := by
  rw [step,div_pow,Real.sq_sqrt hρ.le,Real.sq_sqrt (Nat.cast_nonneg _)]

lemma eventually_small (hρ : 0 < ρ) : ∀ᶠ n : ℕ in atTop, step ρ n ≤ 1 := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop ρ)] with n hn
  exact (div_le_iff₀ (Real.sqrt_pos.mpr (hρ.trans_le hn))).mpr
    (by rw [one_mul];exact Real.sqrt_le_sqrt hn)

theorem room_of_pack (ht : 0 < t) (hp : Pack t P) (hn : n ≤ P.card) : Room n t := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n) (β := P)
    (by rw [Fintype.card_fin,Fintype.card_coe]; exact hn)
  have h₀ : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsep : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → t+h < ‖(f i).val-(f j).val‖ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases he : i = j
    · exact Eventually.of_forall fun _ h => (h he).elim
    have hh := hp.2 _ (f i).property _ (f j).property
      (fun e => he (f.injective (Subtype.ext e)))
    filter_upwards [h₀.eventually_lt_const (sub_pos.mpr hh)] with h h'
    intro _
    linarith
  obtain ⟨h,hh,hsep'⟩ :=
    ((show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin).and hsep).exists
  refine ⟨t+h,by linarith,fun i => (f i).val,?_,fun i => inside_iff.mp (hp.1 _ (f i).property)⟩
  intro i j he
  rw [add_zero]
  exact pow_le_pow_left₀ (by positivity) (hsep' i j he).le 2

theorem mass_bounds (hρ : 0 < ρ) (hn : 0 < n) (hs : 0 < s) (hs' : s < 1)
    (hp : Pack (s*step ρ n) P)
    (hl : ρ ≤ (P.card:ℝ)*(s*step ρ n)^2)
    (hu : (P.card:ℝ)*(s*step ρ n)^2 ≤ ρ*(1+s*step ρ n)^2) :
    Room n (s*step ρ n) ∧ n ≤ P.card ∧ (n:ℝ)/P.card ≤ s^2 ∧
      s^2 ≤ ((n:ℝ)/P.card)*(1+s*step ρ n)^2 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [mul_pow,step_sq hρ] at hl hu
  have hlo : (n:ℝ) ≤ s^2 * P.card := by
    field_simp at hl
    linarith
  have hfit : n ≤ P.card := by
    have he := mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) P.card)
      (show s^2 ≤ 1 by nlinarith)
    exact_mod_cast hlo.trans he
  have hcard : 0 < (P.card:ℝ) := by exact_mod_cast hn.trans_le hfit
  refine ⟨room_of_pack (mul_pos hs (step_pos hρ hn)) hp hfit,hfit,(div_le_iff₀ hcard).mpr hlo,?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ hcard]
  field_simp at hu
  linarith only [hu]

end Separation.Square.Jump
