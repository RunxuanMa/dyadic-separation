import Jammed.Refinement

/-! # Linear supplies of full and empty cavities
-/

noncomputable section
namespace Jammed.Plane.Movable
open Finset Filter Jammed.Population

open Refinement

/-- The number t counts filled seven-site cavities whose centres will be
transferred to empty cavities. The original packing has a four-site and
b seven-site fillings, and we need t ≤ b and a + b + t ≤ H. -/
def Budget (n m p : ℕ) (c : ℝ) : Prop :=
  ∃ a b t : ℕ, 0 < t ∧ c*n ≤ (t:ℝ) ∧ t ≤ b ∧ a+b+t ≤ Board.H m ∧
    Board.base m + E m p + 4*a + 7*b = n

private theorem occupied {v ε : ℝ} {n m p a b : ℕ}
    (hm : 3 ≤ m) (hpm : p ≤ m) (hv : v ≤ 1)
    (hmv : (m:ℝ) ≤ v*Real.sqrt n) (hpe : (p:ℝ) ≤ ε*Real.sqrt n)
    (hslack : 40*Real.sqrt n + 48 ≤ ((2-39*v^2-36*ε)/2)*n)
    (ha : a ≤ 6) (heq : Board.base m + E m p + 4*a + 7*b = n) :
    ((2-39*v^2-36*ε)/28)*n ≤ (b:ℝ) := by
  have hm' : (m:ℝ) ≤ Real.sqrt n :=
    hmv.trans (by simpa using mul_le_mul_of_nonneg_right hv (Real.sqrt_nonneg n))
  have hp' : (p:ℝ) ≤ m := by exact_mod_cast hpm
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg m) hmv 2
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
  have hmp := mul_le_mul hm' hpe (Nat.cast_nonneg p) (Real.sqrt_nonneg n)
  rw [← mul_assoc,mul_comm (Real.sqrt n) ε,mul_assoc,← sq,
    Real.sq_sqrt (Nat.cast_nonneg _)] at hmp
  have hpp := mul_le_mul_of_nonneg_right hp' (Nat.cast_nonneg p)
  have he : 2*(E m p:ℝ) ≤ 36*ε*n + 4*Real.sqrt n := by
    unfold E
    push_cast
    linarith only [hm',hp',hpp,hmp]
  have hb : 2*(Board.base m:ℝ) ≤ 39*(m:ℝ)^2+36*m := by
    exact_mod_cast Board.base_bound (show 2 ≤ m by omega)
  have ha' : (a:ℝ) ≤ 6 := by exact_mod_cast ha
  have hall : (Board.base m:ℝ) + E m p + 4*a + 7*b = n := by exact_mod_cast heq
  linarith only [hb,hsq,he,hslack,hm',ha',hall]

private theorem unused {l : ℝ} {n m p a b : ℕ} (hm : 3 ≤ m)
    (hl : 0 < l) (hlm : l*Real.sqrt n+2 ≤ (m:ℝ)) (ha : a ≤ 6)
    (heq : Board.base m + E m p + 4*a + 7*b = n) :
    ((30*l^2-1)/7)*n ≤ ((Board.H m - (a+b):ℕ):ℝ) := by
  have hmono := Nat.pow_le_pow_left (Nat.sub_le (m-1) 1) 2
  have hstrict := Nat.pow_lt_pow_left (show m-1 < m by omega) (by decide : 2 ≠ 0)
  have hcap := Board.total_capacity m
  have hi : 30*(m-1-1)^2 ≤ n + 7*(Board.H m - (a+b)) := by omega
  have hi' : 30*((m-1-1:ℕ):ℝ)^2 ≤ n + 7*((Board.H m - (a+b):ℕ):ℝ) := by
    exact_mod_cast hi
  rw [Nat.cast_sub (by omega : 1 ≤ m-1), Nat.cast_sub (by omega : 1 ≤ m),
    Nat.cast_one] at hi'
  have hsq := pow_le_pow_left₀ (mul_nonneg hl.le (Real.sqrt_nonneg n))
    (show l*Real.sqrt n ≤ (m:ℝ)-1-1 by linarith only [hlm]) 2
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
  linarith only [hi',hsq]

/-- The same grid and strip allowance as for the strict maxima leave
linearly many disjoint pairs of a full cavity and an empty cavity. -/
theorem budget_event {u v : ℝ} (hu : g < u) (huv : u < v) (hv : 39*v^2 < 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ m p : ℕ,
      (p:ℝ) ≤ allowance u v * Real.sqrt n →
      coord (1/L) (Real.sqrt n) (m,p) ∈ Set.Icc u v →
      Enough n m p ∧ Budget n m p c := by
  obtain ⟨_,_,hl,hr⟩ := allowance_bounds hu hv
  let ε := allowance u v
  let l := g+(u-g-ε)/2
  have hgl : g < l := by
    unfold l ε
    linarith only [hl]
  have hl' := g_pos.trans hgl
  have hhi : 0 < 30*l^2-1 := by
    have hsq := pow_lt_pow_left₀ hgl g_pos.le (by decide : 2 ≠ 0)
    rw [show g^2 = 1/30 from Real.sq_sqrt (by norm_num)] at hsq
    linarith
  have hlow : 0 < 2-39*v^2-36*ε := hr
  let c := min ((2-39*v^2-36*ε)/28) ((30*l^2-1)/7)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hq : 0 < 1/L := one_div_pos.mpr L_pos
  have hv' : v ≤ 1 := by nlinarith only [hv,g_pos,hu,huv]
  have hscale : 0 < u-ε-l := by unfold l ε; linarith only [hl]
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ), allocate_band hu huv hv,
    eventually_sqrt_mul hscale (2+1/L), Population.eventually_slack
      (show 0 < (2-39*v^2-36*ε)/2 by positivity) (by norm_num : (0:ℝ) ≤ 48) 40]
    with n hn halloc h₁ h₂
  intro m p hp ht
  have he := halloc m p hp ht
  refine ⟨he,?_⟩
  obtain ⟨hm,hpm,_,_,a,b,ha,hab,heq⟩ := he
  have hs : 0 < Real.sqrt n := by positivity
  obtain ⟨hlo,hhi'⟩ := Set.mem_Icc.mp ht
  change u ≤ ((m:ℝ)+alpha*p+1/L)/Real.sqrt n at hlo
  change ((m:ℝ)+alpha*p+1/L)/Real.sqrt n ≤ v at hhi'
  rw [le_div_iff₀ hs] at hlo
  rw [div_le_iff₀ hs] at hhi'
  have hap := mul_le_mul_of_nonneg_right alpha_lt_one.le (Nat.cast_nonneg p)
  have hmv : (m:ℝ) ≤ v*Real.sqrt n := by
    linarith only [hhi',hq,mul_nonneg alpha_pos.le (Nat.cast_nonneg p)]
  change (p:ℝ) ≤ ε * Real.sqrt n at hp
  have hlm : l*Real.sqrt n+2 ≤ (m:ℝ) := by linarith only [h₁,hap,hp,hlo]
  let t := min b (Board.H m - (a+b))
  have htc : c*n ≤ (t:ℝ) := by
    unfold t
    rw [Nat.cast_min]
    exact le_min
      ((mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n)).trans
        (occupied hm hpm hv' hmv hp h₂ ha heq))
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n)).trans
        (unused hm hl' hlm ha heq))
  have ht' : 0 < t := by exact_mod_cast (mul_pos hc (Nat.cast_pos.mpr hn)).trans_le htc
  exact ⟨a,b,t,ht',htc,min_le_left _ _,by unfold t; omega,heq⟩

end Jammed.Plane.Movable
