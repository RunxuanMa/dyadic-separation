import Jammed.RefinementBase
import Jammed.RefinementGrid
import Jammed.PopulationChecker

/-! # The population budget for extra strips

The strip allowance is a fixed positive multiple of √n on compact
subintervals of the open band. The original unextended array with one
fewer cell per side still accommodates the entire population.
-/

noncomputable section
namespace Jammed.Plane.Refinement
open Filter Jammed.Population

def g : ℝ := Real.sqrt (1/30)

def allowance (u v : ℝ) : ℝ := min g (min ((u-g)/2) ((2-39*v^2)/72))

theorem g_pos : 0 < g := by unfold g; positivity

theorem allowance_bounds {u v : ℝ} (hu : g < u) (hv : 39*v^2 < 2) :
    0 < allowance u v ∧ allowance u v ≤ g ∧ 0 < u-g-allowance u v ∧
      0 < 2-39*v^2-36*allowance u v := by
  have h₁ : allowance u v ≤ (u-g)/2 := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : allowance u v ≤ (2-39*v^2)/72 := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨lt_min g_pos (lt_min (by linarith only [hu]) (by linarith only [hv])),
    min_le_left _ _,by linarith only [h₁,hu],by linarith only [h₂,hv]⟩

def Enough (n m p : ℕ) : Prop :=
  3 ≤ m ∧ p ≤ m ∧ n ≤ 23*(m-1)^2+4*(m-1)+7*(m-1-1)^2 ∧
    (1/60:ℝ)*n ≤ Board.F m ∧
    ∃ a b : ℕ, a ≤ 6 ∧ a+b ≤ Board.H m ∧ Board.base m + E m p + 4*a + 7*b = n

theorem allocate_inner {n m p : ℕ} (hm : 3 ≤ m) (hp : p ≤ m)
    (hlo : Board.base m + E m p + 24 ≤ n) (hhi : n ≤ 30*(m-1-1)^2) :
    Enough n m p := by
  have hmono := Nat.pow_le_pow_left (Nat.sub_le (m-1) 1) 2
  have hstrict := Nat.pow_lt_pow_left (show m-1 < m by omega) (by decide : 2 ≠ 0)
  have hfull := Board.half_full (show 2 ≤ m by omega)
  have hcap := Board.total_capacity m
  have hF : (n:ℝ) ≤ 60*(Board.F m:ℝ) := by exact_mod_cast show n ≤ 60*Board.F m by omega
  obtain ⟨a,b,ha,hh,he,_⟩ :=
    Population.allocate (D := n-(Board.base m + E m p)) (H := Board.H m) (by omega) (by omega)
  exact ⟨hm,hp,by omega,by linarith only [hF],a,b,ha,hh,by omega⟩

private theorem room_bounds {n m p : ℕ} (hn : 0 < n)
    (hl : g*Real.sqrt n + 2 ≤ (m:ℝ)) (hp : (p:ℝ) ≤ g*Real.sqrt n) :
    3 ≤ m ∧ p ≤ m ∧ n ≤ 30*(m-1-1)^2 := by
  have hs : 0 < Real.sqrt n := by positivity
  have hm : 3 ≤ m := by
    have ht : 2 < m := by
      exact_mod_cast show (2:ℝ) < m by linarith only [hl,mul_pos g_pos hs]
    omega
  have hpm : p ≤ m := by exact_mod_cast show (p:ℝ) ≤ m by linarith only [hp,hl]
  have hsq := pow_le_pow_left₀ (mul_pos g_pos hs).le
    (show g*Real.sqrt n ≤ (m:ℝ)-1-1 by linarith only [hl]) 2
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n),
    show g^2 = 1/30 from Real.sq_sqrt (by norm_num)] at hsq
  have hu : (n:ℝ) ≤ 30*((m-1-1:ℕ):ℝ)^2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m-1),Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
    linarith only [hsq]
  exact ⟨hm,hpm,by exact_mod_cast hu⟩

private theorem cost {v ε : ℝ} {n m p : ℕ} (hv : v ≤ 1) (hm : 3 ≤ m)
    (hpm : p ≤ m) (hmv : (m:ℝ) ≤ v*Real.sqrt n) (hpe : (p:ℝ) ≤ ε*Real.sqrt n)
    (hslack : 40*Real.sqrt n + 48 ≤ (2-39*v^2-36*ε)*n) :
    Board.base m + E m p + 24 ≤ n := by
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
  exact_mod_cast show (Board.base m:ℝ) + E m p + 24 ≤ n by
    linarith only [hb,hsq,he,hslack,hm']

/-- Every selected pair is usable. The exceptional count a is always
at most six. The binary choices on the compulsory cells alone suffice. -/
theorem allocate_band {u v : ℝ} (hu : g < u) (huv : u < v) (hv : 39*v^2 < 2) :
    ∀ᶠ n : ℕ in atTop, ∀ m p : ℕ, (p:ℝ) ≤ allowance u v * Real.sqrt n →
      coord (1/L) (Real.sqrt n) (m,p) ∈ Set.Icc u v → Enough n m p := by
  obtain ⟨_,he,hl,hr⟩ := allowance_bounds hu hv
  have hv' : v ≤ 1 := by nlinarith only [hv,g_pos,hu,huv]
  have hq : 0 < 1/L := one_div_pos.mpr L_pos
  filter_upwards [eventually_ge_atTop 1, eventually_sqrt_mul hl (2+1/L),
    Population.eventually_slack hr (by norm_num : (0:ℝ) ≤ 48) 40] with n hn h₁ h₂
  intro m p hp ht
  have hs : 0 < Real.sqrt n := by positivity
  obtain ⟨hlo,hhi⟩ := Set.mem_Icc.mp ht
  change u ≤ ((m:ℝ)+alpha*p+1/L)/Real.sqrt n at hlo
  change ((m:ℝ)+alpha*p+1/L)/Real.sqrt n ≤ v at hhi
  rw [le_div_iff₀ hs] at hlo
  rw [div_le_iff₀ hs] at hhi
  have hap := mul_le_mul_of_nonneg_right alpha_lt_one.le (Nat.cast_nonneg p)
  obtain ⟨hm,hpm,hroom⟩ := room_bounds hn
    (show g*Real.sqrt n+2 ≤ (m:ℝ) by linarith only [hlo,hp,h₁,hap])
    (hp.trans (mul_le_mul_of_nonneg_right he hs.le))
  have hmv : (m:ℝ) ≤ v*Real.sqrt n := by
    linarith only [hhi,hq,mul_nonneg alpha_pos.le (Nat.cast_nonneg p)]
  exact allocate_inner hm hpm (cost hv' hm hpm hmv hp h₂) hroom

end Jammed.Plane.Refinement
