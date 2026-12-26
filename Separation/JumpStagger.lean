import Separation.JumpStaggerBase

/-! # Parameters and feasibility of the staggered rectangular grids

The vertical pitch is determined by fitting the height exactly. The
horizontal shift is chosen so nearest neighbours in a column are at unit
distance before rescaling. Distinct columns in adjacent rows cannot
be closer since the shift is less than half a lattice step.
-/
noncomputable section
namespace Separation.Square.Stagger
open Geometry Distance Cube

variable {m k : ℕ} {d h : ℝ}

theorem shape_exists (hm : 1 ≤ m) (hmk : m < k) (hkm : 9*k ≤ 10*m) :
    ∃ d h : ℝ, Shape m k d h := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmk' : (m:ℝ) < k := by exact_mod_cast hmk
  have hkm' : 9*(k:ℝ) ≤ 10*m := by exact_mod_cast hkm
  have hk : 0 < (k:ℝ) := by linarith
  let f (x : ℝ) := ((k:ℝ)*x)^2 + ((m:ℝ)+x)^2
  have hf : Continuous f :=
    ((continuous_const.mul continuous_id').pow 2).add ((continuous_const.add continuous_id').pow 2)
  have h₀ : f 0 < (k:ℝ)^2 := by
    unfold f
    nlinarith only [hmk',hm']
  have h₁ : (k:ℝ)^2 < f (1/2) := by
    unfold f
    nlinarith only [hm',pow_le_pow_left₀ (by positivity) hkm' 2,sq_nonneg (k:ℝ)]
  obtain ⟨d,hd,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/2)
    hf.continuousOn (show (k:ℝ)^2 ∈ Set.Icc (f 0) (f (1/2)) from ⟨h₀.le,h₁.le⟩)
  have hd' : 0 < d := hd.1.lt_of_ne (fun h => h₀.ne (h.symm ▸ he))
  have hd'' : d < 1/2 := hd.2.lt_of_ne (fun h => h₁.ne (h ▸ he.symm))
  let h := ((m:ℝ)+d)/k
  have e : (m:ℝ)+d = (k:ℝ)*h := (mul_div_cancel₀ _ hk.ne').symm
  refine ⟨d,h,hm,by omega,hd',hd'',by unfold h;positivity,?_,e⟩
  have eq : ((k:ℝ)*d)^2 + ((m:ℝ)+d)^2 = (k:ℝ)^2 := he
  rw [e,mul_pow,mul_pow,← mul_add] at eq
  exact mul_left_cancel₀ (pow_ne_zero 2 hk.ne') (by rw [mul_one];exact eq)

private lemma int_gap {i j : ℕ} (hne : i ≠ j) : 1 ≤ |(i:ℝ)-j| := by
  rcases lt_or_gt_of_ne hne with h|h
  · have hh : (i:ℝ) + 1 ≤ j := by exact_mod_cast h
    linarith [neg_le_abs ((i:ℝ)-j)]
  have hh : (j:ℝ) + 1 ≤ i := by exact_mod_cast h
  linarith [le_abs_self ((i:ℝ)-j)]

private lemma offset_bounds (H : Shape m k d h) (j : ℕ) :
    0 ≤ off j d ∧ off j d ≤ d := by
  unfold off
  split <;> simp [H.dpos.le]

private lemma x_gap (H : Shape m k d h) {i j r s : ℕ} (hd : i ≠ r ∨ j % 2 ≠ s % 2) :
    d ≤ |((i:ℝ)+off j d) - ((r:ℝ)+off s d)| := by
  rcases eq_or_ne i r with e|ne
  · subst r
    rw [add_sub_add_left_eq_sub]
    have hne := hd.resolve_left (not_not.mpr rfl)
    unfold off
    split_ifs <;> first | omega | simp [abs_of_pos H.dpos]
  have hj := offset_bounds H j
  have hs := offset_bounds H s
  rcases lt_or_gt_of_ne ne with h'|h'
  · have hh : (i:ℝ) + 1 ≤ r := by exact_mod_cast h'
    apply le_trans _ (neg_le_abs _)
    linarith [H.dlt]
  have hh : (r:ℝ) + 1 ≤ i := by exact_mod_cast h'
  apply le_trans _ (le_abs_self _)
  linarith [H.dlt]

private lemma lattice_gap (H : Shape m k d h) {i j r s : ℕ} (hne : i ≠ r ∨ j ≠ s) :
    1 ≤ (((i:ℝ)+off j d)-((r:ℝ)+off s d))^2 + ((j:ℝ)*h-(s:ℝ)*h)^2 := by
  rcases eq_or_ne j s with e|ne
  · subst s
    have hi := hne.resolve_right (not_not.mpr rfl)
    rw [add_sub_add_right_eq_sub,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero,← sq_abs]
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one (int_gap hi) 2
  rw [← sub_mul,mul_pow,← sq_abs ((j:ℝ)-s)]
  by_cases hxy : i ≠ r ∨ j % 2 ≠ s % 2
  · have hx := pow_le_pow_left₀ H.dpos.le (x_gap H hxy) 2
    rw [sq_abs] at hx
    have hy := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one (int_gap ne) 2)
      (sq_nonneg h)
    linarith only [H.unit,hx,hy]
  push_neg at hxy
  have hj : 2 ≤ |(j:ℝ)-s| := by
    rcases lt_or_gt_of_ne ne with h'|h'
    · have hh : (j:ℝ)+2 ≤ s := by exact_mod_cast (by omega : j+2 ≤ s)
      linarith [neg_le_abs ((j:ℝ)-s)]
    have hh : (s:ℝ)+2 ≤ j := by exact_mod_cast (by omega : s+2 ≤ j)
    linarith [le_abs_self ((j:ℝ)-s)]
  have hh : 1 ≤ (2:ℝ)^2*h^2 := by
    nlinarith only [H.unit,H.dlt,H.dpos]
  exact hh.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hj 2)
    (sq_nonneg h)).trans (le_add_of_nonneg_left (sq_nonneg _)))

theorem grid_ok (H : Shape m k d h) :
    grid (m := m) (k := k) d h ∈ levelAt N B (1/((m:ℝ)+d)) := by
  have hl : 0 < (m:ℝ)+d := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) H.dpos
  constructor
  · intro p q hpq
    have hne : p.1.val ≠ q.1.val ∨ p.2.val ≠ q.2.val := by
      by_contra! hh
      exact hpq (Prod.ext (Fin.ext hh.1) (Fin.ext hh.2))
    rw [add_zero,norm_eq,PiLp.sub_apply,PiLp.sub_apply]
    change (1/((m:ℝ)+d))^2 ≤
      (((p.1.val:ℝ)+off p.2.val d)/((m:ℝ)+d)-((q.1.val:ℝ)+off q.2.val d)/((m:ℝ)+d))^2 +
      ((p.2.val:ℝ)*h/((m:ℝ)+d)-(q.2.val:ℝ)*h/((m:ℝ)+d))^2
    rw [← sub_div,← sub_div,div_pow,div_pow,div_pow,← add_div,one_pow]
    exact div_le_div_of_nonneg_right (lattice_gap H hne) (sq_nonneg _)
  intro p
  apply inside_iff.mp
  intro a
  fin_cases a
  · change 0 ≤ ((p.1.val:ℝ)+off p.2.val d)/((m:ℝ)+d) ∧
      ((p.1.val:ℝ)+off p.2.val d)/((m:ℝ)+d) ≤ 1
    have hi : (p.1.val:ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ p.1.isLt
    obtain ⟨ho,ho'⟩ := offset_bounds H p.2.val
    exact ⟨by positivity,(div_le_one hl).mpr (add_le_add hi ho')⟩
  change 0 ≤ (p.2.val:ℝ)*h/((m:ℝ)+d) ∧ (p.2.val:ℝ)*h/((m:ℝ)+d) ≤ 1
  have hj : (p.2.val:ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ p.2.isLt
  have hh := H.hpos
  exact ⟨by positivity,(div_le_one hl).mpr ((mul_le_mul_of_nonneg_right hj hh.le).trans_eq H.fit.symm)⟩

end Separation.Square.Stagger
