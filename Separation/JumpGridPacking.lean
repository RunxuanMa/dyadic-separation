import Separation.SquareGrowth

/-! # A strictly separated competitor for an even square grid -/
noncomputable section
namespace Separation.Square.JumpGrid
open Geometry Distance

abbrev Site (m : ℕ) := (Fin m × Fin m) × Bool × Bool

def length (m : ℕ) : ℝ := 2 * (m : ℝ) - 1

def shift (i j : ℕ) : ℝ := 98/100 * i + 21/100 * ↑(j % 2)

def reflect (m : ℕ) (b : Bool) (z : ℝ) := if b then length m - z else z

def place (m : ℕ) (x y : ℝ) (u v : Bool) : Plane :=
  WithLp.toLp 2 ![reflect m u x / length m, reflect m v y / length m]

def alt {m : ℕ} (p : Site m) : Plane :=
  place m (shift p.1.1.val p.1.2.val) (shift p.1.2.val p.1.1.val) p.2.1 p.2.2

private lemma height_bound {m : ℕ} (hm : 100 ≤ m) (i j : Fin m) :
    0 ≤ shift i.val j.val ∧ 2 * shift i.val j.val + 2 ≤ length m := by
  have hm' : (100 : ℝ) ≤ m := by exact_mod_cast hm
  have hi : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
  have hj : ((j.val % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show j.val % 2 ≤ 1 by omega)
  unfold shift length
  exact ⟨by positivity, by linarith⟩

private lemma reflect_inside {m : ℕ} (hm : 100 ≤ m) (i j : Fin m) (u : Bool) :
    0 ≤ reflect m u (shift i.val j.val) / length m ∧
      reflect m u (shift i.val j.val) / length m ≤ 1 := by
  obtain ⟨ha,hb⟩ := height_bound hm i j
  have hl : 0 < length m := by linarith
  rw [le_div_iff₀ hl, div_le_iff₀ hl]
  cases u <;> simp only [reflect, Bool.false_eq_true, if_false, if_true] <;>
    constructor <;> linarith

private lemma across {m : ℕ} (hm : 100 ≤ m) (i j k l : Fin m) (u v : Bool)
    (huv : u ≠ v) :
    4 ≤ (reflect m u (shift i.val j.val) - reflect m v (shift k.val l.val))^2 := by
  have hi := (height_bound hm i j).2
  have hk := (height_bound hm k l).2
  cases u <;> cases v <;> first | contradiction | simp [reflect]
  · have h : shift i.val j.val - (length m - shift k.val l.val) ≤ -2 := by linarith
    nlinarith
  · have h : length m - shift i.val j.val - shift k.val l.val ≥ 2 := by linarith
    nlinarith

private lemma shifted_gap (i j k l : ℕ) (h : i ≠ k) :
    (77/100 : ℝ)^2 ≤ (shift i j - shift k l)^2 := by
  have hj : ((j % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show j % 2 ≤ 1 by omega)
  have hl : ((l % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show l % 2 ≤ 1 by omega)
  rcases lt_or_gt_of_ne h with h'|h'
  · have hi : (i : ℝ) + 1 ≤ k := by exact_mod_cast h'
    have hg : shift i j - shift k l ≤ -(77/100) := by
      unfold shift
      linarith [Nat.cast_nonneg (α := ℝ) (l % 2)]
    nlinarith only [hg]
  have hk : (k : ℝ) + 1 ≤ i := by exact_mod_cast h'
  have hg : 77/100 ≤ shift i j - shift k l := by
    unfold shift
    linarith [Nat.cast_nonneg (α := ℝ) (j % 2)]
  nlinarith only [hg]

private lemma shifted_row_lt (i j k : ℕ) (h : i < k) :
    (1001/1000 : ℝ)^2 ≤ (shift i j - shift k j)^2 + (shift j i - shift j k)^2 := by
  have hx : shift i j - shift k j ≤ -(98/100) := by
    have hi : (i : ℝ) + 1 ≤ k := by exact_mod_cast h
    unfold shift
    linarith
  have hx' : (98/100 : ℝ)^2 ≤ (shift i j - shift k j)^2 := by nlinarith only [hx]
  by_cases hh : i + 2 ≤ k
  · have hx2 : shift i j - shift k j ≤ -(196/100) := by
      have hi : (i : ℝ) + 2 ≤ k := by exact_mod_cast hh
      unfold shift
      linarith
    nlinarith only [hx2, sq_nonneg (shift j i - shift j k)]
  have hy : (shift j i - shift j k)^2 = (21/100 : ℝ)^2 := by
    have hm : i % 2 = 0 ∧ k % 2 = 1 ∨ i % 2 = 1 ∧ k % 2 = 0 := by omega
    rcases hm with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> norm_num [shift,h₁,h₂]
  linarith only [hx',hy]

private lemma shifted_row (i j k : ℕ) (h : i ≠ k) :
    (1001/1000 : ℝ)^2 ≤ (shift i j - shift k j)^2 + (shift j i - shift j k)^2 := by
  rcases lt_or_gt_of_ne h with hh|hh
  · exact shifted_row_lt i j k hh
  linarith only [shifted_row_lt k j i hh]

private lemma same_quadrant (i j k l : ℕ) (hne : i ≠ k ∨ j ≠ l) :
    (1001/1000 : ℝ)^2 ≤ (shift i j - shift k l)^2 + (shift j i - shift l k)^2 := by
  by_cases hi : i = k
  · subst k
    rw [add_comm]
    exact shifted_row j i l (hne.resolve_left (by simp))
  by_cases hj : j = l
  · subst l
    exact shifted_row i j k hi
  linarith only [shifted_gap i j k l hi,shifted_gap j i l k hj]

private lemma reflect_sq (m : ℕ) (b : Bool) (x y : ℝ) :
    (reflect m b x - reflect m b y)^2 = (x-y)^2 := by
  cases b <;> simp [reflect]; ring

theorem alt_margin {m : ℕ} (hm : 100 ≤ m) :
    alt (m := m) ∈ levelAt N B ((1001/1000)/length m) := by
  have hm' : (100 : ℝ) ≤ m := by exact_mod_cast hm
  have hl : 0 < length m := by unfold length; linarith
  constructor
  · rintro ⟨⟨i,j⟩,u,v⟩ ⟨⟨k,l⟩,w,z⟩ hne
    rw [add_zero, norm_eq, PiLp.sub_apply, PiLp.sub_apply]
    change _ ≤ (reflect m u (shift i.val j.val) / length m -
      reflect m w (shift k.val l.val) / length m)^2 +
      (reflect m v (shift j.val i.val) / length m -
      reflect m z (shift l.val k.val) / length m)^2
    rw [← sub_div,← sub_div,div_pow,div_pow,div_pow,div_pow,← add_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    by_cases hu : u = w
    · subst w
      by_cases hv : v = z
      · subst z
        rw [← div_pow,reflect_sq,reflect_sq]
        apply same_quadrant
        by_contra! he
        exact hne (by rw [Fin.ext he.1, Fin.ext he.2])
      linarith only [across hm j i l k v z hv,
        sq_nonneg (reflect m u (shift i.val j.val) - reflect m u (shift k.val l.val))]
    linarith only [across hm i j k l u w hu,
      sq_nonneg (reflect m v (shift j.val i.val) - reflect m z (shift l.val k.val))]
  rintro ⟨⟨i,j⟩,u,v⟩
  apply inside_iff.mp
  intro a
  fin_cases a
  · exact reflect_inside hm i j u
  exact reflect_inside hm j i v

theorem alt_ok {m : ℕ} (hm : 100 ≤ m) :
    ∃ t : ℝ, 1 / length m < t ∧ alt (m := m) ∈ levelAt N B t := by
  have hm' : (100 : ℝ) ≤ m := by exact_mod_cast hm
  have hl : 0 < length m := by unfold length; linarith
  exact ⟨(1001/1000)/length m, (div_lt_div_iff_of_pos_right hl).mpr (by norm_num), alt_margin hm⟩

end Separation.Square.JumpGrid
