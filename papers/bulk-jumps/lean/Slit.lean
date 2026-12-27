import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The finite estimate behind the tail argument

In the paper, a = sqrt(3)/2. The inequalities below hold for the
whole range [1/2,1]. 'load' is the contact load. The cone constraints
are obtained by testing the four straight diagonal runs to the two cuts.
The small errors here include both geometric errors and diagonal leakage.
-/
namespace BulkJumps.Slit
open Finset

structure Edge where
  load : ℝ
  dx : ℝ
  leftU : ℝ
  leftV : ℝ
  rightU : ℝ
  rightV : ℝ

noncomputable def Edge.cost (b : Edge) : ℝ :=
  (b.leftU - b.rightU)^2 + (b.leftV - b.rightV)^2

structure Inside (a eps u v : ℝ) : Prop where
  lo : -eps ≤ v
  hi : v ≤ 1 + eps
  bottom : u ≤ 2*a*(v+eps)
  top : u ≤ 2*a*(1-v+eps)

structure Good (a eps : ℝ) (b : Edge) : Prop where
  load : 0 ≤ b.load
  dx : 1/2 ≤ b.dx
  left : Inside a eps b.leftU b.leftV
  right : Inside a eps b.rightU b.rightV
  close : b.rightU ≤ b.leftU + eps
  square : (b.leftU - b.rightU)^2 ≤ eps

theorem edge_estimate {a eps : ℝ} {b : Edge}
    (ha : 1/2 ≤ a) (ha' : a ≤ 1)
    (he : 0 ≤ eps) (he' : eps ≤ 1/2) (h : Good a eps b) :
    b.load*b.cost ≤ 8*(b.load*b.dx)*(a - b.rightU + 4*eps) := by
  have ha0 : 0 < a := by linarith
  have hae := mul_le_mul_of_nonneg_right ha' he
  have hlo : -2 ≤ b.leftV - b.rightV := by linarith [h.left.lo, h.right.hi]
  have hhi : b.leftV - b.rightV ≤ 2 := by linarith [h.left.hi, h.right.lo]
  have hx : a * (b.leftV - b.rightV)^2 ≤ 2*(a - b.rightU) + 5*eps := by
    rcases le_total b.rightV b.leftV with hv|hv
    · have hl : 0 ≤ b.leftV - b.rightV := by linarith
      have hz := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hhi hl) ha0.le
      nlinarith [h.left.top, h.right.bottom, h.close]
    · have hl : 0 ≤ b.rightV - b.leftV := by linarith
      have hz := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (show b.rightV - b.leftV ≤ 2 by linarith) hl) ha0.le
      nlinarith [h.left.bottom, h.right.top, h.close]
  have hs : a * b.cost ≤ 2*(a - b.rightU + 4*eps) := by
    unfold Edge.cost
    nlinarith [mul_le_mul_of_nonneg_left h.square ha0.le]
  have hc : 0 ≤ b.cost := by unfold Edge.cost; positivity
  have had : 1 ≤ 4 * a * b.dx := by nlinarith [h.dx]
  have hcost : b.cost ≤ 8*b.dx*(a - b.rightU + 4*eps) := by
    nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ b.dx by linarith [h.dx]),
      mul_le_mul_of_nonneg_right had hc]
  nlinarith [mul_le_mul_of_nonneg_left hcost h.load]

variable {ι : Type}

noncomputable def Q (S : Finset ι) (b : ι → Edge) : ℝ :=
  ∑ i ∈ S, (b i).load * (b i).dx

noncomputable def T (S : Finset ι) (b : ι → Edge) : ℝ :=
  ∑ i ∈ S, (b i).load * (b i).dx * (b i).rightU

/-- Horizontal flux, vertical flux, and work over the same tail. -/
structure Balance (a eps err Aup Adown D q t : ℝ) : Prop where
  horizontal : 2*a*q ≤ Aup + Adown + err
  vertical : Adown ≤ Aup + err
  work : Aup - t ≤ D + err
  small : eps * q ≤ err

theorem tail_step {a eps err Aup Adown D Dleft g : ℝ}
    {S : Finset ι} {b : ι → Edge}
    (ha : 1/2 ≤ a) (ha' : a ≤ 1)
    (he : 0 ≤ eps) (he' : eps ≤ 1/2) (hg : 0 ≤ g)
    (good : ∀ i ∈ S, Good a eps (b i))
    (bal : Balance a eps err Aup Adown D (Q S b) (T S b))
    (inc : Dleft - D ≤ g/2 * ∑ i ∈ S, (b i).load * (b i).cost) :
    Dleft ≤ (1+4*g)*D + 24*g*err := by
  have heach := Finset.sum_le_sum
    (s := S) (fun i hi => edge_estimate ha ha' he he' (good i hi))
  have hsum : (∑ i ∈ S, 8*((b i).load*(b i).dx)*(a - (b i).rightU + 4*eps))
      = 8*(a*Q S b - T S b + 4*eps*Q S b) := by
    unfold Q T
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [hsum] at heach
  have hu : (∑ i ∈ S, (b i).load * (b i).cost) ≤ 8*(D + 6*err) := by
    nlinarith only [heach, bal.horizontal, bal.vertical, bal.work, bal.small]
  nlinarith only [inc, mul_le_mul_of_nonneg_left hu hg]

/-- D runs from the empty cut towards the wall. -/
theorem iterate {g : ℝ} (hg : 0 ≤ g) {D err : ℕ → ℝ} (n : ℕ)
    (start : D 0 = 0)
    (nonneg : ∀ i < n, 0 ≤ err i)
    (step : ∀ i < n, D (i+1) ≤ (1+4*g)*D i + 24*g*err i) :
    D n ≤ (1+4*g)^n * (24*g * ∑ i ∈ range n, err i) := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    have hprev := ih (fun i h => nonneg i (Nat.lt_succ_of_lt h))
      (fun i h => step i (Nat.lt_succ_of_lt h))
    have f0 : 0 ≤ 1+4*g := by positivity
    have grow : 1 ≤ (1+4*g)^(n+1) := one_le_pow₀ (by linarith)
    have en := nonneg n (Nat.lt_succ_self n)
    have en' : 0 ≤ 24*g*err n := by positivity
    refine le_trans (step n (Nat.lt_succ_self n)) ?_
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hprev f0)
      (show 24*g*err n ≤ (1+4*g)^(n+1)*(24*g*err n) by
        simpa using mul_le_mul_of_nonneg_right grow en')) ?_
    rw [Finset.sum_range_succ, pow_succ]
    exact le_of_eq (by ring)

end BulkJumps.Slit
