import Separation.JumpCross

/-! # A straight chain forced by axis-parallel contacts

For a horizontal contact only the horizontal velocity matters. Use that
coordinate's distance to the left wall if the sites form an unbroken
chain to it, and otherwise the signed distance to the right wall.
The vertical component is independent.
-/
noncomputable section
namespace Separation.Square.Jump
open Geometry Cube
open scoped RealInnerProductSpace Classical
variable {n : ℕ} {t : ℝ} {x : Fin n → Plane}

def Axis (x : Fin n → Plane) (t : ℝ) : Prop :=
  ∀ i j, edge x (t^2) i j → x i 0 = x j 0 ∨ x i 1 = x j 1

/-- Each position from the lower wall up to step k is occupied. -/
def Track (x : Fin n → Plane) (t : ℝ) (a : Fin 2) (b : ℝ) (k : ℕ) : Prop :=
  ∀ r : ℕ, r ≤ k → ∃ i, x i a = (r:ℝ)*t ∧ x i a.rev = b

/-- A straight chain of k contacts joining a pair of opposite walls. -/
def Straight (x : Fin n → Plane) (t : ℝ) (k : ℕ) : Prop :=
  (k:ℝ)*t = 1 ∧ ∃ a b, Track x t a b k

def AxisStep (x : Fin n → Plane) (t : ℝ) (a : Fin 2) (i j : Fin n) : Prop :=
  x j a = x i a + t ∧ x i a.rev = x j a.rev

variable {a : Fin 2} {i j : Fin n}

lemma axis_step_of_edge (ha : Axis x t) (he : edge x (t^2) i j) :
    ∃ a, AxisStep x t a i j ∨ AxisStep x t a j i := by
  have hh := he.2
  rw [norm_eq,PiLp.sub_apply,PiLp.sub_apply] at hh
  rcases ha i j he with h|h
  · rw [h,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add] at hh
    refine ⟨1,?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with e|e
    · exact Or.inr ⟨by linarith only [e],h.symm⟩
    exact Or.inl ⟨by linarith only [e],h⟩
  rw [h,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero] at hh
  refine ⟨0,?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with e|e
  · exact Or.inr ⟨by linarith only [e],h.symm⟩
  exact Or.inl ⟨by linarith only [e],h⟩

lemma AxisStep.inner (h : AxisStep x t a i j) (v : Fin n → Plane) :
    ⟪x i-x j,v i-v j⟫ = t*(v j a-v i a) := by
  obtain ⟨h₁,h₂⟩ := h
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  change (v i 0-v j 0)*(x i 0-x j 0) + (v i 1-v j 1)*(x i 1-x j 1) = _
  fin_cases a
  · change x i 1 = x j 1 at h₂
    change x j 0 = x i 0 + t at h₁
    change _ = t*(v j 0-v i 0)
    rw [h₁,h₂]
    ring
  change x i 0 = x j 0 at h₂
  change x j 1 = x i 1 + t at h₁
  change _ = t*(v j 1-v i 1)
  rw [h₁,h₂]
  ring

lemma axis_inner {v : Fin n → Plane} {p : ℝ}
    (ha : Axis x t) (he : edge x (t^2) i j)
    (hv : ∀ a i j, AxisStep x t a i j → v j a-v i a = p) :
    ⟪x i-x j,v i-v j⟫ = t*p := by
  obtain ⟨a,h|h⟩ := axis_step_of_edge ha he
  · rw [h.inner v,hv _ _ _ h]
  rw [← neg_sub (x j) (x i),← neg_sub (v j) (v i),inner_neg_left,inner_neg_right,
    neg_neg,h.inner v,hv _ _ _ h]

private def fromZero (x : Fin n → Plane) (t : ℝ) (a : Fin 2) (i : Fin n) : Prop :=
  ∃ k : ℕ, x i a = (k:ℝ)*t ∧ Track x t a (x i a.rev) k

private lemma zero_start (t : ℝ) (hi : x i a = 0) : fromZero x t a i := by
  refine ⟨0,by simpa using hi,fun r hr => ⟨i,?_,rfl⟩⟩
  simpa [Nat.eq_zero_of_le_zero hr] using hi

private lemma fromZero_iff (ht : 0 < t) (hi : 0 ≤ x i a)
    (h : AxisStep x t a i j) : fromZero x t a i ↔ fromZero x t a j := by
  obtain ⟨h₁,h₂⟩ := h
  constructor
  · rintro ⟨k,hk,hc⟩
    have hj : x j a = ((k+1:ℕ):ℝ)*t := by rw [h₁,hk,Nat.cast_succ,add_mul,one_mul]
    refine ⟨k+1,hj,fun r hr => ?_⟩
    rcases eq_or_lt_of_le hr with rfl|hr
    · exact ⟨j,hj,rfl⟩
    rw [← h₂]
    exact hc r (Nat.le_of_lt_succ hr)
  rintro ⟨k,hk,hc⟩
  cases k with
  | zero => rw [Nat.cast_zero,zero_mul] at hk; linarith
  | succ k =>
    rw [Nat.cast_succ,add_mul,one_mul] at hk
    refine ⟨k,by linarith only [h₁,hk],fun r hr => ?_⟩
    rw [h₂]
    exact hc r (by omega)

theorem axis_straight (ht : t ∈ breaks n)
    (hx : Old (allPairs (Fin n)) N B t x) (ha : Axis x t) :
    ∃ k : ℕ, Straight x t k := by
  by_contra h
  have hp := pos_of_break ht
  let c (i : Fin n) (a : Fin 2) := if fromZero x t a i then (0:ℝ) else 1
  let v (i : Fin n) : Plane := WithLp.toLp 2 (fun a => (x i a-c i a)/t)
  have hv (i a) : v i a = (x i a-c i a)/t := rfl
  apply no_velocity ht hx
  refine ⟨v,?_,?_⟩
  · intro i j he
    rw [← mul_one t]
    apply axis_inner ha he
    intro a i j hs
    have hi := (inside_iff.mpr (hx.1.2 i) a).1
    have hc : c i a = c j a := by simp only [c,fromZero_iff hp hi hs]
    rw [hv,hv,hc,hs.1,← sub_div,div_eq_iff hp.ne']
    ring
  intro i a hi
  have hc : c i a = x i a := by
    unfold c
    rcases hi with hi|hi
    · rw [if_pos (zero_start t hi),hi]
    have hn : ¬ fromZero x t a i := by
      rintro ⟨k,hk,hc⟩
      exact h ⟨k,hk.symm.trans hi,a,_,hc⟩
    rw [if_neg hn,hi]
  rw [hv,hc,sub_self,zero_div]

end Separation.Square.Jump
