import Separation.JumpWindow

/-! # Slicing a blocked configuration with a vertical line

For each cut missing all vertices we record a contact across it. The
unoriented direction of a nonvertical contact is encoded by its slope.
-/
noncomputable section
namespace Separation.Square.Jump
open Cube Geometry Finset
open scoped Classical RealInnerProductSpace
variable {n : ℕ} {x : Fin n → Plane} {I : Finset (Fin n)} {t : ℝ}

/-- Vertical contacts are encoded by none. The other directions are
ordinary slopes, invariant under interchange of the two endpoints. -/
def slope (x : Fin n → Plane) (i j : Fin n) : ℝ :=
  (x j 1 - x i 1) / (x j 0 - x i 0)

def direction (x : Fin n → Plane) (ij : Fin n × Fin n) : Option ℝ :=
  if x ij.1 0 = x ij.2 0 then none else some (slope x ij.1 ij.2)

def directions (x : Fin n → Plane) (t : ℝ) (I : Finset (Fin n)) :=
  ((I ×ˢ I).filter fun e => edge x (t^2) e.1 e.2).image (direction x)

namespace Slice
def Cut (x : Fin n → Plane) (u : ℝ) : Prop :=
  0 < u ∧ u < 1 ∧ ∀ i, x i 0 ≠ u

def Across (x : Fin n → Plane) (t : ℝ) (I : Finset (Fin n)) (u : ℝ)
    (i j : Fin n) : Prop :=
  i ∈ I ∧ j ∈ I ∧ edge x (t^2) i j ∧ x i 0 < u ∧ u < x j 0

variable {i j : Fin n} {u p : ℝ}

lemma Across.mem (h : Across x t I u i j) :
    some (slope x i j) ∈ directions x t I := by
  exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨h.1,h.2.1⟩,h.2.2.1⟩,
    if_neg (h.2.2.2.1.trans h.2.2.2.2).ne⟩

lemma diff (ht : 0 < t) (he : edge x (t^2) i j) (a : Fin 2) :
    |x i a - x j a| ≤ t := by
  have h := PiLp.norm_apply_le (x i-x j) a
  rwa [Real.norm_eq_abs,PiLp.sub_apply,(sq_eq_sq₀ (norm_nonneg _) ht.le).mp he.2] at h

lemma across (hb : Blocked x (t^2) I) (hi : I.Nonempty) (hc : Cut x u) :
    ∃ i j, Across x t I u i j := by
  let w := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let v (i : Fin n) := if x i 0 < u then w else -w
  by_contra h
  have order (a) (ha : a ∈ I) (b) (hb : b ∈ I) (he : edge x (t^2) a b)
      (ha' : x a 0 < u) : x b 0 < u :=
    lt_of_not_ge fun h' => h ⟨a,b,ha,hb,he,ha',lt_of_le_of_ne h' (hc.2.2 b).symm⟩
  obtain ⟨a,ha⟩ := hi
  have hv : v a ≠ 0 := by
    intro he
    have he' := congrArg (fun y : Plane => y 0) he
    by_cases hh : x a 0 < u <;> simp [v,w,hh] at he'
  apply hv
  apply hb v _ _ a ha
  · intro i hi j hj he
    have iff' := Iff.intro (order i hi j hj he) (order j hj i hi he.symm)
    simp [v,iff']
  intro i _ a
  fin_cases a
  · constructor
    · intro hh
      have h' : x i 0 < u := hh.symm ▸ hc.1
      simp [v,w,h']
    · intro hh
      have h' : ¬ x i 0 < u := by change x i 0 = 1 at hh; rw [hh];exact hc.2.1.not_gt
      simp [v,w,h']
  by_cases h' : x i 0 < u <;> simp [v,w,h']

def sign (s : Bool) : ℝ := if s then 1 else -1

def side (x : Fin n → Plane) (z : Plane) (s : Bool) (i : Fin n) :=
  0 < sign s * (x i 1-z 1)

def cost (x : Fin n → Plane) (s : Bool) (p : ℝ) (i : Fin n) :=
  sign s * (x i 1-p*x i 0)

variable {s : Bool} {z : Plane}

lemma descent (hb : Blocked x (t^2) I) (hz : Inside z)
    (hi : i ∈ I) (ha : 0 < x i 0) (ha' : x i 0 < 1) (hs : side x z s i) (p : ℝ) :
    ∃ j ∈ I, edge x (t^2) i j ∧ cost x s p j < cost x s p i := by
  let w : Plane := WithLp.toLp 2 ![sign s * p, -sign s]
  have hw : w ≠ 0 := by
    intro h
    have h' : -sign s = 0 := congrArg (fun y : Plane => y 1) h
    cases s <;> norm_num [sign] at h'
  let v (a : Fin n) := if a = i then w else 0
  by_contra! h
  have hh (a) (ha : a ∈ I) (he : edge x (t^2) i a) :
      0 ≤ ⟪x i-x a,v i-v a⟫ := by
    have hc := h a ha he
    have hn := he.1.symm
    simp only [v,ite_true,if_neg hn,sub_zero]
    have heq : ⟪x i-x a,w⟫ = cost x s p a-cost x s p i := by
      simp [w,cost,PiLp.inner_apply,Fin.sum_univ_two]
      ring
    exact heq.symm ▸ sub_nonneg.mpr hc
  apply hw
  rw [← show v i = w from if_pos rfl]
  apply hb v _ _ i hi
  · intro a ha b hb he
    by_cases e : a = i
    · exact e.symm ▸ hh b hb (e ▸ he)
    by_cases e' : b = i
    · subst b
      rw [← neg_sub (x i),← neg_sub (v i),inner_neg_left,inner_neg_right,neg_neg]
      exact hh a ha he.symm
    simp [v,e,e']
  intro a _ k
  by_cases h' : a = i
  · subst a
    rw [show v i = w from if_pos rfl]
    fin_cases k
    · exact ⟨fun e => (ha.ne' e).elim,fun e => (ha'.ne e).elim⟩
    change (x i 1 = 0 → 0 ≤ -sign s) ∧ (x i 1 = 1 → -sign s ≤ 0)
    have h₀ := hz 1
    cases s <;> norm_num [side,sign] at hs ⊢ <;> intro e <;> linarith
  simp [v,h']

end Slice
end Separation.Square.Jump
