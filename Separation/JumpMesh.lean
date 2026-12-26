import Separation.JumpTriples

/-! # A finite error bound for approximation by convex arcs

On an interval of length L, at most r-1 exceptions to midpoint convexity
force a uniform error of at least κ L² / (16 r²) against a strongly concave
target. The exceptions are counted in the *open* interval.
-/
noncomputable section
namespace Separation.Square.JumpMesh
open Set Filter Topology
open scoped Classical

def Bend (g : ℝ → ℝ) (a b κ : ℝ) : Prop :=
  ∀ x w : ℝ, 0 < w → a ≤ x-w → x+w ≤ b →
    g (x-w) + g (x+w) ≤ 2*g x - κ*w^2

variable {g f : ℝ → ℝ} {a b κ ε : ℝ} {D : Set ℝ}

/-- The sampling dimension is chosen after counting the allowed exceptions.
This avoids both an integer roundoff loss and a large-n hypothesis. -/
theorem error_floor (hab : a < b) (hc : Bend g a b κ)
    (herr : ∀ x ∈ Icc a b, |f x - g x| ≤ ε)
    (hD : D.Finite)
    (hmid : ∀ x y, a ≤ x → x < y → y ≤ b →
      Disjoint (Ioo x y) D → 2*f ((x+y)/2) ≤ f x + f y) :
    κ*(b-a)^2 ≤ 16*ε*((D.ncard:ℝ)+1)^2 := by
  let r := D.ncard + 1
  let w := (b-a)/(2*(r:ℝ))
  have hr : 0 < (r:ℝ) := by unfold r; positivity
  have hw : 0 < w := div_pos (sub_pos.mpr hab) (by positivity)
  have hw' : w*(2*(r:ℝ)) = b-a := div_mul_cancel₀ _ (by positivity)
  let c (i : Fin r) := a + (2*(i.val:ℝ)+1)*w
  have left (i : Fin r) : a ≤ c i-w := by
    unfold c
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) hw.le]
  have right (i : Fin r) : c i+w ≤ b := by
    have hi : (i.val:ℝ)+1 ≤ r := by exact_mod_cast i.isLt
    unfold c
    linarith [mul_le_mul_of_nonneg_right hi hw.le]
  have order (i j : Fin r) (h : i < j) : c i+w ≤ c j-w := by
    have hij : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
    unfold c
    linarith [mul_le_mul_of_nonneg_right hij hw.le]
  have sep : Pairwise (fun i j => Disjoint (Ioo (c i-w) (c i+w)) (Ioo (c j-w) (c j+w))) := by
    intro i j h
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases lt_or_gt_of_ne h with h'|h'
    · exact (not_lt_of_ge (order i j h')) (hy.1.trans hx.2)
    · exact (not_lt_of_ge (order j i h')) (hx.1.trans hy.2)
  by_contra! he
  have gap : 4*ε < κ*w^2 := by
    have he' : 16*ε*(r:ℝ)^2 < κ*(b-a)^2 := by simpa [r] using he
    rw [← hw'] at he'
    apply lt_of_mul_lt_mul_right _ (sq_nonneg (2*(r:ℝ)))
    linarith
  obtain ⟨s,hs,hsr,_⟩ := JumpTriples.many_breaks_on (D := D) (f := f) (F := g)
    gap sep (fun i => herr _ ⟨left i,by linarith [right i]⟩)
    (fun i => herr _ ⟨by linarith [left i],by linarith [right i]⟩)
    (fun i => herr _ ⟨by linarith [left i],right i⟩)
    (fun i => hc _ _ hw (left i) (right i)) (fun i hd => by
      have h := hmid _ _ (left i) (by linarith) (right i) hd
      rwa [show (c i-w+(c i+w))/2 = c i by ring] at h)
  have h := ncard_le_ncard hs hD
  rw [ncard_coe_finset,hsr] at h
  exact Nat.not_succ_le_self _ h

def root (n : ℕ) : ℝ := Real.sqrt (Real.sqrt n)

theorem root_eq (n : ℕ) : root n = (n:ℝ) ^ ((1:ℝ)/4) := by
  rw [root, Real.sqrt_eq_rpow,Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num

theorem root_top : Tendsto root atTop atTop := by
  have h : Tendsto Real.sqrt atTop atTop :=
    tendsto_atTop.mpr fun b => by
      filter_upwards [eventually_ge_atTop (b^2)] with x hx
      exact Real.le_sqrt_of_sq_le hx
  exact h.comp (h.comp tendsto_natCast_atTop_atTop)

variable {C : ℝ}

/-- A quantitative conversion retaining the constant in the finite estimate. -/
theorem root_bound (hκ : 0 < κ) (hC : 0 < C)
    {n r : ℕ} (hn : 0 < n)
    (he : κ*(b-a)^2 ≤ 16*(C/Real.sqrt n)*((r:ℝ)+1)^2) :
    (Real.sqrt κ*(b-a)/(4*Real.sqrt C))*root n ≤ (r:ℝ)+1 := by
  have hd : 0 < 4*Real.sqrt C := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hd]
  have hs : 0 < Real.sqrt n := by positivity
  have hq : κ*(b-a)^2 * Real.sqrt n ≤ 16*C*((r:ℝ)+1)^2 := by
    apply (le_div_iff₀ hs).mp
    convert he using 1
    ring
  refine le_of_sq_le_sq ?_ (by positivity)
  unfold root
  simp only [mul_pow,Real.sq_sqrt hκ.le,Real.sq_sqrt hC.le,Real.sq_sqrt hs.le]
  linarith

/-- Recover the asymptotic bound for the count itself, with no additive term. -/
theorem count_rate (hab : a < b) (hκ : 0 < κ) (hC : 0 < C)
    {r : ℕ → ℕ}
    (he : ∀ᶠ n : ℕ in atTop, κ*(b-a)^2 ≤ 16*(C/Real.sqrt n)*((r n:ℝ)+1)^2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c*(n:ℝ)^((1:ℝ)/4) ≤ r n := by
  let q := Real.sqrt κ*(b-a)/(4*Real.sqrt C)
  have hq : 0 < q := by unfold q; have := sub_pos.mpr hab; positivity
  refine ⟨q/2,by positivity,?_⟩
  filter_upwards [he, eventually_gt_atTop 0, root_top.eventually (eventually_ge_atTop (2/q))]
    with n h hn hbig
  have hl : q*root n ≤ (r n:ℝ)+1 := root_bound hκ hC hn h
  rw [← root_eq]
  linarith [(div_le_iff₀ hq).mp hbig]

end Separation.Square.JumpMesh
