import Jammed.AlphabetDisk
import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.FieldSimp

/-! # The actual polygon and the circumdisk

The radius bound puts all feasible centers in a square whose four
corners are midpoints of sides of the dodecagon. Thus imposing only the
circumdisk bound is equivalent to requiring membership in the polygon.
-/

noncomputable section
namespace Jammed.Plane.Alphabet

def polygon : Set Pt := convexHull ℝ (shell : Set Pt)

structure InPolygon (S : Finset Pt) : Prop where
  inner : ∀ p ∈ S, p ∈ polygon
  rim : ∀ p ∈ S, ∀ i, 8 ≤ dist2 p (rimAt i)
  sep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 8 ≤ dist2 p q

theorem polygon_bound {p : Pt} (hp : p ∈ polygon) : dot p p ≤ T := by
  have hc : Convex ℝ {q : Pt | dot q q ≤ T} := by
    intro x hx y hy a b ha hb hab
    change dot x x ≤ T at hx
    change dot y y ≤ T at hy
    change dot (a • x + b • y) (a • x + b • y) ≤ T
    have he : dot (a • x + b • y) (a • x + b • y) =
        (a+b)*(a*dot x x + b*dot y y) - a*b*dist2 x y := by
      simp only [dot,dist2,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    rw [he,hab,one_mul]
    calc
      _ ≤ a*dot x x + b*dot y y :=
        sub_le_self _ (mul_nonneg (mul_nonneg ha hb) (by unfold dist2; positivity))
      _ ≤ a*T+b*T := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
      _ = _ := by rw [← add_mul,hab,one_mul]
  have hsub : (shell : Set Pt) ⊆ {q : Pt | dot q q ≤ T} := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    exact (rim_norm i).le
  exact convexHull_min hsub hc hp

private theorem side_mid (i j : Index) (p : Pt) (h : rimAt i + rimAt j = (2*p.1,2*p.2)) :
    p ∈ polygon := by
  have hv : Convex ℝ polygon := convex_convexHull _ _
  have hm (k) : rimAt k ∈ polygon := subset_convexHull ℝ _ (shell_mem k)
  have hx := hv (hm i) (hm j) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [← smul_add,h] at hx
  rwa [show (1/2 : ℝ) • (2*p.1,2*p.2) = p by ext <;> simp] at hx

private theorem weights {x : ℝ} (hx : -3 ≤ x ∧ x ≤ 3) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b = 1 ∧ a*(-(2+r))+b*(2+r) = x := by
  have hr : 0 < 2*(2+r) := by linarith only [r_pos]
  refine ⟨(2+r-x)/(2*(2+r)),(2+r+x)/(2*(2+r)),
    div_nonneg (by linarith only [r_lo,hx.2]) hr.le,
    div_nonneg (by linarith only [r_lo,hx.1]) hr.le,?_,?_⟩
  · rw [← add_div,div_eq_iff hr.ne']
    ring
  · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff hr.ne']
    ring

private theorem square_mem {x y : ℝ} (hx : -3 ≤ x ∧ x ≤ 3) (hy : -3 ≤ y ∧ y ≤ 3) :
    (x,y) ∈ polygon := by
  have hv : Convex ℝ polygon := convex_convexHull _ _
  have row (z : ℝ) (hl : (-(2+r),z) ∈ polygon) (hr : (2+r,z) ∈ polygon) :
      (x,z) ∈ polygon := by
    obtain ⟨a,b,ha,hb,he,hx'⟩ := weights hx
    have hm := hv hl hr ha hb he
    rw [show a • (-(2+r),z) + b • (2+r,z) = (x,z) by
      ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      · exact hx'
      · rw [← add_mul,he,one_mul]] at hm
    exact hm
  have ht : (x,2+r) ∈ polygon := by
    refine row (2+r) ?_ ?_
    · apply side_mid 4 5
      ext <;> norm_num [rimAt,B,rim,point,ev] <;> ring
    · apply side_mid 1 2
      ext <;> norm_num [rimAt,B,rim,point,ev] <;> ring
  have hb : (x,-(2+r)) ∈ polygon := by
    refine row (-(2+r)) ?_ ?_
    · apply side_mid 7 8
      ext <;> norm_num [rimAt,B,rim,point,ev] <;> ring
    · apply side_mid 10 11
      ext <;> norm_num [rimAt,B,rim,point,ev] <;> ring
  obtain ⟨a,b,ha,hb',he,hy'⟩ := weights hy
  have hm := hv hb ht ha hb' he
  rw [show a • (x,-(2+r)) + b • (x,2+r) = (x,y) by
    ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    · rw [← add_mul,he,one_mul]
    · exact hy'] at hm
  exact hm

theorem inner_polygon {p : Pt} (hp : dot p p ≤ 8) : p ∈ polygon := by
  unfold dot at hp
  have hx : -3 ≤ p.1 ∧ p.1 ≤ 3 := by
    constructor <;> nlinarith only [hp,mul_self_nonneg p.2]
  have hy : -3 ≤ p.2 ∧ p.2 ≤ 3 := by
    constructor <;> nlinarith only [hp,mul_self_nonneg p.1]
  exact square_mem hx hy

theorem polygon_iff (S : Finset Pt) : InPolygon S ↔ Feasible S := by
  exact ⟨fun h => ⟨fun _ hp => polygon_bound (h.inner _ hp),h.rim,h.sep⟩,
    fun h => ⟨fun _ hp => inner_polygon (inner h hp),h.rim,h.sep⟩⟩

end Jammed.Plane.Alphabet
