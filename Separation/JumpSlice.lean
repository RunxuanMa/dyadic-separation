import Separation.JumpCutLine

/-! # A least intersection on one side of an empty horizontal corridor

At a cut u use the lowest upper edge or the highest lower edge. A
supporting intercept at the cut forbids another crossing from below.
-/
noncomputable section
namespace Separation.Square.Jump.Slice
open Cube Geometry Finset
open scoped Classical

variable {n : ℕ} {x : Fin n → Plane} {I : Finset (Fin n)} {z : Plane}
  {t u p q R : ℝ} {i j : Fin n} {s : Bool}

def mix (x : Fin n → Plane) (u : ℝ) (f : Fin n → ℝ) (i j : Fin n) :=
  ((x j 0-u)*f i+(u-x i 0)*f j)/(x j 0-x i 0)

def height (x : Fin n → Plane) (s : Bool) (i : Fin n) := sign s * x i 1

lemma mix_cost (ha : Across x t I u i j) (s : Bool) (p : ℝ) :
    mix x u (cost x s p) i j = mix x u (height x s) i j - sign s * p * u := by
  have h : 0 < x j 0-x i 0 := sub_pos.mpr (ha.2.2.2.1.trans ha.2.2.2.2)
  unfold mix cost height
  field_simp
  ring

lemma mix_lt {f : Fin n → ℝ} (ha : Across x t I u i j) (hi : f i ≤ q) (hj : f j ≤ q)
    (h : f i < q ∨ f j < q) : mix x u f i j < q := by
  obtain ⟨_,_,_,l,r⟩ := ha
  rw [mix,div_lt_iff₀ (sub_pos.mpr (l.trans r))]
  have h₁ := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr r.le)
  have h₂ := mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr l.le)
  rcases h with h|h
  · linarith only [h₂,mul_lt_mul_of_pos_left h (sub_pos.mpr r)]
  linarith only [h₁,mul_lt_mul_of_pos_left h (sub_pos.mpr l)]

lemma same_cost (ha : Across x t I u i j) (s : Bool) :
    cost x s (slope x i j) i = cost x s (slope x i j) j := by
  have h : 0 < x j 0-x i 0 := sub_pos.mpr (ha.2.2.2.1.trans ha.2.2.2.2)
  unfold cost slope
  field_simp
  ring

lemma side_move (ht : 0 < t) (h : ∀ i, R ≤ ‖x i-z‖)
    (he : edge x (t^2) i j) (hs : side x z s i)
    (hi : |x i 0 - z 0| + t < R) : side x z s j := by
  have hm := (h i).trans (mass_ge (x i-z))
  simp only [mass,PiLp.sub_apply] at hm
  have hd := abs_le.mp (diff ht he 1)
  cases s <;> norm_num [side,sign] at hs ⊢
  · rw [abs_of_neg (by linarith : x i 1-z 1 < 0)] at hm
    linarith
  rw [abs_of_pos (by linarith : 0 < x i 1-z 1)] at hm
  linarith

structure Record (x : Fin n → Plane) (t : ℝ) (I : Finset (Fin n)) (z : Plane)
    (u : ℝ) (s : Bool) (p : ℝ) : Prop where
  cut : Cut x u
  mem : some p ∈ directions x t I
  witness : ∃ i j, Across x t I u i j ∧ side x z s i ∧ side x z s j ∧
    cost x s p i = cost x s p j ∧
    ∀ a b, Across x t I u a b → side x z s a → side x z s b →
      cost x s p i ≤ mix x u (cost x s p) a b

theorem record_exists (hb : Blocked x (t^2) I) (hi : I.Nonempty)
    (ht : 0 < t) (h : ∀ i, R ≤ ‖x i-z‖) (hc : Cut x u)
    (hu : |u-z 0| + 2*t < R) : ∃ s p, Record x t I z u s p := by
  obtain ⟨a,b,hab⟩ := across hb hi hc
  have hl : |x a 0 - z 0| + t < R := by
    have he := abs_le.mp (diff ht hab.2.2.1 0)
    obtain ⟨h₁,h₂⟩ := abs_le.mp (le_refl |u-z 0|)
    rw [← lt_sub_iff_add_lt,abs_lt]
    constructor <;> linarith [hab.2.2.2.1,hab.2.2.2.2]
  have ht' : x a 1 ≠ z 1 := by
    intro e
    have hm := (h a).trans (mass_ge (x a-z))
    simp only [mass,PiLp.sub_apply,e,sub_self,abs_zero,add_zero] at hm
    linarith
  obtain ⟨s,hsa⟩ : ∃ s, side x z s a := by
    rcases lt_or_gt_of_ne ht' with l|r
    · exact ⟨false,by norm_num [side,sign];linarith⟩
    exact ⟨true,by norm_num [side,sign];linarith⟩
  let E := (univ : Finset (Fin n × Fin n)).filter fun e =>
    Across x t I u e.1 e.2 ∧ side x z s e.1 ∧ side x z s e.2
  have he : (a,b) ∈ E := mem_filter.mpr ⟨mem_univ _,
    hab,hsa,side_move ht h hab.2.2.1 hsa hl⟩
  obtain ⟨⟨i,j⟩,hm,hle⟩ := exists_min_image E
    (fun e => mix x u (height x s) e.1 e.2) ⟨_,he⟩
  obtain ⟨ha,hsi,hsj⟩ := (mem_filter.mp hm).2
  have hq := same_cost ha s
  refine ⟨s,slope x i j,hc,ha.mem,i,j,ha,hsi,hsj,hq,?_⟩
  intro c d hcd hsc hsd
  have hmin : mix x u (height x s) i j ≤ mix x u (height x s) c d :=
    hle (c,d) (mem_filter.mpr ⟨mem_univ _,hcd,hsc,hsd⟩)
  have hm : cost x s (slope x i j) i = mix x u (cost x s (slope x i j)) i j := by
    have hh : 0 < x j 0-x i 0 := sub_pos.mpr (ha.2.2.2.1.trans ha.2.2.2.2)
    change cost x s (slope x i j) i = cost x s (slope x i j) j at hq
    rw [mix,hq,eq_div_iff hh.ne']
    ring
  rw [hm,mix_cost ha,mix_cost hcd]
  exact sub_le_sub hmin le_rfl
end Separation.Square.Jump.Slice
