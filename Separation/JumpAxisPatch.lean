import Separation.JumpAxis
import Separation.JumpTriangular
import Separation.JumpSwapBase

/-! # Repacking a corner of a square grid at a higher local density -/
noncomputable section
namespace Separation.Square.Jump.AxisPatch
open Geometry JumpCorner Finset
open scoped Classical
variable {n k : ℕ} {t : ℝ} {x : Fin n → Plane} {p : Plane}

def Box (p q : Plane) (r : ℝ) : Prop := ∀ a, |q a-p a| ≤ r

lemma Box.close {q : Plane} {r : ℝ} (h : Box p q r) : ‖q-p‖ ≤ 2*r := by
  refine (mass_ge _).trans ?_
  simp only [mass,PiLp.sub_apply]
  linarith only [h 0,h 1]

lemma Box.dist {q w : Plane} (h : Box p q (100*t))
    (hw : ¬ Box p w (101*t)) : t ≤ ‖q-w‖ := by
  unfold Box at hw
  push_neg at hw
  obtain ⟨a,ha⟩ := hw
  have hb := abs_sub_le (w a) (q a) (p a)
  have hc := side_bound w q a
  rw [norm_sub_rev] at hc
  linarith only [ha,hb,h a,hc]

theorem patch (hp : Corner p) (ht : 0 < t) (ht' : t ≤ 1/100) :
    ∃ y : Fin 10405 → Plane, (∀ i, Inside (y i) ∧ Box p (y i) (100*t)) ∧
      ∀ i j, i ≠ j → t ≤ ‖y i-y j‖ := by
  obtain ⟨z,hz⟩ := triangle_feasible 10405
  have hα := alpha_pos
  have hb : alpha ≤ 9/10 := by nlinarith [alpha_sq]
  have hs : (Real.sqrt (alpha*(10405:ℕ))+1)⁻¹ ≥ (1:ℝ)/100 := by
    rw [← one_div,ge_iff_le,div_le_div_iff₀ (by norm_num) (by positivity)]
    have hh : Real.sqrt (alpha*(10405:ℕ)) ≤ 99 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num,by push_cast; linarith⟩
    linarith
  let y (i : Fin 10405) : Plane := WithLp.toLp 2 (fun a =>
    p a + sign (p a) * (100*t*z i a))
  have ye (i a) : y i a = p a + sign (p a) * (100*t*z i a) := rfl
  refine ⟨y,fun i => ?_,fun i j hij => ?_⟩
  · have hb' (a) : 0 ≤ 100*t*z i a ∧ 100*t*z i a ≤ 100*t := by
      have ha := inside_iff.mpr (hz.2 i) a
      exact ⟨mul_nonneg (by positivity) ha.1,mul_le_of_le_one_right (by positivity) ha.2⟩
    constructor <;> intro a <;> rw [ye]
    · rcases hp a with e|e <;> norm_num [sign,e] <;>
        constructor <;> linarith [(hb' a).1,(hb' a).2]
    rcases hp a with e|e <;> norm_num [sign,e,abs_of_nonneg (hb' a).1] <;>
      exact (hb' a).2
  have he (a) : ((y i-y j) a)^2 = (100*t)^2*((z i-z j) a)^2 := by
    rw [PiLp.sub_apply,PiLp.sub_apply,ye,ye]
    unfold sign
    split <;> ring
  have hg := hz.1 i j hij
  have h0 := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/100) hs 2).trans
    (by simpa only [add_zero] using hg : _ ≤ ‖z i-z j‖^2)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_eq,he,he,← mul_add,← norm_eq]
  linarith only [mul_le_mul_of_nonneg_left h0 (sq_nonneg (100*t))]

theorem grid_count (ht : 0 < t) (hp : Corner p) (hx : ∀ i, Inside (x i))
    {f : Fin n → Fin 2 → Fin (k+1)} (hf : Function.Injective f)
    (he : ∀ i a, x i a = ((f i a).val:ℝ)*t) :
    (univ.filter (fun i => Box p (x i) (101*t))).card ≤ 10404 := by
  let S := univ.filter (fun i => Box p (x i) (101*t))
  by_cases hS : S.Nonempty
  swap
  · change S.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hS,card_empty]
    omega
  choose m hm hmin using fun a => exists_min_image S (fun i => (f i a).val) hS
  have hbound (i : S) (a) : (f i.val a).val - (f (m a) a).val < 102 := by
    have hi := abs_le.mp ((mem_filter.mp i.property).2 a)
    have hj := abs_le.mp ((mem_filter.mp (hm a)).2 a)
    have hh : x i.val a ≤ x (m a) a+101*t := by
      rcases hp a with h|h <;> linarith [(hx i.val a).2,(hx (m a) a).1]
    rw [he,he] at hh
    have hl : (f i.val a).val ≤ (f (m a) a).val+101 := by
      have hh' : ((f i.val a).val:ℝ) ≤ (f (m a) a).val+101 :=
        (mul_le_mul_iff_left₀ ht).mp (by linarith only [hh])
      exact_mod_cast hh'
    omega
  let u (i : S) (a : Fin 2) : Fin 102 := ⟨_,hbound i a⟩
  have hu : Function.Injective u := by
    intro i j hij
    apply Subtype.ext
    apply hf
    ext a
    have hh := congrArg Fin.val (congrFun hij a)
    change (f i.val a).val - (f (m a) a).val = (f j.val a).val - (f (m a) a).val at hh
    have hi := hmin a _ i.property
    have hj := hmin a _ j.property
    omega
  have hh := Fintype.card_le_of_injective u hu
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hh
  exact hh

end Separation.Square.Jump.AxisPatch
