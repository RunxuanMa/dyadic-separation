import Jammed.AlphabetBase

/-! # Exact support equations for the rim and its inner tips -/

noncomputable section
namespace Jammed.Plane.Alphabet
open Finset

def after (i : Index) : Index := ⟨(i.val+1)%12, Nat.mod_lt _ (by decide)⟩
def before (i : Index) : Index := ⟨(i.val+11)%12, Nat.mod_lt _ (by decide)⟩

private def quarter (p : ZP) : ZP := (zneg p.2, p.1)

private theorem exact_rim : ∀ i : Index,
    prod (rim i.val) (rim i.val) = (16,8) ∧
    prod (rim i.val) (tip i.val) = (8,4) ∧
    prod (rim i.val) (tip (before i).val) = (8,4) ∧
    det (rim i.val) (tip i.val) = (4,0) ∧
    det (rim i.val) (tip (before i).val) = (-4,0) ∧
    sm (2,0) (rim (after i).val) =
      add (sm (0,1) (rim i.val)) (quarter (rim i.val)) ∧
    sm (2,0) (rim (before i).val) =
      sub (sm (0,1) (rim i.val)) (quarter (rim i.val)) := by decide +kernel

theorem basis (i : Index) :
    dot (rimAt i) (rimAt i) = T ∧
    dot (rimAt i) (tipAt i) = T/2 ∧
    dot (rimAt i) (tipAt (before i)) = T/2 ∧
    cross (rimAt i) (tipAt i) = 4 ∧
    cross (rimAt i) (tipAt (before i)) = -4 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := exact_rim i
  unfold rimAt tipAt A B T
  rw [← ev_prod,← ev_prod,← ev_prod,← ev_det,← ev_det,h₁,h₂,h₃,h₄,h₅]
  norm_num [ev]
  ring

theorem rim_norm (i : Index) : dot (rimAt i) (rimAt i) = T := (basis i).1

theorem tip_norm (i : Index) : dot (tipAt i) (tipAt i) = 8 :=
  (dist_zero _).symm.trans (tip_geometry i.isLt).1

theorem tip_ne (i : Index) : tipAt i ≠ 0 := by
  intro h
  have hn := tip_norm i
  rw [h] at hn
  norm_num [dot] at hn

private theorem point_sm (z : Z) (p : ZP) :
    point (sm z p) = (ev z * (point p).1, ev z * (point p).2) := by
  simp [sm,point]

private theorem point_quarter (p : ZP) : point (quarter p) = J (point p) := by
  simp [quarter,point,ev,J,zneg]
  ring

theorem nearby_support (i : Index) (p : Pt) :
    2 * dot (rimAt (after i)) p = r * dot (rimAt i) p + cross (rimAt i) p ∧
    2 * dot (rimAt (before i)) p = r * dot (rimAt i) p - cross (rimAt i) p := by
  obtain ⟨_,_,_,_,_,ha,hb⟩ := exact_rim i
  have ha' := congrArg point ha
  have hb' := congrArg point hb
  simp only [point_add, point_sub, point_sm, point_quarter,
    show ev (2,0) = 2 by norm_num [ev], show ev (0,1) = r by simp [ev]] at ha' hb'
  have a := congrArg (fun x => dot x p) ha'
  have b := congrArg (fun x => dot x p) hb'
  simp only [J,rimAt,B,dot,cross,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at a b ⊢
  exact ⟨by linear_combination a, by linear_combination b⟩

/-- A support direction maximizing the scalar product has transverse
component at most (2 - √3) times the longitudinal component. -/
theorem support (p : Pt) :
    ∃ i : Index, 0 ≤ dot (rimAt i) p ∧
      (T-2) * dot p p ≤ (dot (rimAt i) p)^2 := by
  obtain ⟨i,_,h⟩ := exists_max_image univ (fun j => dot (rimAt j) p) univ_nonempty
  obtain ⟨ha,hb⟩ := nearby_support i p
  let d := dot (rimAt i) p
  let z := cross (rimAt i) p
  have h₁ : 0 ≤ (2-r)*d-z := by
    unfold d z
    linarith only [ha,h (after i) (mem_univ _)]
  have h₂ : 0 ≤ (2-r)*d+z := by
    unfold d z
    linarith only [hb,h (before i) (mem_univ _)]
  have hd : 0 ≤ d := nonneg_of_mul_nonneg_right
    (show 0 ≤ (2-r)*d by linarith only [h₁,h₂]) (sub_pos.mpr r_hi)
  have hz : d^2 + z^2 = T * dot p p := by
    unfold d z
    rw [polar,rim_norm]
  have hle : T * dot p p ≤ 4*(2-r)*d^2 := by
    linear_combination hz.symm + (d^2)*r_sq + (mul_nonneg h₁ h₂)
  have hm := mul_le_mul_of_nonneg_left hle T_pos.le
  refine ⟨i,hd,?_⟩
  change (T-2)*dot p p ≤ d^2
  linear_combination (1/32)*hm - (dot p p/32)*T_sq + (d^2/8)*T_mul

end Jammed.Plane.Alphabet
