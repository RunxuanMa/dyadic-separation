import Separation.JumpOddRigid
import Separation.JumpGridRigid

/-! # Transfer estimates for deleting a row and column

Deleting an arbitrary set of labels decreases the ordered score by at
most the square's diameter bound times the number of lost ordered pairs.
In the regular grid case, enlarging the remaining subgrid to fill the
square costs a further term bounded by the reciprocal half-side count
times its squared cardinality.
-/
noncomputable section
namespace Separation.Square.JumpOdd
open Geometry Distance Finset
open scoped Classical

private lemma trim_sum {V W : Type*} [Fintype V] [Fintype W]
    (f : V → W) (hf : Function.Injective f) (g : W → W → ℝ)
    (hg : ∀ i j, 0 ≤ g i j) :
    ∑ i, ∑ j, g (f i) (f j) ≤ ∑ i, ∑ j, g i j := by
  have hs (a : W → ℝ) (ha : ∀ i, 0 ≤ a i) : ∑ i, a (f i) ≤ ∑ i, a i := by
    rw [← sum_image (f := a) hf.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => ha i)
  apply le_trans _ (hs (fun i => ∑ j, g i j) (fun i => sum_nonneg (fun j _ => hg i j)))
  exact sum_le_sum fun i _ => hs (g (f i)) (hg (f i))

lemma trim_score {V W : Type*} [Fintype V] [Fintype W]
    (f : V → W) (hf : Function.Injective f) (x : W → Plane) (hx : ∀ i, Inside (x i)) :
    score (allPairs V) (x ∘ f) ≤ score (allPairs W) x ∧
    score (allPairs W) x ≤ score (allPairs V) (x ∘ f) +
      2 * ((Fintype.card W : ℝ)^2 - (Fintype.card V : ℝ)^2) := by
  rw [score_all,score_all]
  constructor
  · exact trim_sum f hf (fun i j => ‖x i - x j‖) (fun _ _ => norm_nonneg _)
  have h := trim_sum f hf (fun i j => 2 - ‖x i - x j‖)
    (fun i j => sub_nonneg.mpr (diameter (hx i) (hx j)))
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at h
  simp only [Function.comp_apply]
  linarith only [h]

variable {m : ℕ}

private def code (i : Fin (2*m+1)) : Fin (m+1) × Bool :=
  if h : i.val < m+1 then (⟨i.val,h⟩,false) else (⟨2*m+1-i.val,by omega⟩,true)

private lemma code_real (i : Fin (2*m+1)) :
    JumpGrid.reflect (m+1) (code i).2 (code i).1.val = i.val := by
  unfold code
  split
  · rfl
  simp only [JumpGrid.reflect,if_true,JumpGrid.length,
    Nat.cast_sub (by omega : i.val ≤ 2*m+1)]
  push_cast
  ring

def embed (p : Site m) : JumpGrid.Site (m+1) :=
  (((code p.1).1,(code p.2).1),(code p.1).2,(code p.2).2)

lemma embed_grid (p : Site m) (a : Fin 2) :
    JumpGrid.grid (embed p) a = (ix p a : ℝ) / JumpGrid.length (m+1) := by
  fin_cases a
  · exact congrArg (· / JumpGrid.length (m+1)) (code_real p.1)
  exact congrArg (· / JumpGrid.length (m+1)) (code_real p.2)

lemma embed_injective : Function.Injective (embed (m := m)) := by
  intro p q h
  apply ix_inj
  intro a
  have he := congrArg (fun u => JumpGrid.grid u a) h
  change JumpGrid.grid (embed p) a = JumpGrid.grid (embed q) a at he
  rw [embed_grid,embed_grid,div_left_inj' (JumpGrid.len_pos (by omega : 1 ≤ m+1)).ne'] at he
  exact_mod_cast he

def alt (p : Site m) := JumpGrid.alt (embed p)

lemma scale_grid (hm : 1 ≤ m) (p : Site m) :
    grid p = (1 + 1 / length m) • JumpGrid.grid (embed p) := by
  have hl := len_pos hm
  have he : JumpGrid.length (m+1) = length m + 1 := by
    unfold JumpGrid.length length
    push_cast
    ring
  ext a
  rw [ix_grid,PiLp.smul_apply,smul_eq_mul,embed_grid,he]
  field_simp

lemma grid_trim (hm : 1 ≤ m) :
    score (allPairs (Site m)) grid ≤ score (allPairs (JumpGrid.Site (m+1))) JumpGrid.grid +
      (Fintype.card (Site m) : ℝ)^2 / m := by
  have hi (p : JumpGrid.Site (m+1)) : Inside (JumpGrid.grid p) :=
    inside_iff.mpr ((JumpGrid.grid_ok (by omega : 1 ≤ m+1)).2 p)
  have hp (p q : Site m) :
      ‖grid p - grid q‖ ≤ ‖JumpGrid.grid (embed p) - JumpGrid.grid (embed q)‖ + 1 / m := by
    have hl := len_pos hm
    rw [scale_grid hm p,scale_grid hm q,← smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by positivity : (0:ℝ) < 1 + 1 / length m),add_mul,one_mul]
    apply add_le_add_left
    apply (mul_le_mul_of_nonneg_left (diameter (hi _) (hi _))
      (by positivity : (0:ℝ) ≤ 1 / length m)).trans
    unfold length
    have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    field_simp; norm_num
  have h := (trim_score embed embed_injective JumpGrid.grid hi).1
  rw [score_all] at h
  rw [score_all]
  have hh := sum_le_sum (s := univ) (fun p _ =>
    sum_le_sum (s := univ) (fun q _ => hp p q))
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hh
  simp only [Function.comp_apply] at h
  apply hh.trans
  rw [show (Fintype.card (Site m) : ℝ) * (Fintype.card (Site m) * (1 / m)) =
    (Fintype.card (Site m) : ℝ)^2 / m by ring]
  exact add_le_add_right h _

end Separation.Square.JumpOdd
