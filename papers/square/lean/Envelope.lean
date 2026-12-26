import ModShift

/-! A monotone lift within the total negative mass of the primitive. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {B : ℝ}

lemma res_zero (j : ℕ) : 0 ∈ residues (P j) := mem_res.mpr ⟨le_rfl,p_pos j⟩

def envelope (p : Params j) (f : ℤ → ℝ) (i : ℤ) :=
  (residues (P j)).sup' ⟨0,res_zero j⟩ (fun r => primitive p f (i-r))

lemma envelope_ge (p : Params j) (f : ℤ → ℝ) (i : ℤ) :
    primitive p f i ≤ envelope p f i := by
  simpa only [sub_zero] using le_sup' (fun r => primitive p f (i-r)) (res_zero j)

lemma Cyclic.dFall (h : Cyclic (P j) f) (p : Params j) : Cyclic (P j) (Grid.dFall p f) := by
  intro i l hl
  unfold Grid.dFall; rw [h.dens p _ _ hl]

lemma prim_diff (p : Params j) (f : ℤ → ℝ) (i : ℤ) {l : ℤ} (hl : 0 < l) :
    primitive p f (i+l) - primitive p f i = segment i l (density p f) := by
  rw [← segment_telescope _ _ hl]
  simp only [segment,prim_step]

lemma prim_drop (p : Params j) (hf : Cyclic (P j) f) (i : ℤ)
    {l : ℤ} (hl : 0 < l) (hu : l ≤ P j) :
    primitive p f i - primitive p f (i+l) ≤ phaseMass j (dFall p f) := by
  rw [← neg_sub,prim_diff p f i hl]
  apply le_trans _ (segment_dom (hf.dFall p) (fun _ => deficit_nn _) i hu)
  unfold segment
  rw [← sum_neg_distrib]
  exact sum_le_sum fun _ _ => minus_deficit _

lemma envelope_le (p : Params j) (hf : Cyclic (P j) f) (i : ℤ) :
    envelope p f i ≤ primitive p f i + phaseMass j (dFall p f) := by
  apply sup'_le
  intro r hr
  rw [mem_res] at hr
  rcases hr.1.eq_or_lt with e|e
  · rw [← e,sub_zero]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => deficit_nn _)
  have h := prim_drop p hf (i-r) e hr.2.le
  rw [sub_add_cancel] at h
  linarith

lemma envelope_period (hj : 3 ≤ j) (p : Params j) (hf : Cyclic (P j) f) (i z : ℤ) :
    envelope p f (i+P j*z) = envelope p f i + (4*z:ℤ)*p.A := by
  simp only [envelope,sup'_add,add_sub_right_comm i (P j*z),prim_period hj p hf]

lemma envelope_mono (hj : 3 ≤ j) (p : Params j) (hf : Cyclic (P j) f) :
    Monotone (envelope p f) := by
  apply monotone_int_of_le_succ
  intro i
  apply sup'_le
  intro r hr
  rw [mem_res] at hr
  by_cases h : r+1 < P j
  · have hh := le_sup' (fun s => primitive p f (i+1-s))
      (show r+1 ∈ residues (P j) from mem_res.mpr ⟨by omega,h⟩)
    rwa [add_sub_add_right_eq_sub] at hh
  have he := prim_period hj p hf (i-r) 1
  rw [mul_one,show i-r+P j=i+1 by omega,Int.cast_mul,Int.cast_one,Int.cast_ofNat] at he
  linarith [amp_pos p,envelope_ge p f (i+1)]

end Separation.Square.InfiniteJumps.Grid
