import Scale

/-! Clipping residuals preserves order and yields variation proportional to the scale. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {s : Stairs j} {B b D ε : ℝ}

def clip (M x : ℝ) := min M (max (-M) x)

lemma clip_le {M : ℝ} (hm : 0 ≤ M) (x : ℝ) : |clip M x| ≤ M := by
  rw [abs_le,clip]
  exact ⟨le_min (by linarith) (le_max_left _ _),min_le_left _ _⟩

lemma clip_same {M x : ℝ} (hx : |x| ≤ M) : clip M x = x := by
  rw [clip,max_eq_right (abs_le.mp hx).1,min_eq_right (abs_le.mp hx).2]

lemma clip_mono (M : ℝ) : Monotone (clip M) :=
  fun _ _ h => min_le_min le_rfl (max_le_max le_rfl h)

lemma clip_diff {x y t : ℝ} (M : ℝ) (ht : 0 ≤ t) (h : x-y ≤ t) :
    clip M x - clip M y ≤ t := by
  unfold clip
  rcases le_total (-M) x with hx|hx <;> rcases le_total (-M) y with hy|hy <;>
    simp only [max_eq_right hx,max_eq_left hx,max_eq_right hy,max_eq_left hy] <;>
      simp only [sub_le_iff_le_add,min_def] <;> split_ifs <;> linarith

def Stairs.wt (s : Stairs j) (i : ℤ) := (s.q (i+1):ℝ)-s.q i

lemma Stairs.wt_nn (s : Stairs j) (i : ℤ) : 0 ≤ s.wt i :=
  sub_nonneg.mpr (by exact_mod_cast s.mono (show i ≤ i+1 by omega))

lemma Stairs.wt_pos (s : Stairs j) {i : ℤ} (h : s.q (i+1) ≠ s.q i) : 1 ≤ s.wt i := by
  have := s.mono (show i ≤ i+1 by omega)
  unfold Stairs.wt
  exact_mod_cast (show 1 ≤ s.q (i+1)-s.q i by omega)

lemma Stairs.wt_per (s : Stairs j) : Cyclic (P j) s.wt := by
  rintro i l ⟨z,h⟩
  unfold Stairs.wt
  rw [show i=l+P j*z by linarith,add_right_comm,s.period,s.period]
  push_cast; ring

lemma Stairs.wt_total (s : Stairs j) : ∑ i ∈ residues (P j), s.wt i = 4 := by
  have ht := segment_telescope (fun i => (s.q i:ℝ)) 0 (p_pos j)
  have hs := s.period 0 1
  simp only [segment,zero_add] at ht
  simp only [zero_add,mul_one] at hs
  unfold Stairs.wt
  rw [ht,hs,Int.cast_add,Int.cast_ofNat]; ring

def truncRem (p : Params j) (f : ℤ → ℝ) (b : ℝ) (s : Stairs j) (M : ℝ) (i : ℤ) :=
  clip M (remMass p f b s i)

namespace Scale
variable {M : ℝ} (h : Scale p B f b s D)
include h

lemma trunc_per (M : ℝ) : Cyclic (P j) (truncRem p f b s M) := by
  intro i l hi; unfold truncRem; rw [h.per _ _ hi]

lemma trunc_variation (hm : D ≤ M) : phaseTV j (truncRem p f b s M) ≤ 20*M := by
  let v := truncRem p f b s M
  have hn := h.nn.trans hm
  have hh (i : ℤ) : |v (i+1)-v i| ≤
      (v (i+1)-v i) + 2*dFall p f i + 4*M*s.wt i := by
    have hd : 0 ≤ dFall p f i := deficit_nn _
    rw [abs_le]; constructor
    · by_cases he : s.q (i+1) = s.q i
      · have hs := remMass_step p f b s i
        rw [he,sub_self,zero_mul,add_zero] at hs
        have ha : v i-v (i+1) ≤ dFall p f i :=
          clip_diff M hd (by unfold dFall; linarith [minus_deficit (density p f i)])
        linarith [mul_nonneg hn (s.wt_nn i)]
      have hx (l : ℤ) : |v l| ≤ M := clip_le hn _
      linarith [abs_le.mp (hx i),abs_le.mp (hx (i+1)),
        mul_le_mul_of_nonneg_left (s.wt_pos he) hn]
    linarith [mul_nonneg hn (s.wt_nn i)]
  apply (sum_le_sum (s := residues (P j)) (fun i _ => hh i)).trans
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,
    sum_shift (p_pos j) (h.trunc_per M),s.wt_total]
  have hd := h.negative
  unfold phaseMass at hd
  linarith

end Scale

end Separation.Square.InfiniteJumps.Grid
