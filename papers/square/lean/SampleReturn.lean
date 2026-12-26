import SampleCost

/-! Four steps suffice to return the cumulative mass to the central levels. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {s : Stairs j} {B b D ε : ℝ}
variable {i l : ℤ}

lemma abs_miss (p : Params j) {x : ℝ} (h : |x| ≤ 5) : |x| ≤ 2*miss p.A x := by
  let z := round (x/p.A)
  change |x| ≤ 2*|x-(z:ℝ)*p.A|
  by_cases hz : z = 0
  · rw [hz,Int.cast_zero,zero_mul,sub_zero]; linarith [abs_nonneg x]
  have ha : (1:ℝ) ≤ |(z:ℝ)| := by
    exact_mod_cast (show 1 ≤ |z| by have : 0 < |z| := abs_pos.mpr hz; omega)
  have hb := abs_sub_le ((z:ℝ)*p.A) x 0
  rw [sub_zero,sub_zero,abs_mul,abs_of_pos (amp_pos p),abs_sub_comm] at hb
  linarith [mul_le_mul_of_nonneg_right ha (amp_pos p).le,p.amp.1]

def residueGap (p : Params j) (f : ℤ → ℝ) (b : ℝ) (i : ℤ) := miss p.A (primitive p f i-b)

lemma rem_gap (p : Params j) (f : ℤ → ℝ) (b : ℝ) (s : Stairs j) (i : ℤ) :
    miss p.A (remMass p f b s i) = residueGap p f b i := by
  unfold remMass residueGap
  simpa only [Int.cast_neg,neg_mul,← sub_eq_add_neg] using
    miss_translate (amp_pos p) (primitive p f i-b) (-s.q i)

lemma gap_step (hj : 3 ≤ j) (p : Params j) (f : ℤ → ℝ) (b : ℝ) (i : ℤ) :
    residueGap p f b i ≤ residueGap p f b (i+Y j)+|losses p f i| := by
  have hh := miss_diff (amp_pos p) (primitive p f (i+Y j)-b) (primitive p f i-b)
  rw [sub_sub_sub_cancel_right,prim_window] at hh
  unfold residueGap
  linarith [(abs_le.mp hh).1,(miss_min (amp_pos p) _ _).trans (windowLevel_error hj p f i)]

lemma Scale.sample_return (h : Scale p B f b s D) (hi : Interior s (2*tick j) (Y j*i)) :
    |remMass p f b s i| ≤ 2*(D + quad j (sampleCost p f b s D) i) := by
  let u (r : ℤ) := residueGap p f b (i+r*Y j)
  let v (r : ℤ) := sampleCost p f b s D (i+r*Y j)
  have hh (r : ℤ) (hr : 0 ≤ r) (hu : r ≤ 3) : u r ≤ u (r+1)+v r := by
    unfold u v; rw [add_mul,one_mul,← add_assoc]
    exact (gap_step h.chall.size _ _ _ _).trans (add_le_add le_rfl (h.sample_step hi hr hu))
  obtain ⟨r,hr,hu,hc⟩ := h.spaced.five i
  have ht : u r ≤ D := by
    unfold u
    rw [← rem_gap p f b s]
    apply (miss_min (amp_pos p) _ 0).trans
    simpa using h.control.2 _ (hc.shrink (by linarith [h.spaced.many] : tick j ≤ 2*tick j))
  have hs : u 0 ≤ D+(v 0+v 1+v 2+v 3) := by
    have hn (a : ℤ) : 0 ≤ v a := sample_nn _ _ _ _ _ _
    have h₀ := hh 0 (by decide) (by decide)
    have h₁ := hh 1 (by decide) (by decide)
    have h₂ := hh 2 (by decide) (by decide)
    have h₃ := hh 3 (by decide) (by decide)
    norm_num at h₀ h₁ h₂ h₃
    interval_cases r <;> linarith [hn 0,hn 1,hn 2,hn 3]
  apply (abs_miss p (h.cap i)).trans
  rw [rem_gap]; apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa only [u,v,zero_mul,add_zero,one_mul,quad] using hs

end Separation.Square.InfiniteJumps.Grid
