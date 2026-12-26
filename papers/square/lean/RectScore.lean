import Rect

/-! Exact rectangle formula for the linearized trial scores. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset
open scoped RealInnerProductSpace

def proj (b x y : ℝ) : ℝ := (x+b*y) / Real.sqrt (x^2+y^2)
def ray (j : ℕ) (b : ℝ) (i l : ℤ) : ℝ :=
  proj b ((i:ℝ)/W j) ((l:ℝ)/V j)
def gated (j : ℕ) (b : ℝ) (i l : ℤ) :=
  if (i-l)%2 = 0 then ray j b i l else 0

/-- The mean-zero linear ramp. It drops between the arguments 0 and 1. -/
def wave (j : ℕ) (m : ℤ) : ℝ := -(tooth (P j / 2) (m-1) : ℝ)*rate j

def sample (j : ℕ) (b : ℝ) (m x a y d : ℤ) :=
  ray j b (x-a) (y-d) * wave j (phase j x y - m)

def frame (j : ℕ) (b : ℝ) (m : ℤ) :=
  box j (fun x a y d => gated j b (x-a) (y-d) * wave j (phase j x y - m))

variable {j : ℕ}

lemma ray_neg (j : ℕ) (b : ℝ) (i l : ℤ) : ray j b (-i) (-l) = -ray j b i l := by
  unfold ray proj
  rw [Int.cast_neg,Int.cast_neg,neg_div,neg_div,neg_sq,neg_sq]
  ring

lemma wave_period (j : ℕ) (x a : ℤ) : wave j (x+P j/2*a) = wave j x := by
  unfold wave tooth
  rw [show x+P j/2*a-1 = x-1+P j/2*a by ring,Int.add_mul_emod_self_left]

lemma wave_eq (hj : 3 ≤ j) (A : ℝ) (m i : ℤ) :
    fourWave j A m i = A * (wave j (-i-m) - wave j (i-m)) := by
  have hp := (geom_bounds hj).2.2
  unfold fourWave wave teeth
  rw [show -i-m-1 = -1-(i+m) by ring, tooth_odd (by omega), Int.cast_neg, Int.cast_add]
  ring

lemma proj_inner (a : Plane) (b x y : ℝ) :
    ⟪direction a, waveVec b x y⟫ =
    proj b (a 0) (a 1)*x + proj b (a 0) (-(a 1))*y := by
  unfold direction proj
  rw [real_inner_smul_left, PiLp.inner_apply, Fin.sum_univ_two, neg_sq, ← Square.norm_eq,
    Real.sqrt_sq (norm_nonneg a)]
  simp only [RCLike.inner_apply, conj_trivial]
  change (‖a‖)⁻¹ * ((x+y) * a 0 + (b*(x-y))*a 1) = _
  ring

lemma force_term (hj : 3 ≤ j) (i l : Idx j) (b x y : ℝ) :
    ⟪direction (ref j i - ref j l),waveVec b x y⟫ =
    ray j b (ix i-ix l) (iy i-iy l)*x + ray j b (ix i-ix l) (-(iy i-iy l))*y := by
  have hw : (0:ℝ) < W j := by linarith [(sizes hj).1]
  have hv : (0:ℝ) < V j := by linarith [(sizes hj).2.1]
  have h₁ : ((ix i:ℝ)-ix l)/(W j:ℝ) = ref j i 0 - ref j l 0 := by
    rw [div_eq_iff hw.ne',← ref_x hj,← ref_x hj]; ring
  have h₂ : ((iy i:ℝ)-iy l)/(V j:ℝ) = ref j i 1 - ref j l 1 := by
    rw [div_eq_iff hv.ne',← ref_y hj,← ref_y hj]; ring
  unfold ray
  rw [proj_inner, Int.cast_sub, Int.cast_neg, Int.cast_sub,neg_div,h₁,h₂]
  rfl

lemma sum_work (hj : 3 ≤ j) (t : ℝ) (f : ℤ → ℝ) :
    work (ref j) (pack j t f) = radius j/side j * ∑ i, ∑ l : Idx j,
      (ray j (slope j t) (ix i-ix l) (iy i-iy l)*f (pos j i) +
       ray j (slope j t) (ix i-ix l) (-(iy i-iy l))*f (neg j i)) := by
  unfold work force
  simp only [pack_shift, real_inner_smul_right,sum_inner,force_term hj,mul_sum]

lemma period_area (j : ℕ) : P j/2 = W j*V j := by
  linarith [area j, twice_half j]

lemma phase_v (j : ℕ) (x y m : ℤ) :
    wave j (phase j x (V j-y) - m) = wave j (phase j x (-y)-m) := by
  have he : phase j x (V j-y) - m = phase j x (-y)-m+P j/2*(-(H j:ℤ)) := by
    rw [period_area]
    unfold phase
    ring
  rw [he,wave_period]

lemma phase_h (j : ℕ) (x y m : ℤ) :
    wave j (phase j (W j-x) y - m) = wave j (-phase j x (-y)-m) := by
  have he : phase j (W j-x) y - m = -phase j x (-y)-m+P j/2*(L j:ℤ) := by
    rw [period_area]
    unfold phase
    ring
  rw [he,wave_period]

lemma phase_both (j : ℕ) (x y m : ℤ) :
    wave j (phase j (W j-x) (V j-y) - m) = wave j (-phase j x y-m) := by
  have he : phase j (W j-x) (V j-y) - m =
      -phase j x y-m+P j/2*((L j:ℤ)-H j) := by
    rw [period_area]
    unfold phase
    ring
  rw [he,wave_period]

lemma reflect_terms (hj : 3 ≤ j) (b A : ℝ) (m : ℤ) (i l : Idx j) :
    ray j b (ix i-ix l) (iy i-iy l)*fourWave j A m (pos j i) +
      ray j b (ix i-ix l) (-(iy i-iy l))*fourWave j A m (neg j i) =
    -A * ((sample j b m (ix i) (ix l) (iy i) (iy l) +
      sample j b m (W j-ix i) (W j-ix l) (V j-iy i) (V j-iy l)) +
      (sample j b m (ix i) (ix l) (V j-iy i) (V j-iy l) +
       sample j b m (W j-ix i) (W j-ix l) (iy i) (iy l))) := by
  unfold sample pos neg
  have hr : ray j b (-(ix i-ix l)) (iy i-iy l) = -ray j b (ix i-ix l) (-(iy i-iy l)) :=
    by simpa using ray_neg j b (ix i-ix l) (-(iy i-iy l))
  rw [wave_eq hj,wave_eq hj,phase_both,phase_v,phase_h,
    show W j-ix i-(W j-ix l) = -(ix i-ix l) by ring,
    show V j-iy i-(V j-iy l) = -(iy i-iy l) by ring,ray_neg,hr]
  ring

lemma sum_reflected (hj : 3 ≤ j) (p : Params j) (m : ℤ) :
    work (ref j) (p.points m) =
      -(radius j / side j) * p.A * 2 * frame j (slope j p.t) m := by
  let f := sample j (slope j p.t) m
  have he : frame j (slope j p.t) m = box j (inPair f) := by
    unfold frame
    have he' : (fun x a y d => gated j (slope j p.t) (x-a) (y-d) *
        wave j (phase j x y - m)) = inPair f := by
      funext x a y d
      simp only [inPair,gated,f,sample,ite_mul,zero_mul]
    rw [he']
  rw [Params.points,sum_work hj,he]
  simp_rw [reflect_terms hj,← mul_sum,sum_add_distrib]
  change radius j / side j * (-p.A *
      ((sitesSum j false false f + sitesSum j true true f) +
       (sitesSum j false true f + sitesSum j true false f))) = _
  rw [both_layers,both_layers]
  ring

def coeff (p : Params j) := 2*(k j:ℝ)*(radius j/side j)*p.A

theorem firstWeight_frame (hj : 3 ≤ j) (p : Params j) (m : ℤ) :
    firstWeight p m = -(k j:ℝ)*total (ref j) + coeff p * frame j (slope j p.t) m := by
  unfold firstWeight firstOrder coeff
  rw [sum_reflected hj]
  ring

end Separation.Square.InfiniteJumps.Grid
