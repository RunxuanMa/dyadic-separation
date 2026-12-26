import Density

/-! Exact signed expansion of the first-order score by trial weights. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset

variable {j : ℕ} {f : ℤ → ℝ}

def workTerm (j : ℕ) (b : ℝ) (f : ℤ → ℝ) : Kernel4 := fun x a y d =>
    ray j b (x-a) (y-d) * f (phase j x y) + ray j b (x-a) (-(y-d)) * f (phase j x (-y))

lemma work_rectangle (hj : 3 ≤ j) (t : ℝ) (f : ℤ → ℝ) (c : Bool) :
    work (ref j) (pack j t f) =
      radius j / side j * sitesSum j false c (workTerm j (slope j t) f) := by
  rw [pair_sum,← pair_sum j false false,sum_work hj]
  rfl

def secondHalf (j : ℕ) (f : ℤ → ℝ) (i : ℤ) := f (i+P j/2)

lemma phase_half (hf : Cyclic (P j) f) (x y : ℤ) :
    f (phase j x (V j-y)) = secondHalf j f (phase j x (-y)) ∧
    f (phase j x (-(V j-y))) = secondHalf j f (phase j x y) := by
  have hh : (H j:ℤ)%2 = 1 := by exact_mod_cast (parity j).2.2
  obtain ⟨q,hq⟩ : ∃ q : ℤ, (H j:ℤ) = 2*q+1 := ⟨(H j:ℤ)/2,by omega⟩
  have he : P j = 2 * (W j*V j) := by rw [area,mul_assoc]
  unfold secondHalf
  constructor
  · refine hf _ _ ⟨-q-1,?_⟩
    rw [period_area,he]; unfold phase; rw [hq]; ring
  · refine hf _ _ ⟨q,?_⟩
    rw [period_area,he]; unfold phase; rw [hq]; ring

theorem work_half (hj : 3 ≤ j) (hf : Cyclic (P j) f) (t : ℝ) :
    work (ref j) (pack j t (secondHalf j f)) = work (ref j) (pack j t f) := by
  rw [work_rectangle hj t _ false,work_rectangle hj t f true]
  congr 1
  unfold sitesSum
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  simp only [workTerm,place,flip,Bool.false_eq_true,if_false,if_true,(phase_half hf _ _).1,
    (phase_half hf _ _).2,show V j-iy i-(V j-iy l) = -(iy i-iy l) by ring,neg_neg]
  rw [add_comm]

lemma work_sum (hj : 3 ≤ j) (p : Params j) (c : ℤ → ℝ) :
    ∑ m ∈ residues (P j), c m * work (ref j) (p.points m) =
      work (ref j) (pack j p.t
        (fun z => ∑ m ∈ residues (P j), c m * fourWave j p.A m z)) := by
  simp only [Params.points,sum_work hj,mul_left_comm (c _) (radius j / side j),
    ← mul_sum (s := residues (P j)) (a := radius j/side j)]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun l _ => ?_)
  rw [← sum_add_distrib]
  exact sum_congr rfl fun m _ => by ring

lemma work_combo (hj : 3 ≤ j) (t c : ℝ) (f g : ℤ → ℝ) :
    work (ref j) (pack j t (fun z => c*(f z+g z))) =
    c*(work (ref j) (pack j t f) + work (ref j) (pack j t g)) := by
  rw [sum_work hj,sum_work hj,sum_work hj,← mul_add, mul_left_comm c]
  congr 1
  simp only [← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def cost (p : Params j) (m : ℤ) := -(k j:ℝ)*work (ref j) (p.points m)

lemma firstWeight_cost (p : Params j) (m : ℤ) :
    firstWeight p m = -(k j:ℝ)*total (ref j) + cost p m := by
  unfold firstWeight firstOrder cost; ring

lemma cost_frame (hj : 3 ≤ j) (p : Params j) (m : ℤ) :
    cost p m = coeff p * frame j (slope j p.t) m := by
  linarith [firstWeight_cost p m,firstWeight_frame hj p m]

lemma cost_cyclic (p : Params j) : Cyclic (P j) (cost p) := by
  intro m n h
  have he : fourWave j p.A m = fourWave j p.A n := by
    funext z; exact four_per_index j p.A z _ _ h
  unfold cost Params.points; rw [he]

lemma cost_period (p : Params j) (m a : ℤ) : cost p (m+P j/2*a) = cost p m := by
  have he : fourWave j p.A (m+P j/2*a) = fourWave j p.A m := by
    funext z
    unfold fourWave teeth tooth
    rw [show z-(m+P j/2*a)-1 = z-m-1+P j/2*(-a) by ring,
      show z+(m+P j/2*a) = z+m+P j/2*a by ring,Int.add_mul_emod_self_left,
      Int.add_mul_emod_self_left]
  unfold cost Params.points; rw [he]

lemma cost_reflect (p : Params j) (m : ℤ) : cost p (-1-m) = cost p m := by
  have he : fourWave j p.A (-1-m) = fourWave j p.A m := by
    funext z
    unfold fourWave teeth
    rw [show z-(-1-m)-1 = z+m by ring,show z+(-1-m) = z-m-1 by ring,add_comm]
  unfold cost Params.points; rw [he]

lemma cost_mean (hj : 3 ≤ j) (p : Params j) : ∑ i ∈ residues (P j), cost p i = 0 := by
  have h := work_sum hj p (fun _ => 1)
  simp only [one_mul,four_sum_zero hj] at h
  have he : work (ref j) (pack j p.t (fun _ => 0)) = 0 := by
    rw [sum_work hj]; simp
  unfold cost; rw [← mul_sum,h,he,mul_zero]

theorem signed_expansion (hj : 3 ≤ j) (p : Params j) (hf : Cyclic (P j) f)
    (ho : ∀ z, f (-z) = -f z) :
    ∑ i ∈ residues (P j), density p f i * cost p i =
      4*p.A * (-(k j:ℝ) * work (ref j) (pack j p.t f)) := by
  have h := work_sum hj p (density p f)
  have he (z : ℤ) : ∑ i ∈ residues (P j), density p f i * fourWave j p.A i z =
      2*p.A*(f z + secondHalf j f z) := density_four hj p hf ho z
  simp only [he] at h
  rw [work_combo hj,work_half hj hf] at h
  simp only [cost,mul_left_comm (density p f _) (-(k j:ℝ)),← mul_sum,h]
  ring

end Separation.Square.InfiniteJumps.Grid
