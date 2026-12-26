import Binary

/-! The cumulative density viewed modulo the amplitude. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {A : ℝ}

def miss (A x : ℝ) := |x - (round (x/A):ℝ)*A|

lemma miss_min (ha : 0 < A) (x : ℝ) (z : ℤ) : miss A x ≤ |x - (z:ℝ)*A| := by
  have he (a : ℤ) : |x/A-(a:ℝ)| * A = |x-(a:ℝ)*A| := by
    rw [← abs_of_pos ha,← abs_mul,abs_of_pos ha,sub_mul,div_mul_cancel₀ _ ha.ne']
  have h := mul_le_mul_of_nonneg_right (round_le (x/A) z) ha.le
  rwa [he,he] at h

lemma miss_half (ha : 0 < A) (x : ℝ) : miss A x ≤ A/2 := by
  have h := mul_le_mul_of_nonneg_right (abs_sub_round (x/A)) ha.le
  rw [← abs_of_pos ha,← abs_mul,abs_of_pos ha,sub_mul,div_mul_cancel₀ _ ha.ne'] at h
  unfold miss; linarith

lemma miss_translate (ha : 0 < A) (x : ℝ) (z : ℤ) : miss A (x+z*A) = miss A x := by
  rw [miss,add_div,mul_div_cancel_right₀ _ ha.ne',round_add_intCast,Int.cast_add]
  unfold miss; congr 1; ring

lemma miss_diff (ha : 0 < A) (x y : ℝ) : |miss A x-miss A y| ≤ miss A (x-y) := by
  have h₁ := miss_min ha x (round ((x-y)/A) + round (y/A))
  have h₂ := miss_min ha y (round (x/A) - round ((x-y)/A))
  rw [Int.cast_add] at h₁
  rw [Int.cast_sub] at h₂
  unfold miss at *
  rw [abs_le]
  constructor
  · linarith [(abs_sub (x-(round (x/A):ℝ)*A) (x-y-(round ((x-y)/A):ℝ)*A)),
      show |x-(round (x/A):ℝ)*A-(x-y-(round ((x-y)/A):ℝ)*A)| =
        |y-((round (x/A):ℝ)-round ((x-y)/A))*A| by congr 1; ring]
  linarith [abs_add_le (x-y-(round ((x-y)/A):ℝ)*A) (y-(round (y/A):ℝ)*A),
    show |x-y-(round ((x-y)/A):ℝ)*A+(y-(round (y/A):ℝ)*A)| =
      |x-((round ((x-y)/A):ℝ)+round (y/A))*A| by congr 1; ring]

def primitive (p : Params j) (f : ℤ → ℝ) (i : ℤ) := f i + i*(4*p.A*rate j)

lemma prim_step (p : Params j) (f : ℤ → ℝ) (i : ℤ) :
    primitive p f (i+1)-primitive p f i = density p f i := by
  unfold primitive density; rw [Int.cast_add,Int.cast_one]; ring

lemma prim_window (p : Params j) (f : ℤ → ℝ) (i : ℤ) :
    primitive p f (i+Y j)-primitive p f i = win p f i+p.A := by
  unfold primitive win inc low; rw [Int.cast_add]; ring

lemma prim_period (hj : 3 ≤ j) (p : Params j) (hf : Cyclic (P j) f) (i z : ℤ) :
    primitive p f (i+P j*z) = primitive p f i + (4*z:ℤ)*p.A := by
  unfold primitive
  rw [hf (i+P j*z) i ⟨z,by ring⟩,Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_ofNat]
  linarith [congrArg (fun c => 4*(z:ℝ)*p.A*c) (mul_rate hj)]

lemma amp_pos (p : Params j) : 0 < p.A := by linarith [p.amp.1]

lemma prim_mod (hj : 3 ≤ j) (p : Params j) (hf : Cyclic (P j) f) (b : ℝ) :
    Cyclic (P j) (fun i => miss p.A (primitive p f i-b)) := by
  rintro i l ⟨z,hz⟩
  dsimp only
  rw [show i=l+P j*z by linarith,prim_period hj p hf,add_sub_right_comm,
    miss_translate (amp_pos p)]

end Separation.Square.InfiniteJumps.Grid
