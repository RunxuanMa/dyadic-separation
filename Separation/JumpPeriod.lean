import Separation.JumpUniform
import Separation.JumpHall

/-! # Periodic translates of a largest packing

Use a period 1+2t to protect separation across a seam. For a fixed phase
every surviving site can be matched back to the original packing. For a fixed
site the phases visit each grid cell exactly once.
-/
noncomputable section
namespace Separation.Square.JumpPeriod
open Jump JumpWeights Finset
open scoped Classical

variable {m : ℕ} {t : ℝ} {P : Finset Plane}

def slot (m : ℕ) (t : ℝ) (x : Plane) (a : Fin 2) := ⌊x a*m/(1+2*t)⌋₊

lemma slot_bounds (ht : 0 < t) (hm : 0 < m) {x : Plane} (hx : Inside x) (a : Fin 2) :
    slot m t x a < m ∧ (slot m t x a:ℝ)*(1+2*t) ≤ x a*m ∧
      x a*m < ((slot m t x a:ℝ)+1)*(1+2*t) := by
  have hm' : 0 < (m:ℝ) := by positivity
  have h0 := (hx a).1
  have h : 0 ≤ x a*m/(1+2*t) := by positivity
  exact ⟨(Nat.floor_lt h).mpr ((div_lt_iff₀ (by positivity)).mpr
    (by nlinarith [(hx a).2])),(le_div_iff₀ (by positivity)).mp (Nat.floor_le h),
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)⟩

def cross (t : ℝ) (s : Cell m) (x : Plane) (a : Fin 2) : Prop :=
  m ≤ (s a).val + slot m t x a

def shift (t : ℝ) (s : Cell m) (x : Plane) : Plane :=
  WithLp.toLp 2 (fun a => x a + (s a).val*(1+2*t)/m -
    (if cross t s x a then 1+2*t else 0))

def code (ht : 0 < t) (hm : 0 < m) (x : Plane) (hx : Inside x) : Cell m :=
  fun a => ⟨slot m t x a,(slot_bounds ht hm hx a).1⟩

lemma shift_slot (ht : 0 < t) (hm : 0 < m) {x : Plane} (hx : Inside x)
    (s : Cell m) (a : Fin 2) :
    (((s+code ht hm x hx) a).val:ℝ)*(1+2*t) ≤ shift t s x a*m ∧
    shift t s x a*m < ((((s+code ht hm x hx) a).val:ℝ)+1)*(1+2*t) := by
  have hm' : 0 < (m:ℝ) := by positivity
  have hu := slot_bounds ht hm hx a
  have hr := div_mul_cancel₀ ((s a).val*(1+2*t)) hm'.ne'
  have hs : shift t s x a = x a + (s a).val*(1+2*t)/m -
      (if m ≤ (s a).val + slot m t x a then 1+2*t else 0) := by simp [shift,cross]
  rw [hs,Pi.add_apply,Fin.val_add_eq_ite]
  simp only [code]
  split_ifs with h
  · rw [Nat.cast_sub h,Nat.cast_add]
    constructor <;> linarith
  rw [Nat.cast_add]
  constructor <;> linarith

lemma shift_apart (ht : 0 < t) {x y : Plane} (hx : Inside x) (hy : Inside y)
    (hd : t < ‖x-y‖) (s : Cell m) : t < ‖shift t s x-shift t s y‖ := by
  by_cases h : ∀ a, cross t s x a ↔ cross t s y a
  · have he : shift t s x-shift t s y = x-y := by
      ext a
      simp [shift,h a]
    rwa [he]
  push_neg at h
  obtain ⟨a,ha⟩ := h
  refine lt_of_lt_of_le ?_ (side_bound _ _ a)
  have e (z : Plane) : shift t s z a = z a + (s a).val*(1+2*t)/m -
    (if cross t s z a then 1+2*t else 0) := rfl
  rw [e,e,lt_abs]
  split_ifs with h₁ h₂ h₂ <;> first | tauto | (first | left;linarith [hx a,hy a] | right;linarith [hx a,hy a])

def safe (t : ℝ) (i : Cell m) : Prop :=
  ∀ a, ((i a).val:ℝ)+1 ≤ m-2*t*m

lemma shift_control (ht : 0 < t) (hm : 0 < m) {x : Plane} (hx : Inside x)
    (s : Cell m) (hi : safe t (s+code ht hm x hx)) :
    Inside (shift t s x) ∧ ‖shift t s x-grid m (s+code ht hm x hx)‖ ≤ 4*t+2/(m:ℝ) := by
  let i := s+code ht hm x hx
  have hm' : 0 < (m:ℝ) := by positivity
  have hu (a) : ((i a).val:ℝ) ≤ shift t s x a*m ∧
      shift t s x a*m ≤ ((i a).val:ℝ)+1 + 2*t*m := by
    have he : ((i a).val:ℝ)*(1+2*t) ≤ shift t s x a*m ∧
        shift t s x a*m < (((i a).val:ℝ)+1)*(1+2*t) := shift_slot ht hm hx s a
    have h : ((i a).val:ℝ)+1 ≤ m := by exact_mod_cast (i a).isLt
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (i a).val]
  have he (a) : |(shift t s x-grid m i) a| ≤ 2*t+1/(m:ℝ) := by
    change |shift t s x a - (((i a).val:ℝ)+1/2)/m| ≤ _
    rw [abs_le]
    constructor <;> rw [← mul_le_mul_iff_left₀ hm'] <;>
      linarith [mul_pos ht hm',(hu a).1,(hu a).2,div_mul_cancel₀ (((i a).val:ℝ)+1/2) hm'.ne',
        div_mul_cancel₀ (1:ℝ) hm'.ne']
  constructor
  · intro a
    constructor
    · exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans (hu a).1) hm'
    rw [← mul_le_mul_iff_left₀ hm']
    have h : ((i a).val:ℝ)+1 ≤ m-2*t*m := hi a
    linarith [hu a]
  refine (mass_ge _).trans ?_
  change |(shift t s x-grid m i) 0| + |(shift t s x-grid m i) 1| ≤ _
  rw [show (2:ℝ)/m = 2*(1/m) by ring]; linarith [he 0,he 1]

end Separation.Square.JumpPeriod
