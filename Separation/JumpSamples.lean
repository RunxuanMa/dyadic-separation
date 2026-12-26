import Separation.JumpDistribution
import Separation.JumpSecantLower
import Separation.JumpSecantUpper

/-! # Four samples recover the combined slope mass -/
noncomputable section
namespace Separation.Square.Jump
open JumpMesh Set Filter

def totalMass (ρ : ℝ) (n : ℕ) (A D u v : ℝ) :=
  jumpMass ρ n A D u v + turnMass ρ n A D u v

def samples (f : ℝ → ℝ) (u v w : ℝ) := f (u+w)-f (u-w) - (f (v+w)-f (v-w))

variable {ρ A D a b u v w κ C H δ : ℝ} {n : ℕ}

theorem Shape.four_samples (h : Shape n (step ρ n) A D κ C H δ)
    (hi : Interior n A D a b δ) (hu : a ≤ u) (hv : v ≤ b)
    (hw : 1/root n ≤ w) (hw' : u+w < v) :
    |4*totalMass ρ n A D u v*w - samples (scaled n (step ρ n)) u v w| ≤ 4*H*w^2 := by
  let d := step ρ n
  have hd : 0 < d := h.pos
  have hn : 0 < n := by have := h.many;omega
  have hC := h.err
  have hw₀ : 0 < w := lt_of_lt_of_le (by unfold root;positivity) hw
  have huv : u < v := by linarith
  have hδ : w ≤ δ := by linarith [hi.2.2.1]
  have hl : A ≤ u-w := by linarith [hi.2.2.2.1]
  have hr : v+w ≤ D := by linarith [hi.2.2.2.2]
  have he : 0 ≤ toll n C := by unfold toll;positivity
  have hm := h.lower.mid_error hd h.bend
  have hW : Ioo (u*d) (v*d) ⊆ Ioo (a*d) (b*d) := Ioo_subset_Ioo
    (mul_le_mul_of_nonneg_right hu hd.le) (mul_le_mul_of_nonneg_right hv hd.le)
  have h₁ := inner_secants h.many (mul_pos h.start hd) h.endRoom
    (u := u*d) (v := v*d) (mul_le_mul_of_nonneg_right (by linarith) hd.le)
    (mul_le_mul_of_nonneg_right (by linarith) hd.le) (mul_pos hw₀ hd)
    (by rw [← add_mul];exact mul_lt_mul_of_pos_right hw' hd) he hm
    (fun t ht => h.narrow hi t (hW ht))
  have h₂ := outer_secants h.many (mul_pos h.start hd) h.endRoom
    (u := u*d) (v := v*d) (r := w*d)
    (by rw [← sub_mul];exact mul_le_mul_of_nonneg_right hl hd.le)
    (by rw [← add_mul];exact mul_le_mul_of_nonneg_right hr hd.le)
    (mul_pos hw₀ hd) (mul_lt_mul_of_pos_right huv hd) he hm
  rw [← add_mul,← sub_mul] at h₁
  rw [← sub_mul,← add_mul] at h₂
  have h₃ := h.upper u w hw hδ hl (by linarith)
  have h₄ := h.upper v w hw hδ (by linarith) hr
  dsimp only [totalMass,jumpMass,turnMass,spacingWindow,samples,scaled]
  rw [← add_div,← add_mul]
  unfold d at h₁ h₂
  rw [← mul_div_assoc,div_mul_eq_mul_div,← sub_div,← sub_div,← sub_div,← sub_div,abs_le,
    le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

end Separation.Square.Jump
