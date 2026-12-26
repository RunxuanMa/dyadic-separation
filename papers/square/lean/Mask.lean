import WindowVariation

/-! The exceptional horizontal-edge indices have vanishing density. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Filter Finset
variable {j : ℕ} {w v a : ℤ}

def wallMask (w a m : ℤ) : ℝ := if w ∣ m+a then 1 else 0

lemma wallMask_nonneg (w a m : ℤ) : 0 ≤ wallMask w a m := by
  unfold wallMask; split <;> norm_num

lemma mask_count (hw : 0 < w) (hv : 0 < v) (he : P j = 2*w*v) (ha : 0 ≤ a ∧ a ≤ 1) :
    phaseMass j (wallMask w a) ≤ 2*(v:ℝ)+1 := by
  have hs : ((residues (P j)).filter (fun i => w ∣ i+a)) ⊆
      (Icc (0:ℤ) (2*v)).image (fun q => w*q-a) := by
    intro i hi
    rw [mem_filter,mem_res] at hi
    obtain ⟨⟨hl,hu⟩,q,hq⟩ := hi
    refine mem_image.mpr ⟨q,mem_Icc.mpr ⟨?_,?_⟩,by linarith⟩
    · exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ w*q) hw
    · exact le_of_mul_le_mul_left (by linarith) hw
  unfold phaseMass wallMask
  rw [sum_boole]
  have hh := (card_le_card hs).trans card_image_le
  have h₁ := card_line (show 0 ≤ 2*v by omega)
  rw [Int.cast_mul,Int.cast_ofNat] at h₁
  exact (show (_:ℝ) ≤ _ by exact_mod_cast hh).trans_eq h₁

def wallCount (j : ℕ) := phaseMass j (wallMask (W j) 1) + phaseMass j (wallMask (V j) 0)

theorem walls_small {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, wallCount j ≤ ε*P j := by
  filter_upwards [eventually_ge_atTop 3,grid_grows (4/ε)] with j hj h
  have hw : 0 < W j := by have := geom_bounds hj; omega
  have hv : 0 < V j := by have := geom_bounds hj; omega
  have hw' := (div_le_iff₀ he).mp h.1
  have hv' := (div_le_iff₀ he).mp h.2.1
  have h₁ := mask_count hw hv (area j) (show 0 ≤ (1:ℤ) ∧ 1 ≤ 1 by decide)
  have h₂ := mask_count hv hw (show P j = 2*V j*W j by rw [area,mul_right_comm])
    (show 0 ≤ (0:ℤ) ∧ 0 ≤ 1 by decide)
  have hp : (P j:ℝ) = 2*(W j:ℝ)*V j := by exact_mod_cast area j
  obtain ⟨hm,hk,-⟩ := sizes hj
  rw [wallCount,hp]
  linarith [mul_le_mul_of_nonneg_right hw' (show (0:ℝ) ≤ V j by linarith),
    mul_le_mul_of_nonneg_right hv' (show (0:ℝ) ≤ W j by linarith)]

end Separation.Square.InfiniteJumps.Grid
