import Coordinates

/-! Ordered matches and stability of oblique lengths under resetting normals. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Geometry Filter
variable {j : ℕ} {y : Config (population j)}

def Ordered (j : ℕ) (y : Config (population j)) :=
  ∀ (i l : Idx j) (a : Fin 2), ref j i a < ref j l a → y i a ≤ y l a

lemma axis_gap {i l : Idx j} {a : Fin 2} (hj : 3 ≤ j) (h : ref j i a < ref j l a) :
    1 ≤ 2*(k j:ℝ)*(ref j l a - ref j i a) := by
  have aux {d : ℤ} {x z : ℤ} (hd : (0:ℝ) < d) (hu : (d:ℝ) ≤ 2*k j)
      (hx : (d:ℝ)*ref j i a = x) (hz : (d:ℝ)*ref j l a = z) :
      1 ≤ 2*(k j:ℝ)*(ref j l a - ref j i a) := by
    have he : (x:ℝ) < z := by rw [← hx,← hz]; exact mul_lt_mul_of_pos_left h hd
    have he' : x < z := by exact_mod_cast he
    have hn : (x:ℝ)+1 ≤ z := by exact_mod_cast (show x+1 ≤ z by omega)
    linarith [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr h.le)]
  have hv : (V j:ℝ) = k j := by simp [V]
  fin_cases a
  · exact aux (by linarith [(sizes hj).1] : (0:ℝ)<W j)
      (by rw [← hv]; exact_mod_cast (dims hj).1) (ref_x hj i) (ref_x hj l)
  exact aux (by linarith [(sizes hj).2.1] : (0:ℝ)<V j)
    (by linarith [(sizes hj).2.1]) (ref_y hj i) (ref_y hj l)

lemma axis_le_norm (a : Plane) (c : Fin 2) : |a c| ≤ ‖a‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _),sq_abs,Square.norm_eq]
  fin_cases c
  · exact le_add_of_nonneg_right (sq_nonneg _)
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem ordered_eventually (A : ℝ) : ∀ᶠ j in atTop, ∀ y, Close j A y → Ordered j y := by
  filter_upwards [eventually_ge_atTop 3,grid_grows A] with j hj h
  have hk : 7000 ≤ (k j:ℝ) := by simpa [V] using (sizes hj).2.1
  have ha : A ≤ (k j:ℝ) := by simpa [V] using h.2.1
  intro y hc i l a hi
  have h₂ (s : Idx j) : 4*(k j:ℝ)*|y s a - ref j s a| ≤ 1 := by
    have he : (k j:ℝ)^3*|y s a - ref j s a| ≤ A :=
      (mul_le_mul_of_nonneg_left (axis_le_norm _ a) (by positivity)).trans (hc s)
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (k j:ℝ)^2)
    nlinarith
  have hp := k_pos hj
  apply le_of_mul_le_mul_left _ hp
  linarith [axis_gap hj hi,h₂ i,h₂ l,
    mul_le_mul_of_nonneg_left (le_abs_self (y i a - ref j i a)) hp.le,
    mul_le_mul_of_nonneg_left (neg_le_abs (y l a - ref j l a)) hp.le]

lemma reset_mono {x u y v : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hu : 0 ≤ u ∧ u ≤ 1)
    (hy : 0 ≤ y ∧ y ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) (h : x < u) (he : y ≤ v) :
    (y-v)^2 ≤ (resetAxis x y-resetAxis u v)^2 := by
  have h₁ : resetAxis x y ≤ y := by unfold resetAxis; split <;> [skip; exact le_rfl]; rcases ‹_ ∨ _› with he'|he' <;> linarith
  have h₂ : v ≤ resetAxis u v := by unfold resetAxis; split <;> [skip; exact le_rfl]; rcases ‹_ ∨ _› with he'|he' <;> linarith
  rw [← neg_sq,← neg_sq (resetAxis x y-resetAxis u v)]
  exact pow_le_pow_left₀ (by linarith) (by linarith) _

lemma axis_restore_sq (hj : 3 ≤ j) (hy : ∀ i, Inside (y i)) (ho : Ordered j y)
    {i l : Idx j} {a : Fin 2} (h : ref j i a ≠ ref j l a ∨
      (ref j i a ≠ 0 ∧ ref j i a ≠ 1)) :
    (y i a-y l a)^2 ≤ (restore (j := j) y i a - restore (j := j) y l a)^2 := by
  rcases lt_trichotomy (ref j i a) (ref j l a) with ht|ht|ht
  · exact reset_mono (ref_inside hj i a) (ref_inside hj l a) (hy i a) (hy l a) ht (ho _ _ _ ht)
  · have hh := h.resolve_left (not_not.mpr ht)
    change _ ≤ (resetAxis (ref j i a) (y i a)-resetAxis (ref j l a) (y l a))^2
    simp [← ht,resetAxis,hh.1,hh.2]
  rw [sub_sq_comm,sub_sq_comm (restore (j := j) y i a)]
  exact reset_mono (ref_inside hj l a) (ref_inside hj i a) (hy l a) (hy i a) ht (ho _ _ _ ht)

def CleanEdge {j : ℕ} (i l : Idx j) :=
  ix i ≠ ix l ∧ (iy i ≠ iy l ∨ (iy i ≠ 0 ∧ iy i ≠ V j))

lemma ordered_distance (hj : 3 ≤ j) (hy : ∀ i, Inside (y i)) (ho : Ordered j y)
    {i l : Idx j} (h : CleanEdge i l) :
    ‖y i-y l‖^2 ≤ ‖restore (j := j) y i-restore (j := j) y l‖^2 := by
  have hx : ref j i 0 ≠ ref j l 0 := by
    intro he; apply h.1
    exact_mod_cast (show (ix i:ℝ) = ix l by rw [← ref_x hj,← ref_x hj,he])
  have hv : ref j i 1 ≠ ref j l 1 ∨ (ref j i 1 ≠ 0 ∧ ref j i 1 ≠ 1) := by
    rcases h.2 with ha|⟨ha,hb⟩
    · left; intro he; apply ha
      exact_mod_cast (show (iy i:ℝ) = iy l by rw [← ref_y hj,← ref_y hj,he])
    right; constructor
    · intro he; apply ha
      exact_mod_cast (show (iy i:ℝ) = 0 by rw [← ref_y hj,he,mul_zero])
    · intro he; apply hb
      exact_mod_cast (show (iy i:ℝ) = V j by rw [← ref_y hj,he,mul_one])
  rw [Square.norm_eq,Square.norm_eq]
  exact add_le_add (axis_restore_sq hj hy ho (.inl hx)) (axis_restore_sq hj hy ho hv)

lemma strict_inside {s : ℝ} (hy : Above s y) (i : Idx j) : Inside (y i) := by
  obtain ⟨t,_,ht⟩ := hy
  exact inside_iff.mpr (ht.2 i)

lemma strict_clean (hj : 3 ≤ j) (p : Params j) (hy : Above (spacing j p.u) y)
    (ho : Ordered j y) {i l : Idx j} (h : CleanEdge i l) :
    threshold j p.u < side j^2 * ‖restore (j := j) y l - restore (j := j) y i‖^2 := by
  have h₁ := ordered_distance hj (strict_inside hy) ho h
  have h₂ : i ≠ l := fun he => h.1 (congrArg ix he)
  obtain ⟨t,ht,hh⟩ := hy
  have h₃ : t^2 ≤ ‖y i - y l‖^2 := by simpa using hh.1 i l h₂
  have hs := (sq_lt_sq₀ (p.interior hj).1.le (le_of_lt ((p.interior hj).1.trans ht))).mpr ht
  have he := hs.trans_le (h₃.trans h₁)
  rw [spacing,div_pow,Real.sq_sqrt (threshold_range hj
    (by linarith [p.level.1]) (by linarith [p.level.2])).1.le] at he
  rw [norm_sub_rev,mul_comm]
  exact (div_lt_iff₀ (pow_pos (side_pos hj) 2)).mp he

end Separation.Square.InfiniteJumps.Grid
