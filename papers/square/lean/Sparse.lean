import Mixed

/-! Control of the two exceptional residue classes in the correction term. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset

variable {j : ℕ}

lemma sum_abs_bound {ι : Type} (s : Finset ι) (f : ι → ℝ) (c : ℝ)
    (h : ∀ i ∈ s, |f i| ≤ c) : |∑ i ∈ s, f i| ≤ s.card * c := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_sum h

lemma card_line {n : ℤ} (hn : 0 ≤ n) : (#(Icc (0:ℤ) n):ℝ) = (n:ℝ)+1 := by
  rw [Int.card_Icc,sub_zero]
  exact_mod_cast (Int.toNat_of_nonneg (show 0 ≤ n+1 by omega))

lemma line_bound {n : ℤ} (hn : 0 ≤ n) (f : ℤ → ℝ) (c : ℝ)
    (h : ∀ i ∈ Icc 0 n, |f i| ≤ c) : |∑ i ∈ Icc 0 n, f i| ≤ ((n:ℝ)+1)*c := by
  rw [← card_line hn]
  exact sum_abs_bound _ _ _ h

def Rim (n i : ℤ) := i = -2 ∨ i = -1 ∨ i = n-1 ∨ i = n

lemma border_bound (n : ℤ) (f : ℤ → ℝ) (c : ℝ)
    (h : ∀ i, Rim n i → |f i| ≤ c) : |border n f| ≤ 4*c := by
  have h₁ := h (-2) (.inl rfl)
  have h₂ := h (-1) (.inr (.inl rfl))
  have h₃ := h (n-1) (.inr (.inr (.inl rfl)))
  have h₄ := h n (.inr (.inr (.inr rfl)))
  simp only [abs_le,border] at *
  constructor <;> linarith

lemma proj_abs {b : ℝ} (hb : |b| ≤ 1) (x y : ℝ) : |proj b x y| ≤ 2 := by
  have hx := Real.sqrt_le_sqrt (show x^2 ≤ x^2 + y^2 by nlinarith)
  have hy := Real.sqrt_le_sqrt (show y^2 ≤ x^2 + y^2 by nlinarith)
  rw [Real.sqrt_sq_eq_abs] at hx hy
  have ht := (abs_add_le x (b*y)).trans (add_le_add hx
    (show |b*y| ≤ Real.sqrt (x^2+y^2) from by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans hy))
  have ha := Real.sqrt_nonneg (x^2+y^2)
  unfold proj
  rcases ha.eq_or_lt with h|h
  · rw [← h]; norm_num
  rw [abs_div,abs_of_pos h,div_le_iff₀ h]
  linarith

lemma gated_abs (j : ℕ) {b : ℝ} (hb : |b| ≤ 1) (x y : ℤ) :
    |gated j b x y| ≤ 2 := by
  unfold gated ray
  split
  · exact proj_abs hb _ _
  norm_num

lemma hit {x y m : ℤ} (hj : 3 ≤ j) (h : jump2 j (phase j x y - m) ≠ 0) :
    ∃ r : ℤ, 1 ≤ r ∧ r ≤ 2 ∧ W j ∣ x-m-r ∧ V j ∣ y-m-r := by
  have hh : ∃ r : ℤ, 1 ≤ r ∧ r ≤ 2 ∧ P j/2 ∣ phase j x y - m - r := by
    rcases ((jump2_cases hj _).resolve_left h).2 with h'|h'
    · exact ⟨1,le_rfl,by decide,h'⟩
    · exact ⟨2,by decide,le_rfl,h'⟩
  obtain ⟨r,hr,hu,a,ha⟩ := hh
  rw [period_area] at ha
  unfold phase at ha
  have he := congrArg (fun t => t*x) (transition j)
  have hv := congrArg (fun t => t*y) (transition j)
  dsimp at he hv
  exact ⟨r,hr,hu,⟨V j*a-(H j:ℤ)*(x-y),by linarith⟩,
    ⟨W j*a-(L j:ℤ)*(x-y),by linarith⟩⟩

lemma away_zero {w x m r : ℤ} (hm : Away w m 40)
    (hd : w ∣ x-m-r) : (40 ≤ |x-r|) ∧ (40 ≤ |x-w-r|) := by
  obtain ⟨a,ha⟩ := hd
  have h := hm (-a)
  have h' := hm (1-a)
  rw [neg_mul,mul_comm a] at h
  rw [sub_mul,one_mul,mul_comm a] at h'
  simp only [le_abs] at *
  omega

lemma away_res {w x m r : ℤ} (hm : Away w m 40) (hr : 1 ≤ r) (hu : r ≤ 2)
    (hd : w ∣ x-m-r) (hx : x ∈ Icc 0 w) : x = (m+r)%w := by
  have h := (away_zero hm hd).2
  rw [mem_Icc] at hx
  rw [le_abs] at h
  have he := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    (Int.emod_eq_zero_of_dvd (show w ∣ x-(m+r) from by rwa [← sub_sub]))
  rwa [Int.emod_eq_of_lt hx.1 (show x < w by omega)] at he

lemma no_hit (hj : 3 ≤ j) {m : ℤ} (hm : Safe j m 40) {x : ℤ} (hx : Rim (W j) x)
    (y : ℤ) : jump2 j (phase j (x+2) y - m) = 0 := by
  by_contra h
  obtain ⟨r,hr,hu,hx',_⟩ := hit hj h
  have hh := away_zero hm.1 hx'
  simp only [le_abs] at hh
  unfold Rim at hx
  omega

lemma no_tgt (hj : 3 ≤ j) {m : ℤ} (hm : Safe j m 40) (b : ℝ) :
    crossOp (tgt (W j)) (linePair (V j)) (correction j b m) = 0 := by
  apply abs_nonpos_iff.mp
  unfold crossOp tgt
  refine (border_bound _ _ 0 ?_).trans (by norm_num)
  intro x hx
  simp [linePair,correction,no_hit hj hm hx]

def possible (j : ℕ) (m : ℤ) : Finset (ℤ × ℤ) :=
  {((m+1)%W j,(m+1)%V j),((m+2)%W j,(m+2)%V j)}

lemma is_possible (hj : 3 ≤ j) {m : ℤ} (hm : Safe j m 40) {x y : ℤ}
    (hx : x ∈ Icc 0 (W j)) (hy : y ∈ Icc 0 (V j))
    (h : jump2 j (phase j x y - m) ≠ 0) : (x,y) ∈ possible j m := by
  obtain ⟨r,hr,hu,ha,hb⟩ := hit hj h
  rw [away_res hm.1 hr hu ha hx,away_res hm.2 hr hu hb hy]
  unfold possible
  rcases show r = 1 ∨ r = 2 by omega with rfl|rfl <;> simp

lemma src_slice (hj : 3 ≤ j) {m : ℤ} (hm : Safe j m 40) {b : ℝ} (hb : |b| ≤ 1) (a : ℤ) :
    |∑ i ∈ Icc 0 (W j), linePair (V j) (correction j b m (i-2) a)| ≤
    4*((V j:ℝ)+1) := by
  let f (z : ℤ × ℤ) := ∑ d ∈ Icc 0 (V j), correction j b m (z.1-2) a z.2 d
  let s := rect j ∩ possible j m
  have he : ∑ i ∈ Icc 0 (W j), linePair (V j) (correction j b m (i-2) a) =
      ∑ z ∈ s, f z := by
    rw [show ∑ i ∈ Icc 0 (W j), linePair (V j) (correction j b m (i-2) a) =
        ∑ z ∈ rect j, f z by rw [rect,sum_product]; rfl]
    symm
    refine sum_subset (inter_subset_left) ?_
    intro z hz hz'
    have hn : z ∉ possible j m := fun h => hz' (mem_inter.mpr ⟨hz,h⟩)
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    have he : jump2 j (phase j z.1 z.2 - m) = 0 :=
      by_contradiction (fun h => hn (is_possible hj hm hx hy h))
    simp [f,correction,he]
  have hs : s.card ≤ 2 := by
    refine (card_le_card (inter_subset_right (s₁ := rect j) (s₂ := possible j m))).trans ?_
    unfold possible
    exact (card_insert_le _ _).trans (by simp)
  have hv : 0 ≤ V j := by unfold V; omega
  rw [he]
  apply (sum_abs_bound s f (((V j:ℝ)+1)*2) ?_).trans
  · have hs' : (s.card:ℝ) ≤ 2 := by exact_mod_cast hs
    nlinarith [mul_le_mul_of_nonneg_right hs' (show 0 ≤ (V j:ℝ) by exact_mod_cast hv)]
  intro z _
  refine line_bound hv _ _ ?_
  intro d _
  simp only [correction,sub_add_cancel]
  rcases jump2_cases hj (phase j z.1 z.2 - m) with h|⟨h,_⟩
  · rw [h]; norm_num
  rw [h,mul_one]
  exact gated_abs j hb _ _

theorem correction_bound (hj : 3 ≤ j) {m : ℤ} (hm : Safe j m 40)
    {b : ℝ} (hb : |b| ≤ 1) :
    |crossOp (deltaLine (W j)) (linePair (V j)) (correction j b m)| ≤
      16*((V j:ℝ)+1) := by
  have he : crossOp (deltaLine (W j)) (linePair (V j)) (correction j b m) =
      crossOp (tgt (W j)) (linePair (V j)) (correction j b m) +
      crossOp (src (W j)) (linePair (V j)) (correction j b m) :=
    delta_split (by unfold W; omega) _
  rw [he,no_tgt hj hm,zero_add]
  unfold crossOp src
  exact (border_bound _ _ _ (fun a _ => src_slice hj hm hb a)).trans (by linarith)

end Separation.Square.InfiniteJumps.Grid
