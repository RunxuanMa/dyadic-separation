import Edge

/-! From the edge inequalities to arbitrary pairs of sites. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

def dx (j : ℕ) (f : ℤ → ℝ) (i l : ℤ) :=
  radius j * (f (phase j i l) + f (phase j i (-l)))
def dy (j : ℕ) (t : ℝ) (f : ℤ → ℝ) (i l : ℤ) :=
  radius j * slope j t * (f (phase j i l) - f (phase j i (-l)))

def px (j : ℕ) (f : ℤ → ℝ) (i l : ℤ) := (i:ℝ)*V j + dx j f i l
def py (j : ℕ) (t : ℝ) (f : ℤ → ℝ) (i l : ℤ) := (l:ℝ)*W j + dy j t f i l

def side (j : ℕ) : ℝ := (W j:ℝ)*V j

def distSq (j : ℕ) (t : ℝ) (f : ℤ → ℝ) (i l i' l' : ℤ) :=
  (px j f i' l' - px j f i l)^2 + (py j t f i' l' - py j t f i l)^2

variable {j : ℕ} {f : ℤ → ℝ} {t u : ℝ}

lemma side_pos (hj : 3 ≤ j) : 0 < side j :=
  mul_pos (by linarith [(sizes hj).1]) (by linarith [(sizes hj).2.1])

lemma Pattern.dx_bound (a : Pattern j t u f) (hj : 3 ≤ j) (i l : ℤ) :
    |dx j f i l| ≤ 1 := by
  have h := abs_add_le (f (phase j i l)) (f (phase j i (-l)))
  have hv := a.bounded (phase j i l)
  have hw := a.bounded (phase j i (-l))
  obtain ⟨h₁,h₂⟩ := rad_range hj
  unfold dx
  rw [abs_mul, abs_of_pos h₁]
  nlinarith

lemma Pattern.dy_bound (a : Pattern j t u f) (hj : 3 ≤ j) (i l : ℤ) :
    |dy j t f i l| ≤ 1 := by
  have h := abs_sub (f (phase j i l)) (f (phase j i (-l)))
  have hv := a.bounded (phase j i l)
  have hw := a.bounded (phase j i (-l))
  obtain ⟨h₁,h₂⟩ := rad_range hj
  obtain ⟨h₃,h₄⟩ := slope_range hj a.speed.1 a.speed.2
  have ht : 0 < slope j t := by linarith
  have hb : 0 < radius j*slope j t := mul_pos h₁ ht
  have hq : radius j*slope j t ≤ 1/1000 := by nlinarith
  unfold dy
  rw [abs_mul,abs_of_pos hb]
  nlinarith

private lemma between {n i : ℤ} {d h : ℝ} (hn : 1 ≤ h) (hr : 0 ≤ i ∧ i ≤ n)
    (hd : |d| ≤ 1) (hz : i = 0 ∨ i = n → d = 0) :
    0 ≤ (i:ℝ)*h+d ∧ (i:ℝ)*h+d ≤ (n:ℝ)*h := by
  rcases abs_le.mp hd with ⟨hl,hu⟩
  constructor
  · by_cases h : i = 0
    · rw [hz (.inl h),h]; simp
    have h' : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
    nlinarith
  · by_cases h : i = n
    · rw [hz (.inr h),h]; simp
    have h' : (i:ℝ) + 1 ≤ n := by exact_mod_cast (show i + 1 ≤ n by omega)
    nlinarith

theorem Pattern.inside (a : Pattern j t u f) (hj : 3 ≤ j) (b : Site j) :
    (0 ≤ px j f (col b) (row b) ∧ px j f (col b) (row b) ≤ side j) ∧
    (0 ≤ py j t f (col b) (row b) ∧ py j t f (col b) (row b) ≤ side j) := by
  unfold side px py
  constructor
  · apply between (by linarith [(sizes hj).2.1]) (col_range b) (a.dx_bound hj _ _)
    intro h
    unfold dx
    rw [on_vertical a.per a.odd h,mul_zero]
  · rw [mul_comm (W j:ℝ)]
    apply between (by linarith [(sizes hj).1]) (row_range b) (a.dy_bound hj _ _)
    intro h
    unfold dy
    rw [on_horizontal a.per h,mul_zero]

lemma Pattern.adjacent_up (a : Pattern j t u f) (hj : 3 ≤ j) (i l : ℤ) :
    threshold j u ≤ distSq j t f i l (i+1) (l+1) := by
  have h := edge_bound hj (a.slant _ _ (paired_phase j i l))
  unfold distSq px py dx dy
  rw [show -(l+1) = -l-1 by ring, forward, backward]
  unfold inc at h
  push_cast at h ⊢
  convert h using 1
  ring

lemma Pattern.adjacent_down (a : Pattern j t u f) (hj : 3 ≤ j) (i l : ℤ) :
    threshold j u ≤ distSq j t f i l (i+1) (l-1) := by
  have h := edge_bound hj (a.slant _ _ (paired_swap j i l))
  unfold distSq px py dx dy
  rw [show -(l-1) = -l+1 by ring, forward, backward]
  unfold inc at h
  push_cast at h ⊢
  convert h using 1
  ring

lemma Pattern.adjacent_row (a : Pattern j t u f) (hj : 3 ≤ j) (i l : ℤ) :
    threshold j u ≤ distSq j t f i l (i+2) l := by
  have h := base_bound hj (a.horizontal (phase j i l) (phase j i (-l)))
  unfold distSq px dx
  rw [Grid.horizontal, Grid.horizontal]
  refine le_trans ?_ (le_add_of_nonneg_right (sq_nonneg _))
  unfold inc at h
  push_cast at h ⊢
  convert h using 1
  ring

private lemma wide_gap {i i' q : ℤ} {B d d' h : ℝ} (hi : i+q ≤ i')
    (hp : 0 ≤ B) (hb : h + 2 ≤ q*B) (hd : |d| ≤ 1) (hd' : |d'| ≤ 1) :
    h ≤ (i':ℝ)*B + d' - ((i:ℝ)*B+d) := by
  have he : (i:ℝ) + q ≤ i' := by exact_mod_cast hi
  linarith [(abs_le.mp hd).2, (abs_le.mp hd').1, mul_le_mul_of_nonneg_right he hp]

lemma Pattern.far_col (a : Pattern j t u f) (hj : 3 ≤ j) {i i' : ℤ}
    (hi : i+3 ≤ i') (l l' : ℤ) :
    threshold j u ≤ distSq j t f i l i' l' := by
  have hv := (sizes hj).2.1
  have he : 2*(V j:ℝ) ≤ px j f i' l' - px j f i l :=
    wide_gap hi (by linarith) (by rw [show ((3:ℤ):ℝ) = 3 by norm_num]; linarith)
      (a.dx_bound hj i l) (a.dx_bound hj i' l')
  unfold distSq
  exact (threshold_range hj a.target.1 a.target.2).2.le.trans
    ((pow_le_pow_left₀ (by linarith) he 2).trans (le_add_of_nonneg_right (sq_nonneg _)))

lemma Pattern.far_row (a : Pattern j t u f) (hj : 3 ≤ j) {l l' : ℤ}
    (hl : l+2 ≤ l') (i i' : ℤ) :
    threshold j u ≤ distSq j t f i l i' l' := by
  have hv := (sizes hj).2.1
  have hw := wide hj
  have he : 2*(V j:ℝ) ≤ py j t f i' l' - py j t f i l :=
    wide_gap hl (by linarith) (by norm_num at hw ⊢; linarith)
      (a.dy_bound hj i l) (a.dy_bound hj i' l')
  unfold distSq
  exact (threshold_range hj a.target.1 a.target.2).2.le.trans
    ((pow_le_pow_left₀ (by linarith) he 2).trans (le_add_of_nonneg_left (sq_nonneg _)))

lemma distSq_symm (j : ℕ) (t : ℝ) (f : ℤ → ℝ) (i l i' l' : ℤ) :
    distSq j t f i l i' l' = distSq j t f i' l' i l := by unfold distSq; ring

private lemma oriented (a : Pattern j t u f) (hj : 3 ≤ j) {i i' l l' : ℤ}
    (hne : i ≠ i' ∨ l ≠ l') (hi : i ≤ i')
    (h₀ : i % 2 = l % 2) (h₁ : i' % 2 = l' % 2) :
    threshold j u ≤ distSq j t f i l i' l' := by
  by_cases h : i+3 ≤ i'
  · exact a.far_col hj h l l'
  by_cases g : l+2 ≤ l'
  · exact a.far_row hj g i i'
  by_cases h' : l'+2 ≤ l
  · rw [distSq_symm]
    exact a.far_row hj h' i' i
  have cases' : i' = i+1 ∧ l' = l+1 ∨ i' = i+1 ∧ l' = l-1 ∨ i' = i+2 ∧ l' = l := by
    omega
  rcases cases' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact a.adjacent_up hj i l
  · exact a.adjacent_down hj i l
  · exact a.adjacent_row hj i _

theorem Pattern.pairs (a : Pattern j t u f) (hj : 3 ≤ j) {b c : Site j} (hne : b ≠ c) :
    threshold j u ≤ distSq j t f (col b) (row b) (col c) (row c) := by
  have h : col b ≠ col c ∨ row b ≠ row c := by
    by_contra! hh
    exact hne (site_ext hh.1 hh.2)
  rcases le_total (col b) (col c) with hb|hc
  · exact oriented a hj h hb (parity_site b) (parity_site c)
  rw [distSq_symm]
  exact oriented a hj (by omega) hc (parity_site c) (parity_site b)

end Separation.Square.InfiniteJumps.Grid
