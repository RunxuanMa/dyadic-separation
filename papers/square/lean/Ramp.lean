import Edge

/-! The split sawtooth and its exceptional edges. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

/-- Twice the centered sawtooth times the period. This choice splits
a unit jump into half jumps on the two edges incident to 0. -/
def mid (p m : ℤ) := if m % p = 0 then 0 else p - 2*(m%p)

lemma mid_period {p m n : ℤ} (h : p ∣ m-n) : mid p m = mid p n := by
  have e := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)
  simp only [mid,e]

lemma mid_odd {p : ℤ} (hp : 0 < p) (m : ℤ) : mid p (-m) = -mid p m := by
  have h₁ := Int.emod_nonneg m hp.ne'
  have h₂ := Int.emod_lt_of_pos m hp
  unfold mid
  rw [Int.neg_emod, Int.natCast_natAbs, abs_of_pos hp]
  simp only [Int.dvd_iff_emod_eq_zero]
  split_ifs <;> omega

lemma mid_bounds {p : ℤ} (hp : 0 < p) (m : ℤ) : -p ≤ mid p m ∧ mid p m ≤ p := by
  have h₁ := Int.emod_nonneg m hp.ne'
  have h₂ := Int.emod_lt_of_pos m hp
  unfold mid
  split <;> omega

lemma remainder_step {p s : ℤ} (hs : 0 < s) (he : s < p) (m : ℤ) :
    (m+s)%p = m%p+s ∨ (m+s)%p = m%p+s-p := by
  have h₁ := Int.emod_nonneg m (show p ≠ 0 by omega)
  have h₂ := Int.emod_lt_of_pos m (show 0 < p by omega)
  rw [Int.add_emod, Int.emod_eq_of_lt hs.le he]
  by_cases h : m%p + s < p
  · exact .inl (Int.emod_eq_of_lt (by omega) h)
  right
  rw [← Int.sub_emod_right (m%p+s) p]
  exact Int.emod_eq_of_lt (by omega) (by omega)

lemma mid_lower {p s : ℤ} (hs : 0 < s) (he : s < p) (m : ℤ) :
    -2*s ≤ mid p (m+s) - mid p m := by
  have hr := remainder_step hs he m
  have h₁ := Int.emod_nonneg m (show p ≠ 0 by omega)
  have h₂ := Int.emod_lt_of_pos m (show 0 < p by omega)
  unfold mid
  split_ifs <;> omega

lemma mid_ordinary {p s m : ℤ} (hs : 0 < s) (he : s < p)
    (h : ¬ p ∣ m) (h' : ¬ p ∣ m+s) :
    mid p (m+s) - mid p m = -2*s ∨ mid p (m+s) - mid p m = 2*p-2*s := by
  have hr := remainder_step hs he m
  simp only [Int.dvd_iff_emod_eq_zero] at h h'
  simp only [mid, if_neg h, if_neg h']
  omega

lemma mid_unit {p m : ℤ} (hp : 1 < p) :
    (p ∣ m ∨ p ∣ m+1) ∧ mid p (m+1) - mid p m = p-2 ∨
    (¬ p ∣ m) ∧ (¬ p ∣ m+1) ∧ mid p (m+1) - mid p m = -2 := by
  have h := remainder_step (by decide : (0:ℤ) < 1) hp m
  have h₁ := Int.emod_nonneg m (show p ≠ 0 by omega)
  have h₂ := Int.emod_lt_of_pos m (show 0 < p by omega)
  have h₄ := Int.emod_nonneg (m+1) (show p ≠ 0 by omega)
  have h₃ := Int.emod_lt_of_pos (m+1) (show 0 < p by omega)
  simp only [Int.dvd_iff_emod_eq_zero, mid]
  split_ifs <;> omega

variable {j : ℕ} {m n : ℤ}

lemma Paired.next (h : Paired j m n) : Paired j (m+1) (n+Y j) := by
  unfold Paired
  rw [show Y j*(m+1)-(n+Y j) = Y j*m-n by ring]
  exact h

lemma Paired.zero (h : Paired j m n) (hn : P j ∣ n) : P j ∣ m := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := hn
  refine ⟨Y j*(a+b)-2*(L j:ℤ)*H j*m,?_⟩
  have hd := congrArg (fun x => Y j*x) ha
  have hd' := congrArg (fun x => Y j*x) hb
  have hv := congrArg (fun x => x*m) (involution j)
  dsimp at hd hd' hv
  linarith

/-- The unit decay used for the interior witness, before scaling by 3.62. -/
def saw (j : ℕ) (m : ℤ) : ℝ := (mid (P j) m:ℝ)*rate j/2

lemma saw_bound (hj : 3 ≤ j) (m : ℤ) : |saw j m| ≤ 1/2 := by
  have hp := (geom_bounds hj).2.2
  obtain ⟨a,b⟩ := mid_bounds (p := P j) (by omega) m
  have ha : -(P j:ℝ) ≤ mid (P j) m := by exact_mod_cast a
  have hb : (mid (P j) m:ℝ) ≤ P j := by exact_mod_cast b
  have h := (rate_range hj).1
  unfold saw
  rw [abs_le]
  constructor <;> linarith [mul_rate hj, mul_le_mul_of_nonneg_right ha h.le,
    mul_le_mul_of_nonneg_right hb h.le]

lemma saw_inc (j : ℕ) (m r : ℤ) : inc (saw j) m r =
    ((mid (P j) (m+r) - mid (P j) m : ℤ) : ℝ)*rate j/2 := by
  unfold inc saw
  rw [Int.cast_sub]
  ring

lemma saw_horizontal (hj : 3 ≤ j) (m : ℤ) :
    -(X j * rate j) ≤ inc (saw j) m (X j) := by
  obtain ⟨ht,hz,hp⟩ := transition_range hj
  have h := mid_lower (s := X j) (p := P j) (by omega) (by omega) m
  have h' : -2*(X j:ℝ) ≤ mid (P j) (m+X j) - (mid (P j) m:ℝ) := by exact_mod_cast h
  rw [saw_inc,Int.cast_sub]
  linarith [mul_le_mul_of_nonneg_right h' (rate_range hj).1.le]

lemma saw_alternative (hj : 3 ≤ j) (h : Paired j m n) :
    inc (saw j) m 1 = 1/2-rate j ∨
    (inc (saw j) m 1 = -rate j ∧
      (inc (saw j) n (Y j) = -(Y j * rate j) ∨
       inc (saw j) n (Y j) = 1-Y j * rate j)) := by
  obtain ⟨ht,hz,hp⟩ := transition_range hj
  rw [saw_inc, saw_inc]
  rcases mid_unit (m := m) (p := P j) (by omega) with ⟨-,he⟩ | ⟨h₁,h₂,he⟩
  · left
    rw [he, Int.cast_sub, Int.cast_ofNat]
    linarith [mul_rate hj]
  right
  refine ⟨by rw [he]; norm_num; ring, ?_⟩
  rcases mid_ordinary (m := n) (s := Y j) (p := P j) (by omega) (by omega)
      (fun hn => h₁ (h.zero hn)) (fun hn => h₂ (h.next.zero hn)) with he'|he'
  · left
    rw [he',Int.cast_mul,Int.cast_neg,Int.cast_ofNat]
    ring
  right
  rw [he',Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_ofNat]
  linarith [mul_rate hj]

end Separation.Square.InfiniteJumps.Grid
