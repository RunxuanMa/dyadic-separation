import Restoration

/-! Coordinate lifts through the two reflecting walls. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

variable {j : ℕ}

/-- A signed lift of one grid coordinate in the doubled interval. -/
def Lift (w m x a : ℤ) : Prop :=
  0 ≤ x ∧ x ≤ w ∧ (a = 1 ∨ a = -1) ∧ 2*w ∣ m-a*x

variable {w m x a : ℤ}

lemma Lift.parity (h : Lift w m x a) : x%2 = m%2 := by
  obtain ⟨_,_,ha,q,hq⟩ := h
  have he : m-a*x = 2*(w*q) := by rw [hq]; ring
  rcases ha with rfl|rfl <;> simp only [neg_mul,one_mul] at he <;> omega

lemma Lift.neg (h : Lift w m x a) : Lift w (-m) x (-a) := by
  obtain ⟨hx,hu,ha,q,hq⟩ := h
  exact ⟨hx,hu,by omega,-q,by linarith⟩

lemma Lift.unique {y b : ℤ} (h : Lift w m x a) (g : Lift w m y b) (hw : 0 < w) :
    x = y ∧ (a=b ∨ x=0 ∨ x=w) := by
  obtain ⟨hx,hx',ha,h₁⟩ := h
  obtain ⟨hy,hy',hb,h₂⟩ := g
  have hd : 2*w ∣ a*x-b*y := by rw [show a*x-b*y=m-b*y-(m-a*x) by ring]; exact dvd_sub h₂ h₁
  have he : a*x-b*y = 0 ∨ 2*w ≤ a*x-b*y ∨ 2*w ≤ -(a*x-b*y) := by
    rcases lt_trichotomy 0 (a*x-b*y) with hh|hh|hh
    · exact .inr (.inl (Int.le_of_dvd hh hd))
    · exact .inl hh.symm
    · exact .inr (.inr (Int.le_of_dvd (by omega) (dvd_neg.mpr hd)))
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    simp only [neg_mul,one_mul] at he <;> omega

lemma Lift.plus {u : ℤ} (h : Lift w m x a) (hu : 0 ≤ x+a*u ∧ x+a*u ≤ w) :
    Lift w (m+u) (x+a*u) a := by
  obtain ⟨_,_,ha,hd⟩ := h
  refine ⟨hu.1,hu.2,ha,?_⟩
  rw [show m+u-a*(x+a*u) = m-a*x by rcases ha with rfl|rfl <;> ring]
  exact hd

lemma lift_step (hw : 0 < w) (m : ℤ) :
    ∃ x a : ℤ, Lift w m x a ∧ 0 ≤ x+a ∧ x+a ≤ w := by
  let y := m%(2*w)
  have hy : 0 ≤ y := Int.emod_nonneg _ (by omega)
  have hy' : y < 2*w := Int.emod_lt_of_pos _ (by omega)
  have he : y+2*w*(m/(2*w)) = m := Int.emod_add_mul_ediv _ _
  by_cases h : y < w
  · exact ⟨y,1,⟨hy,h.le,.inl rfl,m/(2*w),by linarith⟩,by omega,by omega⟩
  exact ⟨2*w-y,-1,⟨by omega,by omega,.inr rfl,m/(2*w)+1,by linarith⟩,by omega,by omega⟩

lemma Lift.transfer (h : Lift w m x a) {n : ℤ} (hn : 2*w ∣ n-m) : Lift w n x a :=
  ⟨h.1,h.2.1,h.2.2.1,by rw [show n-a*x = n-m+(m-a*x) by ring]; exact dvd_add hn h.2.2.2⟩

lemma Lift.period_x (h : Lift (W j) m x a) {n : ℤ} (hn : P j ∣ n-m) : Lift (W j) n x a :=
  h.transfer (dvd_trans (by rw [area]; exact dvd_mul_right _ _) hn)

lemma Lift.period_y (h : Lift (V j) m x a) {n : ℤ} (hn : P j ∣ n-m) : Lift (V j) n x a :=
  h.transfer (dvd_trans (by rw [area,mul_right_comm]; exact dvd_mul_right _ _) hn)

lemma Lift.paired_x (h : Lift (W j) m x a) : Lift (W j) (Y j*m) x a := by
  apply h.transfer
  refine ⟨(H j:ℤ)*m,?_⟩
  have hh : Y j = 2*W j*(H j:ℤ)+1 := by linarith [transition j,diag_step j,hor_step j]
  rw [hh]; ring

lemma Lift.paired_y (h : Lift (V j) m x a) : Lift (V j) (Y j*m) x (-a) := by
  apply h.neg.transfer
  refine ⟨(L j:ℤ)*m,?_⟩
  have hh : Y j = 2*V j*(L j:ℤ)-1 := by linarith [diag_step j,hor_step j]
  rw [hh]; ring

lemma lift_site (hw : 0 < W j) (hv : 0 < V j) (m : ℤ) :
    ∃ (i : Idx j) (a b : ℤ), Lift (W j) m (ix i) a ∧ Lift (V j) m (iy i) b ∧
      0 ≤ ix i+a ∧ ix i+a ≤ W j ∧ 0 ≤ iy i+b ∧ iy i+b ≤ V j := by
  obtain ⟨x,a,hx,ha,h₁⟩ := lift_step hw m
  obtain ⟨y,b,hy,hb,h₂⟩ := lift_step hv m
  obtain ⟨i,hi,hl⟩ := grid_index ⟨hx.1,hx.2.1⟩ ⟨hy.1,hy.2.1⟩
    (hx.parity.trans hy.parity.symm)
  exact ⟨i,a,b,by rw [hi,hl]; exact ⟨hx,hy,ha,h₁,hb,h₂⟩⟩

lemma phase_residues {x y : ℤ} (he : x%2 = y%2) (j : ℕ) :
    2*W j ∣ phase j x y-x ∧ 2*V j ∣ phase j x y-y := by
  obtain ⟨q,hq⟩ : 2 ∣ x-y := by rw [Int.dvd_iff_emod_eq_zero]; omega
  have h₁ := congrArg (fun c => c*x) (transition j)
  have h₂ := congrArg (fun c => c*y) (transition j)
  have h₃ := congrArg (fun c => (H j:ℤ)*W j*c) hq
  have h₄ := congrArg (fun c => (L j:ℤ)*V j*c) hq
  dsimp at h₁ h₂ h₃ h₄
  unfold phase
  exact ⟨⟨H j*q,by linarith⟩,⟨L j*q,by linarith⟩⟩

lemma initial_lifts (j : ℕ) (i : Idx j) :
    (Lift (W j) (pos j i) (ix i) 1 ∧ Lift (V j) (pos j i) (iy i) 1) ∧
    (Lift (W j) (neg j i) (ix i) 1 ∧ Lift (V j) (neg j i) (iy i) (-1)) := by
  have he : ix i%2 = iy i%2 := parity_site (number j i)
  have hx : 0 ≤ ix i ∧ ix i ≤ W j := col_range (number j i)
  have hy : 0 ≤ iy i ∧ iy i ≤ V j := row_range (number j i)
  have hp := phase_residues he j
  have hn := phase_residues (show ix i%2 = (-iy i)%2 by omega) j
  exact ⟨⟨⟨hx.1,hx.2,.inl rfl,by rw [one_mul]; exact hp.1⟩,
    ⟨hy.1,hy.2,.inl rfl,by rw [one_mul]; exact hp.2⟩⟩,
    ⟨⟨hx.1,hx.2,.inl rfl,by rw [one_mul]; exact hn.1⟩,
    ⟨hy.1,hy.2,.inr rfl,by rw [neg_mul,one_mul]; exact hn.2⟩⟩⟩

end Separation.Square.InfiniteJumps.Grid
