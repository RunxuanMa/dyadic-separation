import DualScore

/-! Residue fibers of the reflected grid and first differences of the cost. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset
variable {j : ℕ}

lemma crt_phase (j : ℕ) (x y m : ℤ) :
    P j/2 ∣ phase j x y - m ↔ W j ∣ x-m ∧ V j ∣ y-m := by
  rw [period_area]
  constructor
  · rintro ⟨a,ha⟩
    unfold phase at ha
    have he := congrArg (fun t => t*x) (transition j)
    have hv := congrArg (fun t => t*y) (transition j)
    dsimp at he hv
    exact ⟨⟨V j*a-(H j:ℤ)*(x-y),by linarith⟩,
      ⟨W j*a-(L j:ℤ)*(x-y),by linarith⟩⟩
  rintro ⟨⟨a,ha⟩,⟨d,hd⟩⟩
  refine ⟨(L j:ℤ)*a-(H j:ℤ)*d,?_⟩
  rw [show x=m+W j*a by linarith,show y=m+V j*d by linarith]
  have he := congrArg (fun t => t*m) (transition j)
  dsimp at he
  unfold phase; linarith

def fiber (j : ℕ) (m : ℤ) := (rect j).filter fun z => P j/2 ∣ phase j z.1 z.2 - m

lemma fiber_mem (j : ℕ) (x y m : ℤ) :
    (x,y) ∈ fiber j m ↔
    (0 ≤ x ∧ x ≤ W j) ∧ (0 ≤ y ∧ y ≤ V j) ∧ W j ∣ x-m ∧ V j ∣ y-m := by
  simp only [fiber,rect,mem_filter,mem_product,mem_Icc,crt_phase,and_assoc]

lemma fiber_coord {x m w : ℤ} (hx : 0 ≤ x ∧ x ≤ w) (hd : w ∣ x-m) :
    x = m%w ∨ x = w := by
  rcases hx.2.eq_or_lt with h|h
  · exact .inr h
  exact .inl ((Int.emod_eq_of_lt hx.1 h).symm.trans
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd)))

lemma fiber_small (j : ℕ) (m : ℤ) : (fiber j m).card ≤ 4 := by
  have hs : fiber j m ⊆ ({m%W j,W j} : Finset ℤ) ×ˢ ({m%V j,V j} : Finset ℤ) := by
    rintro ⟨x,y⟩ hz
    obtain ⟨hx,hy,h₁,h₂⟩ := (fiber_mem j _ _ _).mp hz
    simp only [mem_product,mem_insert,mem_singleton]
    exact ⟨fiber_coord hx h₁,fiber_coord hy h₂⟩
  have hb (w : ℤ) : ({m%w,w} : Finset ℤ).card ≤ 2 := by
    exact (card_insert_le _ _).trans (by simp)
  exact (card_le_card hs).trans (by rw [card_product]; exact Nat.mul_le_mul (hb _) (hb _))

def InteriorIndex (j : ℕ) (m : ℤ) := (¬ W j ∣ m) ∧ ¬ V j ∣ m

lemma fiber_unique (hj : 3 ≤ j) {m : ℤ} (hm : InteriorIndex j m) :
    fiber j m = {(m%W j,m%V j)} := by
  have hw : 0 < W j := by have := geom_bounds hj; omega
  have hv : 0 < V j := by have := geom_bounds hj; omega
  ext ⟨x,y⟩
  rw [fiber_mem,mem_singleton,Prod.mk.injEq]
  constructor
  · rintro ⟨hx,hy,h₁,h₂⟩
    constructor
    · refine (fiber_coord hx h₁).resolve_right fun he => hm.1 ?_
      obtain ⟨q,hq⟩ := h₁
      exact ⟨1-q,by linarith⟩
    · refine (fiber_coord hy h₂).resolve_right fun he => hm.2 ?_
      obtain ⟨q,hq⟩ := h₂
      exact ⟨1-q,by linarith⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨⟨Int.emod_nonneg _ hw.ne',(Int.emod_lt_of_pos _ hw).le⟩,
    ⟨Int.emod_nonneg _ hv.ne',(Int.emod_lt_of_pos _ hv).le⟩,
    ⟨-(m/W j),by linarith [Int.emod_add_mul_ediv m (W j)]⟩,
    ⟨-(m/V j),by linarith [Int.emod_add_mul_ediv m (V j)]⟩⟩

lemma frame_targets (j : ℕ) (b : ℝ) (m : ℤ) :
    frame j b m = ∑ z ∈ rect j, flux j b z.1 z.2 * wave j (phase j z.1 z.2 - m) := by
  rw [frame,box_eq]
  simp only [flux,rect,sum_product,sum_mul]

lemma gated_odd (j : ℕ) (b : ℝ) (x y : ℤ) :
    gated j b (-x) (-y) = -gated j b x y := by
  have he : (-x- -y)%2 = (x-y)%2 := by omega
  simp only [gated,he,ray_neg]
  split <;> simp

lemma flux_sum (j : ℕ) (b : ℝ) :
    ∑ z ∈ rect j, flux j b z.1 z.2 = 0 := by
  let g := fun z a : ℤ × ℤ => gated j b (z.1-a.1) (z.2-a.2)
  have he (z : ℤ × ℤ) : flux j b z.1 z.2 = ∑ a ∈ rect j, g z a := by
    rw [rect,sum_product]; rfl
  have hn (z a : ℤ × ℤ) : g a z = -g z a := by
    unfold g
    rw [← neg_sub z.1 a.1,← neg_sub z.2 a.2,gated_odd]
  have h : ∑ z ∈ rect j, ∑ a ∈ rect j, g z a = -(∑ z ∈ rect j, ∑ a ∈ rect j, g z a) := by
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => hn _ _
  simp only [he]; linarith

theorem frame_step (hj : 3 ≤ j) (b : ℝ) (m : ℤ) :
    frame j b m - frame j b (m-1) = ∑ z ∈ fiber j m, flux j b z.1 z.2 := by
  rw [frame_targets,frame_targets,← sum_sub_distrib,fiber,sum_filter]
  have he (z : ℤ × ℤ) :
      flux j b z.1 z.2 * wave j (phase j z.1 z.2 - m) -
      flux j b z.1 z.2 * wave j (phase j z.1 z.2 - (m-1)) =
      (if P j/2 ∣ phase j z.1 z.2 - m then flux j b z.1 z.2 else 0) -
        flux j b z.1 z.2 * (2*rate j) := by
    rw [show phase j z.1 z.2 - (m-1) = phase j z.1 z.2-m+1 by ring,← mul_sub,
      ← neg_sub,wave_step hj]
    split <;> ring
  simp only [he,sum_sub_distrib,← sum_mul,flux_sum,zero_mul,sub_zero]

theorem cost_step (hj : 3 ≤ j) (p : Params j) (m : ℤ) :
    cost p m - cost p (m-1) = coeff p * ∑ z ∈ fiber j m, flux j (slope j p.t) z.1 z.2 := by
  rw [cost_frame hj,cost_frame hj,← mul_sub,frame_step hj]

theorem cost_interior (hj : 3 ≤ j) (p : Params j) {m : ℤ} (hm : InteriorIndex j m) :
    cost p m - cost p (m-1) = coeff p * flux j (slope j p.t) (m%W j) (m%V j) := by
  rw [cost_step hj,fiber_unique hj hm,sum_singleton]

end Separation.Square.InfiniteJumps.Grid
