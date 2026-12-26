import CostMix

/-! Cyclic interval tests for the conjugate phase. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Filter Finset

def segment (m l : ℤ) (g : ℤ → ℝ) := ∑ i ∈ residues l, g (m+i)

def arc (j : ℕ) (m l i : ℤ) : ℝ := if (i-m)%P j < l then 1 else 0

variable {j : ℕ} {l : ℤ} {g : ℤ → ℝ}

lemma arc_cyclic (j : ℕ) (m l : ℤ) : Cyclic (P j) (arc j m l) := by
  intro i t hi
  unfold arc
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    (Int.emod_eq_zero_of_dvd (show P j ∣ i-m-(t-m) by rwa [sub_sub_sub_cancel_right]))]

lemma arc_sum (hg : Cyclic (P j) g) (m : ℤ) (hl : l ≤ P j) :
    ∑ i ∈ residues (P j), arc j m l i * g i = segment m l g := by
  have h : Cyclic (P j) (fun i => arc j m l i * g i) := by
    intro i t hi; dsimp; rw [arc_cyclic j m l _ _ hi,hg _ _ hi]
  rw [← sum_shift (p_pos j) h m]
  have hs : (residues (P j)).filter (fun i => i < l) = residues l := by
    ext i; rw [mem_filter,mem_res,mem_res]; omega
  rw [segment,← hs,sum_filter]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_res] at hi
  simp only [arc,add_sub_cancel_left,Int.emod_eq_of_lt hi.1 hi.2,ite_mul,one_mul,zero_mul,
    add_comm i m]

lemma arc_mass (j : ℕ) (m : ℤ) (hl : 0 < l) (hu : l ≤ P j) :
    phaseMass j (arc j m l) = l := by
  have hh : Cyclic (P j) (fun _ => 1) := fun _ _ _ => rfl
  simpa [phaseMass,segment,res_card hl] using arc_sum hh m hu

lemma arc_drift (hj : 3 ≤ j) (m : ℤ) (l : ℤ) :
    phaseDrift j (arc j m l) 1 ≤ 2 := by
  have hp : 1 < P j := by have := geom_bounds hj; omega
  let e (z i : ℤ) : ℝ := if P j ∣ z-i then 1 else 0
  have he (z : ℤ) : ∑ i ∈ residues (P j), e z i = 1 :=
    sum_residue (p_pos j) (f := fun _ => 1) (fun _ _ _ => rfl) z
  rw [phaseDrift,show (2:ℝ) = 1+1 by norm_num]
  apply le_trans _ (le_of_eq (congrArg₂ (· + ·) (he (m-1)) (he (m+l-1))))
  dsimp only
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := remainder_step (by decide : (0:ℤ)<1) hp (i-m)
  have h₁ := Int.emod_nonneg (i-m) (p_pos j).ne'
  have h₂ := Int.emod_lt_of_pos (i-m) (p_pos j)
  have h₃ := Int.emod_nonneg (i-m+1) (p_pos j).ne'
  have ht := Int.emod_add_mul_ediv (i-m) (P j)
  have ha : (i-m)%P j = P j-1 → P j ∣ m-1-i := by
    intro hh; exact ⟨-((i-m)/P j)-1,by linarith⟩
  have hb : (i-m)%P j = l-1 → P j ∣ m+l-1-i := by
    intro hh; exact ⟨-((i-m)/P j),by linarith⟩
  unfold arc e
  rw [show i+1-m=i-m+1 by ring]
  by_cases hx : (i-m)%P j = P j-1
  · rw [if_pos (ha hx)]; split_ifs <;> norm_num
  by_cases hy : (i-m)%P j = l-1
  · rw [if_pos (hb hy)]; split_ifs <;> norm_num
  have he' : (i-m+1)%P j < l ↔ (i-m)%P j < l := by omega
  simp only [he',sub_self,abs_zero]
  split_ifs <;> norm_num

lemma phase_per (hg : Cyclic (P j) g) : Cyclic (P j) (fun i => g (Y j*i)) := by
  intro i t h
  exact hg _ _ (by rw [← mul_sub]; exact dvd_mul_of_dvd_right h _)

def SegmentMix (j : ℕ) (ε : ℝ) : Prop :=
  ∀ (g : ℤ → ℝ), Cyclic (P j) g → ∀ m l : ℤ, 0 < l → l ≤ P j →
    |(P j:ℝ)*segment m l (fun i => g (Y j*i))-l*phaseMass j g| ≤
      phaseTV j g * (ε*(P j:ℝ)*P j)

theorem segment_mix {ε : ℝ} (he : 0 < ε) : ∀ᶠ j in atTop, SegmentMix j ε := by
  obtain ⟨η,hη,h⟩ := mix_eventually he
  filter_upwards [eventually_ge_atTop 3,h,absorb_period 2 hη] with j hj hh hd
  intro g hg m l hl hu
  have hm := arc_mass j m hl hu
  have hs : phaseMass j (arc j m l) ≤ P j := by rw [hm]; exact_mod_cast hu
  have ht := hh 1 (Y j) _ _ (.inl ⟨rfl,rfl⟩)
    (show ∀ i, 0 ≤ arc j m l i by intro i; unfold arc; split <;> norm_num)
    (arc_cyclic j m l) hs ((arc_drift hj m l).trans hd) g hg
  rwa [hm,arc_sum (phase_per hg) m hu] at ht

lemma segment_telescope (f : ℤ → ℝ) (m : ℤ) (hl : 0 < l) :
    segment m l (fun i => f (i+1)-f i) = f (m+l)-f m := by
  rw [segment,residues,line_range (by omega)]
  have he := sum_range_sub (fun i : ℕ => f (m+i)) ((l-1).toNat+1)
  simpa only [Nat.cast_add,Nat.cast_one,← add_assoc,Nat.cast_zero,add_zero,
    Int.toNat_of_nonneg (show 0 ≤ l-1 by omega),show m+(l-1)+1=m+l by ring] using he

lemma density_segment (p : Params j) (f : ℤ → ℝ) (m : ℤ) (hl : 0 < l) :
    segment m l (density p f) = inc f m l + (l:ℝ)*(4*p.A*rate j) := by
  have h := segment_telescope f m hl
  unfold segment at *
  simp only [density,sum_add_distrib,sum_const,nsmul_eq_mul,res_card hl,h,inc]

end Separation.Square.InfiniteJumps.Grid
