import Stairs

/-! Rounding the monotone envelope gives four levels with a small periodic residual. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Filter Finset
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {B D ε b : ℝ}

def levelStairs (hj : 3 ≤ j) (p : Params j) (hf : Cyclic (P j) f) (b : ℝ) :
    Stairs j where
  q i := round ((envelope p f i - b)/p.A)
  mono := by
    intro i l hi
    dsimp only
    rw [round_eq,round_eq]
    apply Int.floor_mono
    exact add_le_add (div_le_div_of_nonneg_right
      (by linarith [envelope_mono hj p hf hi]) (amp_pos p).le) le_rfl
  period := by
    intro i z
    rw [envelope_period hj p hf,add_sub_right_comm,add_div,mul_div_cancel_right₀ _ (amp_pos p).ne',
      round_add_intCast]

def remMass (p : Params j) (f : ℤ → ℝ) (b : ℝ) (s : Stairs j) (i : ℤ) :=
  primitive p f i - b - s.q i * p.A

lemma remMass_per (hj : 3 ≤ j) (p : Params j) (hf : Cyclic (P j) f) (b : ℝ) (s : Stairs j) :
    Cyclic (P j) (remMass p f b s) := by
  rintro i l ⟨z,hz⟩
  unfold remMass
  rw [show i=l+P j*z by linarith,prim_period hj p hf,s.period,Int.cast_add]
  ring

lemma remMass_est (hj : 3 ≤ j) (p : Params j) (hf : Cyclic (P j) f) (b : ℝ) (i : ℤ) :
    |remMass p f b (levelStairs hj p hf b) i| ≤
      miss p.A (primitive p f i-b)+2*phaseMass j (dFall p f) := by
  let u := envelope p f i - b
  let v := primitive p f i - b
  have h : |v-u| ≤ phaseMass j (dFall p f) := by
    unfold u v; rw [sub_sub_sub_cancel_right,abs_of_nonpos (by linarith [envelope_ge p f i])]
    linarith [envelope_le p hf i]
  have ha := miss_min (amp_pos p) u (round (v/p.A))
  change |v-(round (u/p.A):ℝ)*p.A| ≤ |v-(round (v/p.A):ℝ)*p.A| + _
  unfold miss at ha
  have h₁ := abs_sub_le v u ((round (u/p.A):ℝ)*p.A)
  have h₂ := abs_sub_le u v ((round (v/p.A):ℝ)*p.A)
  rw [abs_sub_comm u v] at h₂
  linarith

lemma remMass_half (hj : 3 ≤ j) (p : Params j) (hf : Cyclic (P j) f) (b : ℝ) (i : ℤ) :
    |remMass p f b (levelStairs hj p hf b) i| ≤ p.A/2+phaseMass j (dFall p f) := by
  let u := envelope p f i - b
  let v := primitive p f i - b
  have h : |v-u| ≤ phaseMass j (dFall p f) := by
    unfold u v; rw [sub_sub_sub_cancel_right,abs_of_nonpos (by linarith [envelope_ge p f i])]
    linarith [envelope_le p hf i]
  change |v-(round (u/p.A):ℝ)*p.A| ≤ _
  exact (abs_sub_le v u _).trans ((add_le_add h (miss_half (amp_pos p) u)).trans (by rw [add_comm]))

lemma remMass_window (p : Params j) (f : ℤ → ℝ) (b : ℝ) (s : Stairs j) (i : ℤ) :
    win p f i = remMass p f b s (i+Y j)-remMass p f b s i +
      ((s.q (i+Y j):ℝ)-s.q i-1)*p.A := by
  unfold remMass
  linarith [prim_window p f i]

lemma remMass_step (p : Params j) (f : ℤ → ℝ) (b : ℝ) (s : Stairs j) (i : ℤ) :
    density p f i = remMass p f b s (i+1)-remMass p f b s i +
      ((s.q (i+1):ℝ)-s.q i)*p.A := by
  unfold remMass
  linarith [prim_step p f i]

structure Rounded (p : Params j) (f : ℤ → ℝ) (b : ℝ) (s : Stairs j) (ε : ℝ) : Prop where
  error : ∑ i ∈ residues (P j), |remMass p f b s i| ≤ ε*P j
  half : ∀ i, |remMass p f b s i| ≤ p.A/2+phaseMass j (dFall p f)

theorem rounding (hb : 100 ≤ B) (D : ℝ) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (p : Params j) (f : ℤ → ℝ), Challenger p B f →
      expense p f ≤ D → ∃ (b : ℝ) (s : Stairs j), Rounded p f b s ε := by
  have hε : 0 < ε/3 := by positivity
  filter_upwards [almost_levels hb D hε,negative_small hb hε] with j h hn
  intro p f hc hd
  obtain ⟨b,he'⟩ := h p f hc hd
  refine ⟨b,levelStairs hc.size p hc.per b,?_,remMass_half hc.size p hc.per b⟩
  apply (sum_le_sum (fun i _ => remMass_est hc.size p hc.per b i)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,res_card (p_pos j)]
  unfold AlmostLevels at he'
  linarith [mul_le_mul_of_nonneg_left (hn p f hc) (real_period j).le]

end Separation.Square.InfiniteJumps.Grid
