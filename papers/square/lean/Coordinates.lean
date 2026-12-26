import Lifts

/-! Any labeled configuration has an odd periodic profile after normal restoration. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

variable {j : ℕ} {m : ℤ}

def delta (j : ℕ) (y : Config (population j)) (i : Idx j) (a : Fin 2) :=
  restore (j := j) y i a - ref j i a

lemma dx_vanish (hj : 3 ≤ j) (y : Config (population j)) (i : Idx j)
    (h : ix i = 0 ∨ ix i = W j) : delta j y i 0 = 0 := by
  have hp : (0:ℝ) < W j := by linarith [(sizes hj).1]
  have he : ref j i 0 = 0 ∨ ref j i 0 = 1 := by
    rcases h with h|h
    · left; apply mul_left_cancel₀ hp.ne'
      rw [ref_x hj,h,Int.cast_zero,mul_zero]
    · right; apply mul_left_cancel₀ hp.ne'
      rw [ref_x hj,h,mul_one]
  exact sub_eq_zero.mpr (if_pos he)

lemma dy_vanish (hj : 3 ≤ j) (y : Config (population j)) (i : Idx j)
    (h : iy i = 0 ∨ iy i = V j) : delta j y i 1 = 0 := by
  have hp : (0:ℝ) < V j := by linarith [(sizes hj).2.1]
  have he : ref j i 1 = 0 ∨ ref j i 1 = 1 := by
    rcases h with h|h
    · left; apply mul_left_cancel₀ hp.ne'
      rw [ref_y hj,h,Int.cast_zero,mul_zero]
    · right; apply mul_left_cancel₀ hp.ne'
      rw [ref_y hj,h,mul_one]
  exact sub_eq_zero.mpr (if_pos he)

def signedValue (p : Params j) (y : Config (population j)) (i : Idx j) (a b : ℤ) :=
  ((a:ℝ)*delta j y i 0 + (b:ℝ)*delta j y i 1 / slope j p.t) / (2*(radius j/side j))

def Chart (j : ℕ) (m : ℤ) (i : Idx j) (a b : ℤ) :=
  Lift (W j) m (ix i) a ∧ Lift (V j) m (iy i) b

lemma chart_eq (hj : 3 ≤ j) {i l : Idx j} {a b c d : ℤ}
    (h : Chart j m i a b) (g : Chart j m l c d) (p : Params j)
    (y : Config (population j)) : signedValue p y i a b = signedValue p y l c d := by
  have hw : 0 < W j := by have := geom_bounds hj; omega
  have hv : 0 < V j := by have := geom_bounds hj; omega
  obtain ⟨hx,ha⟩ := h.1.unique g.1 hw
  obtain ⟨hy,hb⟩ := h.2.unique g.2 hv
  have hi := index_ext hx hy
  subst l
  have he : (a:ℝ)*delta j y i 0 = (c:ℝ)*delta j y i 0 := by
    rcases ha with rfl|ha
    · rfl
    simp [dx_vanish hj y i ha]
  have he' : (b:ℝ)*delta j y i 1 = (d:ℝ)*delta j y i 1 := by
    rcases hb with rfl|hb
    · rfl
    simp [dy_vanish hj y i hb]
  unfold signedValue; rw [he,he']

def Reads (p : Params j) (y : Config (population j)) (f : ℤ → ℝ) :=
  ∀ (m : ℤ) (i : Idx j) (a b : ℤ), Chart j m i a b → f m = signedValue p y i a b

lemma reads_exist (hj : 3 ≤ j) (p : Params j) (y : Config (population j)) :
    ∃ f, Reads p y f := by
  have hw : 0 < W j := by have := geom_bounds hj; omega
  have hv : 0 < V j := by have := geom_bounds hj; omega
  choose i a b h using lift_site hw hv
  refine ⟨fun m => signedValue p y (i m) (a m) (b m),?_⟩
  intro m l c d g
  exact chart_eq hj ⟨(h m).1,(h m).2.1⟩ g p y

variable {p : Params j} {y : Config (population j)} {f : ℤ → ℝ}

lemma chart_site (hj : 3 ≤ j) (m : ℤ) : ∃ (i : Idx j) (a b : ℤ), Chart j m i a b := by
  have hw : 0 < W j := by have := geom_bounds hj; omega
  have hv : 0 < V j := by have := geom_bounds hj; omega
  obtain ⟨i,a,b,hx,hy,_⟩ := lift_site hw hv m
  exact ⟨i,a,b,hx,hy⟩

lemma Reads.periodic (h : Reads p y f) (hj : 3 ≤ j) : Cyclic (P j) f := by
  intro m n hn
  obtain ⟨i,a,b,ha,hb⟩ := chart_site hj n
  rw [h n i a b ⟨ha,hb⟩,h m i a b ⟨ha.period_x hn,hb.period_y hn⟩]

lemma Reads.odd (h : Reads p y f) (hj : 3 ≤ j) (m : ℤ) : f (-m) = -f m := by
  obtain ⟨i,a,b,ha,hb⟩ := chart_site hj m
  rw [h m i a b ⟨ha,hb⟩,h (-m) i (-a) (-b) ⟨ha.neg,hb.neg⟩]
  unfold signedValue; push_cast; ring

lemma Reads.decode (h : Reads p y f) (hj : 3 ≤ j) {i : Idx j} {a b : ℤ}
    (hc : Chart j m i a b) :
    radius j/side j*(f m+f (Y j*m)) = (a:ℝ)*delta j y i 0 ∧
    radius j/side j*(slope j p.t*(f m-f (Y j*m))) = (b:ℝ)*delta j y i 1 := by
  have h₁ := (rad_range hj).1
  have h₃ := side_pos hj
  have h₂ : 0 < slope j p.t := by linarith [(p.bRange hj).1]
  rw [h m i a b hc,h _ i a (-b) ⟨hc.1.paired_x,hc.2.paired_y⟩]
  unfold signedValue
  rw [Int.cast_neg]
  constructor <;> field_simp <;> ring

theorem Reads.realizes (h : Reads p y f) (hj : 3 ≤ j) : Realizes p y f := by
  have hf := h.periodic hj
  refine ⟨hf,h.odd hj,?_⟩
  funext i
  suffices pack j p.t f i - ref j i = restore (j := j) y i - ref j i from sub_left_inj.mp this
  rw [pack_shift]
  obtain ⟨hx,hy⟩ := h.decode hj (m := pos j i) (i := i) (a := 1) (b := 1) (initial_lifts j i).1
  have he : f (Y j*pos j i) = f (neg j i) := hf _ _ (paired_phase j (ix i) (iy i))
  simp only [Int.cast_one,one_mul,he] at hx hy
  ext c; fin_cases c
  · exact hx
  · exact hy

lemma reset_error (j : ℕ) (y : Config (population j)) (i : Idx j) (a : Fin 2) :
    |delta j y i a| ≤ ‖y i - ref j i‖ := by
  have hh : |(y i - ref j i) a| ≤ ‖y i - ref j i‖ := by
    have h₁ := Square.norm_eq (y i - ref j i)
    have h₂ := norm_nonneg (y i - ref j i)
    rw [← sq_le_sq₀ (abs_nonneg _) h₂,sq_abs,h₁]
    fin_cases a
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  change |resetAxis (ref j i a) (y i a) - ref j i a| ≤ _
  unfold resetAxis
  split
  · rw [sub_self,abs_zero]; exact norm_nonneg _
  exact hh

lemma scale_lower (hj : 3 ≤ j) : 2 ≤ (k j:ℝ)^3*(radius j / side j) := by
  rw [show (k j:ℝ) = V j by simp [V],← mul_div_assoc,le_div_iff₀ (side_pos hj)]
  have hv : (0:ℝ) < V j := by linarith [(sizes hj).2.1]
  have hw : (W j:ℝ) ≤ 2*V j := by exact_mod_cast (dims hj).1
  unfold side
  linarith [congrArg (fun c => (V j:ℝ)^2*c) (normalize hj).1,
    mul_le_mul_of_nonneg_right hw hv.le,sq_nonneg (V j:ℝ)]

lemma Reads.bounded (h : Reads p y f) (hj : 3 ≤ j) {A : ℝ} (ha : 0 ≤ A)
    (hc : Close j A y) (m : ℤ) : |f m| ≤ A := by
  obtain ⟨i,a,b,ha',hb'⟩ := chart_site hj m
  have h₁ : |(a:ℝ)| = 1 := by rcases ha'.2.2.1 with rfl|rfl <;> norm_num
  have h₂ : |(b:ℝ)| = 1 := by rcases hb'.2.2.1 with rfl|rfl <;> norm_num
  have ht := (p.bRange hj).1
  have hs : 0 < slope j p.t := by linarith
  have h₃ : |(b:ℝ)*delta j y i 1 / slope j p.t| ≤ 2*‖y i-ref j i‖ := by
    rw [abs_div,abs_mul,h₂,one_mul,abs_of_pos hs,div_le_iff₀ hs]
    linarith [reset_error j y i 1,mul_le_mul_of_nonneg_left ht (norm_nonneg (y i-ref j i))]
  have h₄ : |(a:ℝ)*delta j y i 0+(b:ℝ)*delta j y i 1 / slope j p.t| ≤
      3*‖y i-ref j i‖ := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,h₁,one_mul]; linarith [reset_error j y i 0]
  have hk := k_pos hj
  have hr := (ratio_side hj).1
  rw [h m i a b ⟨ha',hb'⟩,signedValue,abs_div,abs_of_pos (by positivity :
    0 < 2*(radius j/side j)),div_le_iff₀ (by positivity)]
  apply h₄.trans
  apply le_of_mul_le_mul_left _ (show 0 < (k j:ℝ)^3 by positivity)
  linarith [hc i,mul_le_mul_of_nonneg_left (scale_lower hj) ha]

end Separation.Square.InfiniteJumps.Grid
