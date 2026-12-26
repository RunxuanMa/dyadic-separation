import Comparison

/-! Uniform first variation on complete staggered grids. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
open scoped RealInnerProductSpace

def direction (a : Plane) := ‖a‖⁻¹ • a

lemma direction_neg (a : Plane) : direction (-a) = - direction a := by
  unfold direction
  rw [norm_neg,smul_neg]

def remDist (a b : Plane) := ‖b‖ - ‖a‖ - ⟪direction a,b-a⟫

lemma remDist_id (a b : Plane) :
    2*‖a‖*remDist a b = ‖b-a‖^2 - (‖b‖-‖a‖)^2 := by
  by_cases ha : a = 0
  · simp [ha]
  have hn := norm_ne_zero_iff.mpr ha
  unfold remDist direction
  rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq,
    norm_sub_sq_real, real_inner_comm b a]
  field_simp
  ring

lemma remDist_nonneg (a b : Plane) : 0 ≤ remDist a b := by
  by_cases ha : a = 0
  · simp [remDist,direction,ha]
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le b a) 2
  rw [sq_abs] at h
  have hp := norm_pos_iff.mpr ha
  nlinarith [remDist_id a b]

lemma remDist_le (a b : Plane) : 2*‖a‖*remDist a b ≤ ‖b-a‖^2 := by
  rw [remDist_id]
  exact sub_le_self _ (sq_nonneg _)

variable {n : ℕ}

def force (x : Config n) (i : Fin n) := ∑ l, direction (x i - x l)
def work (x y : Config n) := ∑ i, ⟪force x i, y i-x i⟫

theorem work_id (x y : Config n) :
    2 * (total y - total x - work x y) =
    ∑ i, ∑ l, remDist (x i-x l) (y i-y l) := by
  have h (i l : Fin n) :
      remDist (x i-x l) (y i-y l) =
        ‖y i-y l‖ - ‖x i-x l‖ -
        ⟪direction (x i-x l),y i-x i⟫ - ⟪direction (x l-x i),y l-x l⟫ := by
    unfold remDist
    rw [show y i-y l-(x i-x l) = (y i-x i) - (y l-x l) by abel,
        show x l-x i = -(x i-x l) by abel,direction_neg,inner_neg_left,inner_sub_right]
    ring
  unfold total work force
  rw [score_all,score_all]
  simp only [h,sum_sub_distrib,sum_inner]
  rw [sum_comm (f := fun i l => ⟪direction (x l-x i),y l-x l⟫)]
  ring

lemma supporting (x y : Config n) : total x + work x y ≤ total y := by
  have h : 0 ≤ ∑ i, ∑ l, remDist (x i-x l) (y i-y l) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => remDist_nonneg _ _
  linarith [work_id x y]

/-- A reusable, division-free pair estimate. Here k is the row parameter
and r is any lower bound on 2*k times the old distance. -/
lemma scaled_remDist {a b : Plane} {K r A : ℝ} (hk : 0 < K)
    (hx : r ≤ 2*K*‖a‖) (hd : K^3*‖b-a‖ ≤ 2*A) :
    r * K^5 * remDist a b ≤ 4*A^2 := by
  have h₁ := mul_le_mul_of_nonneg_right hx
    (mul_nonneg (pow_nonneg hk.le 5) (remDist_nonneg a b))
  have h₂ := mul_le_mul_of_nonneg_left (remDist_le a b) (pow_nonneg hk.le 6)
  have h₃ := pow_le_pow_left₀ (by positivity) hd 2
  linarith only [h₁,h₂,h₃]

variable {j : ℕ}

abbrev Idx (j : ℕ) := Fin (population j)

def ix {j : ℕ} (i : Idx j) := col (number j i)
def iy {j : ℕ} (i : Idx j) := row (number j i)
def ref (j : ℕ) : Config (population j) := pack j 0 (fun _ => 0)

lemma index_ext {i l : Idx j} (hx : ix i = ix l) (hy : iy i = iy l) : i = l :=
  (number j).injective (site_ext hx hy)

lemma ref_x (hj : 3 ≤ j) (i : Idx j) : (W j:ℝ) * ref j i 0 = ix i := by
  obtain ⟨h₁,h₂,-⟩ := sizes hj
  have hw : (0:ℝ) < W j := by linarith
  have hv : (0:ℝ) < V j := by linarith
  change (W j:ℝ) * (px j (fun _ => 0) (ix i) (iy i) / side j) = _
  simp only [px,dx,side,mul_zero,add_zero]
  field_simp

lemma ref_y (hj : 3 ≤ j) (i : Idx j) : (V j:ℝ) * ref j i 1 = iy i := by
  obtain ⟨h₁,h₂,-⟩ := sizes hj
  have hw : (0:ℝ) < W j := by linarith
  have hv : (0:ℝ) < V j := by linarith
  change (V j:ℝ) * (py j 0 (fun _ => 0) (ix i) (iy i) / side j) = _
  simp only [py,dy,side,sub_self,mul_zero,add_zero]
  field_simp

lemma k_pos (hj : 3 ≤ j) : (0:ℝ) < k j := by
  exact_mod_cast (show 0 < k j by have := large_coordinates hj; omega)

lemma population_upper (hj : 3 ≤ j) : (population j:ℝ) ≤ 2*(k j:ℝ)^2 := by
  obtain ⟨hw,hv,-⟩ := sizes hj
  have h : 2*(population j:ℝ) = ((W j:ℝ)+1)*((V j:ℝ)+1) := by
    unfold W V
    exact_mod_cast population_exact j
  have he : (W j:ℝ) + 1 ≤ 2*(V j:ℝ) := by
    have hu := (ratio_range hj).2
    rw [ratio,div_lt_iff₀ (by linarith : (0:ℝ) < V j)] at hu
    linarith
  have hb : (population j:ℝ) ≤ 2*(V j:ℝ)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right he (show (0:ℝ) ≤ V j + 1 by linarith)]
  simpa only [V,Int.cast_natCast] using hb

private lemma axes (a : Plane) : |a 0| ≤ ‖a‖ ∧ |a 1| ≤ ‖a‖ := by
  constructor <;> nlinarith [Square.norm_eq a, norm_nonneg a, sq_abs (a 0),
    sq_abs (a 1),sq_nonneg (a 0),sq_nonneg (a 1)]

lemma index_dist (hj : 3 ≤ j) (i l : Idx j) :
    |(ix i:ℝ)-ix l| ≤ 2*k j*‖ref j i-ref j l‖ ∧
    |(iy i:ℝ)-iy l| ≤ 2*k j*‖ref j i-ref j l‖ := by
  obtain ⟨hw,hv,-⟩ := sizes hj
  have hu : (W j:ℝ) ≤ 2*(V j:ℝ) := by nlinarith [square_defect j]
  have hv' : (V j:ℝ) = k j := by simp [V]
  rw [← ref_x hj i,← ref_x hj l,← ref_y hj i,← ref_y hj l,← mul_sub,← mul_sub,
    abs_mul,abs_mul,abs_of_pos (by linarith : (0:ℝ) < W j),
    abs_of_pos (by linarith : (0:ℝ) < V j)]
  obtain ⟨a,b⟩ := axes (ref j i-ref j l)
  rw [PiLp.sub_apply] at a b
  constructor
  · exact mul_le_mul (by linarith) a (abs_nonneg _) (by positivity)
  · exact mul_le_mul (by linarith) b (abs_nonneg _) (by positivity)

def near (j R : ℕ) (i : Idx j) : Finset (Idx j) :=
  univ.filter (fun l => |ix i-ix l| ≤ (R:ℤ) ∧ |iy i-iy l| ≤ (R:ℤ))

lemma near_card (j R : ℕ) (i : Idx j) : (near j R i).card ≤ (2*R+1)^2 := by
  have h (l : near j R i) := (mem_filter.mp l.property).2
  let g (l : near j R i) : Fin (2*R+1) × Fin (2*R+1) :=
    (⟨(ix i-ix l.val+R).toNat,by have := abs_le.mp (h l).1; omega⟩,
     ⟨(iy i-iy l.val+R).toNat,by have := abs_le.mp (h l).2; omega⟩)
  have hg : Function.Injective g := by
    intro a b he
    have hx := congrArg (fun x => x.1.val) he
    have hy := congrArg (fun x => x.2.val) he
    dsimp [g] at hx hy
    have aa := abs_le.mp (h a).1
    have ab := abs_le.mp (h a).2
    have ba := abs_le.mp (h b).1
    have bb := abs_le.mp (h b).2
    exact Subtype.ext (index_ext (by omega) (by omega))
  simpa [sq] using Fintype.card_le_of_injective g hg

lemma unit_dist (hj : 3 ≤ j) {i l : Idx j} (hne : i ≠ l) :
    1 ≤ 2*k j*‖ref j i-ref j l‖ := by
  obtain ⟨a,b⟩ := index_dist hj i l
  by_contra! h
  have hx : |ix i-ix l| < (1:ℤ) := by exact_mod_cast (a.trans_lt h)
  have hy : |iy i-iy l| < (1:ℤ) := by exact_mod_cast (b.trans_lt h)
  simp only [abs_lt] at hx hy
  exact hne (index_ext (by omega) (by omega))

lemma far_dist (hj : 3 ≤ j) {R : ℕ} {i l : Idx j} (hf : l ∉ near j R i) :
    (R:ℝ) ≤ 2*k j*‖ref j i-ref j l‖ := by
  obtain ⟨a,b⟩ := index_dist hj i l
  by_contra! h
  have hx : |ix i-ix l| ≤ (R:ℤ) := by exact_mod_cast (a.trans_lt h).le
  have hy : |iy i-iy l| ≤ (R:ℤ) := by exact_mod_cast (b.trans_lt h).le
  exact hf (mem_filter.mpr ⟨mem_univ _,hx,hy⟩)

/-- The bound is in the unit square. The constant is independent of j. -/
def Close (j : ℕ) (A : ℝ) (y : Config (population j)) :=
  ∀ i, (k j:ℝ)^3 * ‖y i-ref j i‖ ≤ A

variable {A : ℝ} {y : Config (population j)}

def lossAt (j : ℕ) (y : Config (population j)) (i l : Idx j) :=
  remDist (ref j i - ref j l) (y i - y l)

lemma Close.term (h : Close j A y) (hj : 3 ≤ j) (R : ℕ) (i l : Idx j) :
    R * (k j:ℝ)^5 * lossAt j y i l ≤
      4*A^2 + (if l ∈ near j R i then (1:ℝ) else 0) * (4*A^2*R) := by
  have hp := k_pos hj
  have hd : (k j:ℝ)^3 * ‖(y i-y l) - (ref j i-ref j l)‖ ≤ 2*A := by
    rw [show (y i-y l) - (ref j i-ref j l) = (y i-ref j i) - (y l-ref j l) by abel]
    have h₀ := norm_sub_le (y i-ref j i) (y l-ref j l)
    linarith [mul_le_mul_of_nonneg_left h₀ (pow_nonneg hp.le 3),h i,h l]
  unfold lossAt
  by_cases hn : l ∈ near j R i
  · rw [if_pos hn]
    by_cases he : i = l
    · subst l; simp [remDist,direction]; positivity
    have h₁ := scaled_remDist hp (unit_dist hj he) hd
    nlinarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) R)]
  rw [if_neg hn,zero_mul,add_zero]
  exact scaled_remDist hp (far_dist hj hn) hd

lemma Close.row (h : Close j A y) (hj : 3 ≤ j) (R : ℕ) (i : Idx j) :
    R*(k j:ℝ)^5 * ∑ l, lossAt j y i l ≤
      4*A^2*((population j:ℝ)+R*(2*(R:ℝ)+1)^2) := by
  rw [Finset.mul_sum]
  apply le_trans (sum_le_sum (s := univ) (fun l _ => h.term hj R i l))
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← sum_mul,sum_boole,show univ.filter (· ∈ near j R i) = near j R i by ext; simp]
  have he : ((near j R i).card:ℝ) ≤ (2*(R:ℝ)+1)^2 := by exact_mod_cast near_card j R i
  linarith [mul_le_mul_of_nonneg_right he (show (0:ℝ) ≤ 4*A^2*R by positivity)]

theorem Close.error (h : Close j A y) (hj : 3 ≤ j) {R : ℕ}
    (hr : R*(2*R+1)^2 ≤ k j) :
    R * (k j:ℝ) * (total y-total (ref j)-work (ref j) y) ≤ 12*A^2 := by
  have h₁ := sum_le_sum (s := univ) (fun i _ => h.row hj R i)
  rw [← Finset.mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h₁
  unfold lossAt at h₁
  rw [← work_id] at h₁
  have h₂ : R * (2*(R:ℝ)+1)^2 ≤ (k j:ℝ) := by exact_mod_cast hr
  have h₃ : (k j:ℝ) ≤ (k j:ℝ)^2 := by
    have hs : (1:ℝ) ≤ k j := by exact_mod_cast (show 1 ≤ k j by have := lower j; omega)
    nlinarith
  have h₄ : (population j:ℝ) + R * (2*(R:ℝ)+1)^2 ≤ 3*(k j:ℝ)^2 := by
    linarith [population_upper hj]
  have h₅ := mul_le_mul (population_upper hj)
    (mul_le_mul_of_nonneg_left h₄ (show (0:ℝ) ≤ 4*A^2 by positivity))
    (by positivity) (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 2*(k j:ℝ)^4 by have := k_pos hj; positivity)
  linarith only [h₁,h₅]

theorem small_error (A ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ y : Config (population j), Close j A y →
      0 ≤ (k j:ℝ) * (total y-total (ref j)-work (ref j) y) ∧
      (k j:ℝ) * (total y-total (ref j)-work (ref j) y) ≤ ε := by
  obtain ⟨R,hR⟩ := exists_nat_gt (12*A^2/ε)
  have hp : (0:ℝ) < R := lt_of_le_of_lt (by positivity) hR
  rw [div_lt_iff₀ hε] at hR
  filter_upwards [eventually_ge_atTop 3,eventually_ge_atTop (R*(2*R+1)^2)] with j hj hr
  intro y h
  constructor
  · exact mul_nonneg (k_pos hj).le (by linarith [supporting (ref j) y])
  · apply le_of_mul_le_mul_left _ hp
    have hv : R*(2*R+1)^2 ≤ k j := by have := lower j; omega
    linarith [h.error hj hv]

def waveVec (b x y : ℝ) : Plane := WithLp.toLp 2 ![x+y,b*(x-y)]

def pos (j : ℕ) (i : Idx j) := phase j (ix i) (iy i)
def neg (j : ℕ) (i : Idx j) := phase j (ix i) (-iy i)

lemma pack_shift (j : ℕ) (t : ℝ) (f : ℤ → ℝ) (i : Idx j) :
    pack j t f i - ref j i = (radius j/side j) •
      waveVec (slope j t) (f (pos j i)) (f (neg j i)) := by
  ext a
  fin_cases a
  · change px j f (ix i) (iy i) / side j - px j (fun _ => 0) (ix i) (iy i) / side j =
      radius j / side j * (f (pos j i)+f (neg j i))
    unfold px dx pos neg
    ring
  · change py j t f (ix i) (iy i) / side j - py j 0 (fun _ => 0) (ix i) (iy i) / side j =
      radius j / side j * (slope j t*(f (pos j i)-f (neg j i)))
    unfold py dy pos neg
    ring

lemma ratio_side (hj : 3 ≤ j) :
    0 < radius j/side j ∧ (k j:ℝ)^3 * (radius j / side j) ≤ 5 := by
  have hv := (sizes hj).2.1
  have hn : (0:ℝ) < V j := by linarith
  have hw := wide hj
  have hs := side_pos hj
  refine ⟨div_pos (rad_range hj).1 hs,?_⟩
  have he : (k j:ℝ) = V j := by simp [V]
  rw [he,← mul_div_assoc,div_le_iff₀ hs]
  unfold side
  linarith [sq_nonneg (V j:ℝ),mul_lt_mul_of_pos_right hw hn,
    congrArg (fun x => (V j:ℝ)^2*x) (normalize hj).1]

lemma waveVec_bound {b x y : ℝ} (hb : |b| ≤ 1) (hx : |x| ≤ 10) (hy : |y| ≤ 10) :
    ‖waveVec b x y‖ ≤ 40 := by
  apply (mass_ge _).trans
  change |x+y| + |b*(x-y)| ≤ 40
  rw [abs_mul]
  have h := mul_le_mul_of_nonneg_right hb (abs_nonneg (x-y))
  linarith [abs_add_le x y,abs_sub x y]

lemma wave_close (hj : 3 ≤ j) {t : ℝ} {f : ℤ → ℝ} (ht : -50 ≤ t ∧ t ≤ 50)
    (hf : ∀ i, |f i| ≤ 10) : Close j 200 (pack j t f) := by
  intro i
  rw [pack_shift,norm_smul,Real.norm_eq_abs,abs_of_pos (ratio_side hj).1,← mul_assoc]
  have hb : |slope j t| ≤ 1 := by
    obtain ⟨hl,hu⟩ := slope_range hj ht.1 ht.2
    rw [abs_le]
    constructor <;> linarith
  have h := waveVec_bound hb (hf (pos j i)) (hf (neg j i))
  exact (mul_le_mul (ratio_side hj).2 h (norm_nonneg _) (by norm_num)).trans (by norm_num)

lemma Params.close (p : Params j) (hj : 3 ≤ j) (l : ℤ) :
    Close j 200 (p.points l) :=
  wave_close hj (tilt_bounds p.tilt)
    (fourWave_bound hj (by linarith [p.amp.1]) (by linarith [p.amp.2]) l)

def firstOrder (j : ℕ) (y : Config (population j)) := total (ref j) + work (ref j) y
def firstWeight (p : Params j) (m : ℤ) := -(k j:ℝ) * firstOrder j (p.points m)

theorem weight_le (p : Params j) (m : ℤ) : weight p m ≤ firstWeight p m :=
  mul_le_mul_of_nonpos_left (supporting (ref j) (p.points m)) (by simp)

theorem firstWeight_error {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (p : Params j) (m : ℤ), firstWeight p m ≤ weight p m + ε := by
  filter_upwards [eventually_ge_atTop 3,small_error 200 ε hε] with j hj h
  intro p m
  unfold firstWeight weight firstOrder
  linarith [(h _ (p.close hj m)).2]

end Separation.Square.InfiniteJumps.Grid
