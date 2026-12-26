import Separation.SquareGrowth

/-! # A quantitative gap on the two midlines of the square

A weighted average over four corners beats the distance potential of
each edge midpoint, uniformly in the other site. Interpolation along
the midline makes the same bound available in the interior.
-/
noncomputable section
namespace Separation.Square.JumpCorner
open Geometry Distance Cube Filter Topology Finset
open scoped RealInnerProductSpace Classical

/-- Put `s` on the chosen axis. -/
def xy (a : Fin 2) (s t : ℝ) : Plane :=
  if a = 0 then WithLp.toLp 2 ![s,t] else WithLp.toLp 2 ![t,s]

lemma xy_norm (a : Fin 2) (s t u v : ℝ) :
    ‖xy a s t - xy a u v‖ ^ 2 = (s-u)^2 + (t-v)^2 := by
  rw [norm_eq]
  fin_cases a <;> norm_num [xy];ring

lemma xy_corner (a : Fin 2) {s t : ℝ} (hs : s = 0 ∨ s = 1) (ht : t = 0 ∨ t = 1) :
    Corner (xy a s t) := by
  intro i
  fin_cases a <;> fin_cases i <;> norm_num [xy] <;> assumption

lemma coords (a : Fin 2) (p : Plane) : xy a (p a) (p (1-a)) = p := by
  ext i
  fin_cases a <;> fin_cases i <;> norm_num [xy] <;> rfl

lemma avg_bound {a b d s u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 ≤ s ∧ s ≤ 1) (hu : 0 ≤ u ∧ u ≤ 1)
    (ea : a^2 = s^2 + u^2) (eb : b^2 = (1-s)^2 + u^2)
    (ed : d^2 = (1/2-s)^2 + u^2) :
    d + u/12 ≤ (a+b)/2 ∧ d ≤ 1/2 + 2*u/3 ∧
      (u ≤ 4/5 → d + u/10 ≤ (a+b)/2) := by
  have ht : d^2 - 1/4 ≤ u := by
    nlinarith only [ed,mul_nonneg hs.1 (sub_nonneg.mpr hs.2),
      mul_nonneg hu.1 (sub_nonneg.mpr hu.2)]
  have hd' : d^2 ≤ 5/4 := by linarith [hu.2]
  have hl : d ≤ 9/8 := by nlinarith only [hd']
  have he : (a*b)^2 = (d^2-1/4)^2 + u^2 := by
    rw [mul_pow,ea,eb,ed];ring
  have hf : d^2-1/4+2*u/5 ≤ a*b := by
    have g : (d^2-1/4+2*u/5)^2 ≤ (a*b)^2 := by
      linarith only [he,mul_le_mul_of_nonneg_right ht hu.1,sq_nonneg u]
    exact le_of_sq_le_sq g (mul_nonneg ha hb)
  have hg : ((a+b)/2)^2 ≤ 3/2 := by
    nlinarith only [ea,eb,ed,hd',sq_nonneg (a-b)]
  have hk : (a+b)/2 ≤ 5/4 := by nlinarith only [hg]
  have hi : u/5 ≤ ((a+b)/2)^2 - d^2 := by
    linarith only [ea,eb,ed,hf]
  have hn : 0 ≤ (a+b)/2 - d := by
    apply sub_nonneg.mpr
    apply le_of_sq_le_sq _ (by positivity)
    linarith [hu.1]
  constructor
  · have hm := mul_le_mul_of_nonneg_right (add_le_add hk hl) hn
    linarith only [hm,hi,hu.1]
  constructor
  · apply le_of_sq_le_sq _ (by have := hu.1;positivity)
    nlinarith only [ed,mul_nonneg hs.1 (sub_nonneg.mpr hs.2),
      mul_nonneg hu.1 (sub_nonneg.mpr hu.2),hu.1]
  intro hu'
  have ht' : d^2 - 1/4 ≤ 4*u/5 := by
    nlinarith only [ed,mul_nonneg hs.1 (sub_nonneg.mpr hs.2),
      mul_nonneg hu.1 (sub_nonneg.mpr hu')]
  have hf' : d^2-1/4+12*u/25 ≤ a*b := by
    have g : (d^2-1/4+12*u/25)^2 ≤ (a*b)^2 := by
      linarith only [he,mul_le_mul_of_nonneg_right ht' hu.1,sq_nonneg u]
    exact le_of_sq_le_sq g (mul_nonneg ha hb)
  have hi' : 6*u/25 ≤ ((a+b)/2)^2 - d^2 := by
    linarith only [ea,eb,ed,hf']
  linarith only [mul_le_mul_of_nonneg_right (add_le_add hk hl) hn,hi',hu.1]

lemma opposite {s u d : ℝ} (hd : 0 ≤ d) (he : d^2 = s^2 + (1-u)^2) :
    s ≤ d ∧ 11*s/25 + 22*(1-u)/25 ≤ d := by
  constructor
  · apply le_of_sq_le_sq _ hd
    linarith only [he,sq_nonneg (1-u)]
  apply le_of_sq_le_sq _ hd
  linarith only [he,sq_nonneg (2*s-(1-u)),sq_nonneg s,sq_nonneg (1-u)]

lemma point_bound (a : Fin 2) (p : Plane) (hp : Inside p) {t : ℝ}
    (ht : t = 0 ∨ t = 1) :
    180 * ‖xy a (1/2) t - p‖ + 6 ≤
      85 * ‖xy a 0 t-p‖ + 85 * ‖xy a 1 t-p‖ +
      5 * ‖xy a 0 (1-t)-p‖ + 5 * ‖xy a 1 (1-t)-p‖ := by
  let s := p a
  let v := p (1-a)
  let u := |t-v|
  have hv : 0 ≤ v ∧ v ≤ 1 := hp _
  have hu : 0 ≤ u ∧ u ≤ 1 := by
    refine ⟨abs_nonneg _,abs_le.mpr ?_⟩
    rcases ht with rfl|rfl <;> constructor <;> linarith
  have en (z w : ℝ) : ‖xy a z w - p‖^2 = (z-s)^2 + (w-v)^2 := by
    exact (congrArg (fun r : Plane => ‖xy a z w-r‖^2) (coords a p).symm).trans (xy_norm ..)
  have eu : u^2 = (t-v)^2 := sq_abs _
  obtain ⟨h₁,h₂,h₃⟩ := avg_bound (norm_nonneg (xy a 0 t - p)) (norm_nonneg (xy a 1 t - p))
    (hp a) hu
    (by rw [en,eu,zero_sub,neg_sq]) (by rw [en,eu]) (by rw [en,eu])
  have he : (1-t-v)^2 = (1-u)^2 := by
    rcases ht with h|h
    · rw [show u = v by simp [u,h,abs_of_nonneg hv.1],h];ring
    rw [show u = 1-v by simp [u,h,abs_of_nonneg (sub_nonneg.mpr hv.2)],h];ring
  have h₄ := opposite (s := s) (u := u) (norm_nonneg (xy a 0 (1-t) - p))
    (by rw [en,he,zero_sub,neg_sq])
  have h₅ := opposite (s := 1-s) (u := u) (norm_nonneg (xy a 1 (1-t) - p))
    (by rw [en,he])
  rcases le_total u (4/5) with h|h
  · linarith only [h₃ h,h₂,h₄.2,h₅.2,hu.1]
  linarith only [h,h₁,h₂,h₄.1,h₅.1]

variable {V : Type*} [Fintype V] [DecidableEq V]

def pay (x : V → Plane) (i : V) (p : Plane) := ∑ j ∈ univ.erase i, ‖p-x j‖

lemma pay_bound (x : V → Plane) (i : V) (p q : Plane) :
    pay x i p ≤ pay x i q + ((univ.erase i).card:ℝ) * ‖p-q‖ := by
  unfold pay
  have ht := sum_le_sum (s := univ.erase i) (fun j _ =>
    norm_sub_le_norm_sub_add_norm_sub p q (x j))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,add_comm] at ht
  exact ht

lemma pay_vertical (x : V → Plane) (i : V) (a : Fin 2) (s : ℝ) {u : ℝ}
    (hu : 0 ≤ u ∧ u ≤ 1) :
    pay x i (xy a s u) ≤ (1-u) * pay x i (xy a s 0) + u * pay x i (xy a s 1) := by
  unfold pay
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have he : xy a s u - x j = (1-u) • (xy a s 0-x j) + u • (xy a s 1-x j) := by
    ext k
    fin_cases a <;> fin_cases k <;> norm_num [xy] <;> ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hu.2),
    Real.norm_of_nonneg hu.1]

lemma midline_bound (x : V → Plane) (hx : ∀ j, Inside (x j)) (i : V) (a : Fin 2)
    {L : ℝ} (hL : ∀ p, Corner p → pay x i p ≤ L) :
    pay x i (x i) + ((univ.erase i).card:ℝ)/30 ≤
      L + ((univ.erase i).card:ℝ) * |x i a - 1/2| := by
  have hend (t : ℝ) (ht : t = 0 ∨ t = 1) :
      pay x i (xy a (1/2) t) ≤ L - ((univ.erase i).card:ℝ)/30 := by
    have hh := sum_le_sum (s := univ.erase i) (fun j _ => point_bound a (x j) (hx j) ht)
    simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at hh
    have h0 := hL _ (xy_corner a (.inl rfl) ht)
    have h1 := hL _ (xy_corner a (.inr rfl) ht)
    have h2 := hL _ (xy_corner a (.inl rfl) (t := 1-t) (by rcases ht with rfl|rfl <;> simp))
    have h3 := hL _ (xy_corner a (.inr rfl) (t := 1-t) (by rcases ht with rfl|rfl <;> simp))
    unfold pay at *
    linarith only [hh,h0,h1,h2,h3]
  let v := x i (1-a)
  have hv : 0 ≤ v ∧ v ≤ 1 := hx i _
  have hmid : pay x i (xy a (1/2) v) ≤ L - ((univ.erase i).card:ℝ)/30 := by
    apply (pay_vertical x i a _ hv).trans
    linarith only [mul_le_mul_of_nonneg_left (hend 0 (.inl rfl)) (sub_nonneg.mpr hv.2),
      mul_le_mul_of_nonneg_left (hend 1 (.inr rfl)) hv.1]
  have he : ‖x i - xy a (1/2) v‖ = |x i a - 1/2| := by
    have he' := xy_norm a (x i a) v (1/2) v
    rw [show xy a (x i a) v = x i from coords a _,sub_self,zero_pow (by decide : 2 ≠ 0),
      add_zero,← sq_abs (x i a - 1/2)] at he'
    exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp he'
  have hh := pay_bound x i (x i) (xy a (1/2) v)
  rw [he] at hh
  linarith only [hh,hmid]

end Separation.Square.JumpCorner
