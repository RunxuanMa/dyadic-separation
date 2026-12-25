import Separation.TwelveWeight

/-! # Certified leading loss at the second transition

The half turn reduces the gradient to one incident sum. Square the
nonzero signed projections separately. All comparisons reduce to
polynomials of degree at most five in the square root of three.
-/
noncomputable section
namespace Separation.Square.Twelve.Second
open Finset Real Middle
open Readout (pt)
open scoped RealInnerProductSpace

private def r := Real.sqrt 3
private def t := (r-1)/2
private def c := (3+r)/2
private def X : Sites := board t t t t (1-t/2) ((1-t)/2)
private def v : Plane := pt (-r/2) (1/2)
private def V : Sites := ![0,0,0,0,v,0,0,0,0,0,-v,0]

private lemma r2 : r^2 = 3 := Real.sq_sqrt (by norm_num)
private lemma r3 : r^3 = 3*r := by rw [pow_succ,r2]
private lemma rl : 1.7320508075688772 < r :=
  (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
private lemma ru : r < 1.7320508075688773 :=
  (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

private lemma st : s₂ = t := by
  change 1/(1+r) = (r-1)/2
  apply (div_eq_iff (by linarith [rl] : 1+r ≠ 0)).mpr
  linarith [r2]

private lemma pt_eq : p t = t := by
  unfold p phi
  have h : 4*t^2-(1-t)^2 = t^2 := by unfold t; linarith [r2]
  rw [h, Real.sqrt_sq (by unfold t; linarith [rl])]

private lemma chart_X : rowIII s₂ = X := by
  simp only [rowIII,lifted,YIII,affine,rootIII.1,Real.sqrt_zero,zero_smul,add_zero]
  simp only [baseIII,st,pt_eq,X]

private lemma chart_V : velIII s₂ = V := by
  have ht : 0 < t := by unfold t; linarith [rl]
  have hd : diagonal t (1-t) = 2*t := by
    unfold diagonal
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    unfold t
    linarith [r2]
  have e : -(1-t)/(2*t) = -r/2 := by
    apply (div_eq_iff (by positivity : 2*t ≠ 0)).mpr
    unfold t
    linarith [r2]
  have f : t/(2*t) = (1:ℝ)/2 := by field_simp
  have g : (1-t)/(2*t) = r/2 := by rw [neg_div] at e; linarith
  have k : pt (r/2) (-(1/2)) = -v := by
    ext j
    fin_cases j <;> simp [v,pt]
    ring
  have k' : -t/(2*t) = -(1/2) := by rw [neg_div,f]
  simp only [velIII,st,pt_eq,hd,e,f,g,k',k,V]
  rfl

private lemma chart_c : 1+1/(2*s₂) = c := by
  rw [st]
  have h : 0 < t := by unfold t; linarith [rl]
  rw [← eq_sub_iff_add_eq',div_eq_iff (by positivity : 2*t ≠ 0)]
  unfold c t
  linarith [r2]

private lemma pull_coordinates (p q w : Plane) :
    pull p q w = ((q 0-p 0)*w 0+(q 1-p 1)*w 1) /
      Real.sqrt ((q 0-p 0)^2+(q 1-p 1)^2) := by
  rw [pull,← Real.sqrt_sq (norm_nonneg (q-p)),norm_eq]
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two,mul_comm]

private def turn (p : Plane) : Plane := pt (1-p 0) (1-p 1)
private def shift : Fin 12 → Fin 12 := ![6,7,8,9,10,11,0,1,2,3,4,5]

private lemma turn_X (i : Fin 12) : X (i+6) = turn (X i) := by
  rw [show i+6 = shift i by fin_cases i <;> rfl]
  have a : 1-(1-t)/2 = (1+t)/2 := by ring
  have b : 1-(1+t)/2 = (1-t)/2 := by ring
  fin_cases i <;> norm_num [X,board,shift,turn,pt,a,b] <;> rfl

private def term (j : Fin 12) : ℝ := pull (X 4) (X j) (√c • v)

private lemma twice : coeff X (√c • V) = 2 * ∑ j, term j := by
  rw [coeff_by_site]
  let g (i : Fin 12) := ∑ j, pull (X i) (X j) (√c • V i)
  change ∑ i, g i = _
  have hs : ∑ i, g i = ∑ i ∈ ({4,10} : Finset (Fin 12)), g i := by
    symm
    apply sum_subset (subset_univ _)
    intro i _ hi
    have h : V i = 0 := by
      fin_cases i <;> first | rfl | exact False.elim (hi (by decide))
    simp [g,h,pull]
  have hg : g 4 = g 10 := by
    apply Fintype.sum_equiv (Equiv.addRight 6)
    intro j
    change pull (X 4) (X j) (√c • v) = pull (X (4+6)) (X (j+6)) (√c • -v)
    rw [turn_X,turn_X,pull_coordinates,pull_coordinates]
    simp [turn,pt]
    ring_nf
  rw [hs,sum_insert (by decide),sum_singleton,← hg,two_mul]
  rfl

private def numerator (x y : ℝ) := (x-(1-t/2))*(-r/2)+(y-(1-t)/2)*(1/2)
private def rad (x y : ℝ) := (x-(1-t/2))^2+(y-(1-t)/2)^2
private def ratio (x y : ℝ) := √c * numerator x y / √(rad x y)

private lemma read_term (j : Fin 12) : term j = ratio (X j 0) (X j 1) := by
  unfold term
  rw [pull_coordinates]
  change (((X j 0)-(1-t/2))*(√c*(-r/2))+((X j 1)-(1-t)/2)*(√c*(1/2))) / _ = _
  unfold ratio numerator rad
  congr 1
  ring

private lemma enclose {x y sign l u : ℝ} (h1 : 0 < sign*numerator x y)
    (h2 : 0 < rad x y) (hl : 0 < l) (hu : 0 < u)
    (lo : l^2*rad x y < c*(sign*numerator x y)^2)
    (hi : c*(sign*numerator x y)^2 < u^2*rad x y) :
    l < sign*ratio x y ∧ sign*ratio x y < u := by
  have hc : 0 < c := by unfold c; linarith [rl]
  unfold ratio
  rw [← mul_div_assoc, mul_left_comm sign]
  rw [lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor
  · apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    rwa [mul_pow,mul_pow,Real.sq_sqrt h2.le,Real.sq_sqrt hc.le]
  · apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    rwa [mul_pow,mul_pow u,Real.sq_sqrt h2.le,Real.sq_sqrt hc.le]

private lemma r4 : r^4 = 9 := by rw [pow_succ,r3,mul_assoc,← sq,r2]; norm_num
private lemma r5 : r^5 = 9*r := by rw [pow_succ,r4]

set_option maxHeartbeats 600000 in
private lemma bound0 : 0.96370906710 < 1 * term 0 ∧ 1 * term 0 < 0.96370906712 := by
  rw [read_term]
  change _ < 1 * ratio 0 0 ∧ 1 * ratio 0 0 < _
  apply enclose <;> dsimp only [numerator,rad,t,c] <;> linarith only [r2,r3,r4,r5,rl,ru]

set_option maxHeartbeats 600000 in
private lemma bound1 : 1.08766387357 < 1 * term 1 ∧ 1 * term 1 < 1.08766387359 := by
  rw [read_term]
  change _ < 1 * ratio ((1-t)/2) (t/2) ∧ 1 * ratio ((1-t)/2) (t/2) < _
  apply enclose <;> dsimp only [numerator,rad,t,c] <;> linarith only [r2,r3,r4,r5,rl,ru]

private lemma bound2 : term 2 = 0 := by
  rw [read_term]
  have e : numerator (X 2 0) (X 2 1) = 0 := by
    change numerator (1-t) 0 = 0
    unfold numerator t
    linarith [r2]
  simp [ratio,e]

set_option maxHeartbeats 600000 in
private lemma bound3 : 1.33211075096 < (-1) * term 3 ∧ (-1) * term 3 < 1.33211075098 := by
  rw [read_term]
  change _ < (-1) * ratio 1 0 ∧ (-1) * ratio 1 0 < _
  apply enclose <;> dsimp only [numerator,rad,t,c] <;> linarith only [r2,r3,r4,r5,rl,ru]

private lemma bound4 : term 4 = 0 := by
  rw [read_term]
  have e : numerator (X 4 0) (X 4 1) = 0 := by
    change numerator (1-t/2) ((1-t)/2) = 0
    unfold numerator t
    linarith [r2]
  simp [ratio,e]

private lemma bound5 : term 5 = 0 := by
  rw [read_term]
  have e : numerator (X 5 0) (X 5 1) = 0 := by
    change numerator 1 (1-t) = 0
    unfold numerator t
    linarith [r2]
  simp [ratio,e]

set_option maxHeartbeats 600000 in
private lemma bound6 : 0.39811260850 < 1 * term 6 ∧ 1 * term 6 < 0.39811260852 := by
  rw [read_term]
  change _ < 1 * ratio 1 1 ∧ 1 * ratio 1 1 < _
  apply enclose <;> dsimp only [numerator,rad,t,c] <;> linarith only [r2,r3,r4,r5,rl,ru]

set_option maxHeartbeats 600000 in
private lemma bound7 : 1.08766387357 < 1 * term 7 ∧ 1 * term 7 < 1.08766387359 := by
  rw [read_term]
  change _ < 1 * ratio ((1+t)/2) (1-t/2) ∧ 1 * ratio ((1+t)/2) (1-t/2) < _
  apply enclose <;> dsimp only [numerator,rad,t,c] <;> linarith only [r2,r3,r4,r5,rl,ru]

set_option maxHeartbeats 600000 in
private lemma bound8 : 1.37579806767 < 1 * term 8 ∧ 1 * term 8 < 1.37579806769 := by
  rw [read_term]
  change _ < 1 * ratio t 1 ∧ 1 * ratio t 1 < _
  apply enclose <;> dsimp only [numerator,rad,t,c] <;> linarith only [r2,r3,r4,r5,rl,ru]

set_option maxHeartbeats 600000 in
private lemma bound9 : 1.51530237144 < 1 * term 9 ∧ 1 * term 9 < 1.51530237146 := by
  rw [read_term]
  change _ < 1 * ratio 0 1 ∧ 1 * ratio 0 1 < _
  apply enclose <;> dsimp only [numerator,rad,t,c] <;> linarith only [r2,r3,r4,r5,rl,ru]

set_option maxHeartbeats 600000 in
private lemma bound10 : 1.53818900131 < 1 * term 10 ∧ 1 * term 10 < 1.53818900133 := by
  rw [read_term]
  change _ < 1 * ratio (t/2) ((1+t)/2) ∧ 1 * ratio (t/2) ((1+t)/2) < _
  apply enclose <;> dsimp only [numerator,rad,t,c] <;> linarith only [r2,r3,r4,r5,rl,ru]

set_option maxHeartbeats 600000 in
private lemma bound11 : 1.37579806767 < 1 * term 11 ∧ 1 * term 11 < 1.37579806769 := by
  rw [read_term]
  change _ < 1 * ratio 0 t ∧ 1 * ratio 0 t < _
  apply enclose <;> dsimp only [numerator,rad,t,c] <;> linarith only [r2,r3,r4,r5,rl,ru]

private lemma total : 16.02025235 < 2 * ∑ j, term j ∧ 2 * ∑ j, term j < 16.02025237 := by
  have he : ∑ j, term j =
      term 0 + (term 1 + (term 2 + (term 3 + (term 4 + (term 5 + (term 6 +
      (term 7 + (term 8 + (term 9 + (term 10 + term 11)))))))))) := by
    simp [Fin.sum_univ_succ]
  rw [he]
  constructor <;> linarith [bound0,bound1,bound2,bound3,bound4,bound5,bound6,
    bound7,bound8,bound9,bound10,bound11]

end Separation.Square.Twelve.Second
namespace Separation.Square.Twelve
open Middle Second Real

theorem coeff_rowIII_bounds :
    16.02025235 < coeff (rowIII s₂) (√(1+1/(2*s₂)) • velIII s₂) ∧
    coeff (rowIII s₂) (√(1+1/(2*s₂)) • velIII s₂) < 16.02025237 := by
  rw [chart_X,chart_c,chart_V,twice]
  exact total

end Separation.Square.Twelve
