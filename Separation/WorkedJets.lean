import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Three reduced coefficient problems

These are the ordinary-spacing jet programs of the worked examples after
the geometric row eliminations in the article. Each minimum includes an
explicit feasible witness. The reduction from the configurations to the
scalar programs is in the paper.
-/

noncomputable section
namespace Separation.WorkedJets
open Real

/-- Five sites. The corner speeds are u,w and the midpoint speeds are m,a. -/
def fiveCosts : Set ℝ :=
  {c | ∃ u m w a : ℝ, 0 ≤ u ∧ 0 ≤ m ∧ 0 ≤ w ∧
    1 ≤ a + (m-u)^2 ∧ 1 ≤ -a + (m-w)^2 ∧
    c = (4 / √5) * m + (1 + 1 / √2) * (u+w)}

private lemma five_weight : (4 / √5) * (3 / 4) ≤ 1 + 1 / √2 := by
  have hp : (0 : ℝ) < √2 := by positivity
  have hq : (0 : ℝ) < √5 := by positivity
  have h : (3 : ℝ) / √5 ≤ 3 / 2 := by
    rw [div_le_iff₀ hq]
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  have g : (1 : ℝ) / 2 ≤ 1 / √2 := by
    rw [le_div_iff₀ hp]
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [show (4 : ℝ) / √5 * (3 / 4) = 3 / √5 by ring]
  linarith

theorem five_min : IsLeast fiveCosts (4 / √5) := by
  refine ⟨⟨0,1,0,0,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by ring⟩,?_⟩
  rintro _ ⟨u,m,w,a,hu,hm,hw,h₁,h₂,rfl⟩
  have h : 1 ≤ (m+3/4*(u+w))^2 := by
    nlinarith [sq_nonneg u, sq_nonneg w, mul_nonneg hm hu, mul_nonneg hm hw,
      mul_nonneg hu hw]
  have hl : 1 ≤ m+3/4*(u+w) := by
    have hx : 0 ≤ m+3/4*(u+w) := by positivity
    by_contra! hh
    nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < 1 + (m+3/4*(u+w)) by linarith)]
  linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ (4 : ℝ)/√5 by positivity),
    mul_le_mul_of_nonneg_right five_weight (add_nonneg hu hw)]

/-- The trapezoid has two successive quadratic transfers. -/
def trapezoidCosts : Set ℝ :=
  {c | ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ y ≤ x^2 / 2 ∧ 1 ≤ y^2 / 2 ∧ c = x / √2}

theorem trapezoid_min : IsLeast trapezoidCosts (√(√2)) := by
  have hp : (0 : ℝ) < √2 := by positivity
  have h₂ := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h₄ := sq_sqrt hp.le
  refine ⟨⟨√(√2)*√2,√2,by positivity,hp.le,?_,?_,?_⟩,?_⟩
  · rw [mul_pow,h₄,h₂]
    linarith
  · linarith
  · rw [eq_div_iff hp.ne']
  rintro _ ⟨x,y,hx,hy,h₁,h₂',rfl⟩
  have hy' : √2 ≤ y := by nlinarith
  rw [le_div_iff₀ hp]
  have ht : (√(√2)*√2)^2 ≤ x^2 := by
    rw [mul_pow,h₄,h₂]
    linarith
  nlinarith [show 0 ≤ √(√2)*√2 by positivity]

/-- Six sites, row VI on the right of the second jump. -/
def spacing : ℝ := 2 - √2
def offset : ℝ := √(spacing^2 / (1 + spacing^2) - 1/4)
def q : ℝ := spacing/2 + offset
def r : ℝ := 1/2 - spacing * offset

def common : ℝ := 1 + 1/√2 + (1-spacing) / √(1+(1-spacing)^2)
def wY : ℝ := common + (1-r) / √(q^2+(1-r)^2)
def wK : ℝ := common + (1-q) / √((1-q)^2+r^2)

private lemma spacing_bounds : 585/1000 < spacing ∧ spacing < 586/1000 := by
  unfold spacing
  have hs := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hp : (0 : ℝ) < √2 := by positivity
  constructor <;> nlinarith

private lemma coordinate_bounds :
    36/100 < q ∧ q < 37/100 ∧ 45/100 < r ∧ r < 46/100 := by
  obtain ⟨hs,ht⟩ := spacing_bounds
  have hd : 0 < 1 + spacing^2 := by positivity
  have hl : (69/1000:ℝ)^2 + 1/4 < spacing^2/(1+spacing^2) := by
    rw [lt_div_iff₀ hd]
    nlinarith
  have hu : spacing^2/(1+spacing^2) < (77/1000:ℝ)^2 + 1/4 := by
    rw [div_lt_iff₀ hd]
    nlinarith
  have hsq : offset^2 = spacing^2/(1+spacing^2) - 1/4 :=
    sq_sqrt (by linarith)
  have hp : 0 ≤ offset := sqrt_nonneg _
  have hz : 69/1000 < offset := by nlinarith
  have hz' : offset < 77/1000 := by nlinarith
  unfold q r
  refine ⟨by linarith,by linarith,?_,?_⟩
  · nlinarith [mul_pos (sub_pos.mpr ht) (sub_pos.mpr hz')]
  · nlinarith [mul_pos (sub_pos.mpr hs) (sub_pos.mpr hz)]

/-- The nontrivial distance tests at the six-site right limit. The first
three equalities are TR, OQ and TQ. The strict tests are YQ, KQ and RQ.
The last two inequalities open OQ and TQ with velocity (1,-3/5) at Q. -/
theorem six_geometry :
    2*(1-spacing)^2 = spacing^2 ∧
    q^2 + r^2 = spacing^2 ∧ (q-spacing)^2 + (r-1)^2 = spacing^2 ∧
    spacing^2 < q^2 + (1-r)^2 ∧ spacing^2 < (1-q)^2 + r^2 ∧
    spacing^2 < (1-q)^2 + (spacing-r)^2 ∧
    0 < q - 3*r/5 ∧ 0 < (q-spacing) - 3*(r-1)/5 := by
  obtain ⟨hs,ht⟩ := spacing_bounds
  obtain ⟨hq,hq',hr,hr'⟩ := coordinate_bounds
  have hd : 0 < 1 + spacing^2 := by positivity
  have hz : 1/4 < spacing^2/(1+spacing^2) := by
    rw [lt_div_iff₀ hd]
    nlinarith
  have hprod : (offset^2+1/4)*(1+spacing^2) = spacing^2 := by
    rw [show offset^2 = spacing^2/(1+spacing^2) - 1/4 from sq_sqrt (by linarith),
      sub_add_cancel,div_mul_cancel₀ _ hd.ne']
  have h₁ : q^2 + r^2 = spacing^2 := by
    unfold q r
    linarith only [hprod]
  have h₂ : (q-spacing)^2 + (r-1)^2 = spacing^2 := by
    unfold q r
    linarith only [hprod]
  refine ⟨?_,h₁,h₂,?_,?_,?_,by linarith,by linarith⟩
  · unfold spacing
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  · linarith
  · linarith
  · nlinarith [sq_nonneg (spacing-r)]

/-- Project the three level-one rows onto the two transverse velocities.
The reverse implication gives a feasible lift, including on the boundary. -/
theorem six_projection (y p : ℝ) :
    (∃ a b : ℝ, 1 ≤ a + y^2/(2*spacing) ∧
      1 ≤ b + p^2/(2*spacing) ∧ √2 ≤ -a-b) ↔ 4 ≤ y^2+p^2 := by
  have hd : 0 < 2*spacing := by linarith [spacing_bounds.1]
  have he : 4 / (2*spacing) = 2 + √2 := by
    rw [div_eq_iff hd.ne']
    unfold spacing
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [← div_le_div_iff_of_pos_right hd, he, add_div]
  constructor
  · rintro ⟨a,b,h₁,h₂,h₃⟩
    linarith
  · intro h
    exact ⟨1-y^2/(2*spacing),1-p^2/(2*spacing),by linarith,by linarith,by linarith⟩

theorem six_weights : 0 < wK ∧ wK < wY := by
  obtain ⟨hq,hq',hr,hr'⟩ := coordinate_bounds
  have hu : 0 < 1-q := by linarith
  have hv : 0 < 1-r := by linarith
  have hs : 0 < 1-spacing := by linarith [spacing_bounds.2]
  have hl : 0 < (1-q)^2+r^2 := by positivity
  have ht : 0 < q^2+(1-r)^2 := by positivity
  constructor
  · unfold wK common
    positivity
  have hw : q * (1-q) < r * (1-r) := by
    nlinarith [mul_pos (show 0 < r-q by linarith) (show 0 < 1-q-r by linarith)]
  have hx : (q * (1-q))^2 < (r * (1-r))^2 := by
    have hq0 : 0 < q := by linarith
    nlinarith [mul_pos hq0 hu]
  unfold wK wY
  apply add_lt_add_left
  rw [div_lt_div_iff₀ (sqrt_pos.mpr hl) (sqrt_pos.mpr ht)]
  have ht' : ((1-q) * √(q^2+(1-r)^2))^2 < ((1-r) * √((1-q)^2+r^2))^2 := by
    rw [mul_pow,mul_pow,sq_sqrt hl.le,sq_sqrt ht.le]
    linarith only [hx]
  nlinarith only [ht',show 0 ≤ (1-q)*√(q^2+(1-r)^2) by positivity,
    show 0 ≤ (1-r)*√((1-q)^2+r^2) by positivity]

def sixCosts : Set ℝ :=
  {c | ∃ y p a b : ℝ, 0 ≤ y ∧ 0 ≤ p ∧
    1 ≤ a + y^2/(2*spacing) ∧ 1 ≤ b + p^2/(2*spacing) ∧
    √2 ≤ -a-b ∧ c = wY*y + wK*p}

theorem six_min : IsLeast sixCosts (2*wK) := by
  have hd : 0 < 2*spacing := by linarith [spacing_bounds.1]
  have he : 4 / (2*spacing) = 2 + √2 := by
    rw [div_eq_iff hd.ne']
    unfold spacing
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  refine ⟨⟨0,2,1,-1-√2,by norm_num,by norm_num,by norm_num,?_,by linarith,by ring⟩,?_⟩
  · rw [show (2:ℝ)^2 = 4 by norm_num,he]
    linarith
  rintro _ ⟨y,p,a,b,hy,hp,h₁,h₂,h₃,rfl⟩
  have h' := (six_projection y p).mp ⟨a,b,h₁,h₂,h₃⟩
  have hv : 2 ≤ y+p := by nlinarith [mul_nonneg hy hp]
  linarith only [mul_le_mul_of_nonneg_left hv six_weights.1.le,
    mul_le_mul_of_nonneg_right six_weights.2.le hy]

end Separation.WorkedJets
