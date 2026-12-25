import Separation.SquareDepth

/-!
# Twelve boundary sites at the first transition

The input to the finite minimization is the side constraint obtained
by summing the three second-order contact rows. We compute its minimum,
its full equality set and the dependence of the mixed quadratic terms on
the four side choices. The global localization is in the square paper.
-/

noncomputable section
namespace Separation.Square.Twelve

open Real Finset

/-- Eleven stationary neighbours of the bottom mark, in units of one third. -/
def neighbours : Fin 11 → ℝ × ℝ :=
  ![(0,0), (2,0), (3,0), (3,1), (3,2), (3,3), (2,3), (1,3),
    (0,3), (0,2), (0,1)]

/-- Sum of distances from the moving point (1/3,u) to the other eleven sites. -/
def inwardStar (u : ℝ) : ℝ :=
  ∑ j, Real.sqrt ((1-(neighbours j).1)^2 + ((neighbours j).2-3*u)^2) / 3

def projection (p : ℝ × ℝ) : ℝ := p.2 / Real.sqrt ((1-p.1)^2 + p.2^2)

def weight : ℝ := 1 + Real.sqrt 2 + 6 / Real.sqrt 10 +
  3 / Real.sqrt 13 + 3 / Real.sqrt 5

def firstCoefficient : ℝ := 4 * weight

private lemma sqrt_eight : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).mpr
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

set_option maxHeartbeats 800000 in
theorem projection_sum : ∑ j, projection (neighbours j) = weight := by
  have h : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    apply (div_eq_iff (by positivity : Real.sqrt 2 ≠ 0)).mpr
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hs : Real.sqrt 9 = 3 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num [Fin.sum_univ_succ, neighbours, projection, weight, sqrt_eight, hs]
  rw [one_div] at h
  rw [show 2 / (2 * Real.sqrt 2) = (Real.sqrt 2)⁻¹ by ring, h]
  ring

private lemma star_term (p : ℝ × ℝ) (hp : (1-p.1)^2 + p.2^2 ≠ 0) :
    HasDerivAt (fun u : ℝ => Real.sqrt ((1-p.1)^2 + (p.2-3*u)^2) / 3)
      (-projection p) 0 := by
  have h := ((((hasDerivAt_id' (0:ℝ)).const_mul 3).const_sub p.2).pow 2).const_add
    ((1-p.1)^2)
  have g := (h.sqrt (by simpa using hp)).div_const 3
  convert g using 1
  simp [projection]
  ring

/-- The weight is an actual directional loss, with each incident pair counted once. -/
theorem inward_derivative : HasDerivAt inwardStar (-weight) 0 := by
  rw [← projection_sum, ← Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro j _
  apply star_term
  fin_cases j <;> norm_num [neighbours]

private lemma radical_ratio {a b l u : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hl : 0 ≤ l) (hu : 0 ≤ u)
    (h1 : l^2*b < a^2) (h2 : a^2 < u^2*b) :
    l < a / Real.sqrt b ∧ a / Real.sqrt b < u := by
  rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor
  · apply (sq_lt_sq₀ (by positivity) ha.le).mp
    rwa [mul_pow, Real.sq_sqrt hb.le]
  · apply (sq_lt_sq₀ ha.le (by positivity)).mp
    rwa [mul_pow, Real.sq_sqrt hb.le]

theorem first_bounds : 25.94108495 < firstCoefficient ∧
    firstCoefficient < 25.94108496 := by
  have h : (1.41421356237 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.41421356238 := by
    rw [Real.lt_sqrt (by norm_num), Real.sqrt_lt' (by norm_num)]
    norm_num
  have t : 1.89736659610 < 6 / Real.sqrt 10 ∧ 6 / Real.sqrt 10 < 1.89736659611 := by
    apply radical_ratio <;> norm_num
  have r : 0.83205029433 < 3 / Real.sqrt 13 ∧ 3 / Real.sqrt 13 < 0.83205029434 := by
    apply radical_ratio <;> norm_num
  have f : 1.34164078649 < 3 / Real.sqrt 5 ∧ 3 / Real.sqrt 5 < 1.34164078650 := by
    apply radical_ratio <;> norm_num
  unfold firstCoefficient weight
  constructor <;> linarith

/-- Nonnegative inward velocities at the two marks of one side.
The right hand side comes from adding three contacts at spacing 1/3. -/
def SideJet (p : ℝ × ℝ) : Prop :=
  0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 2 ≤ p.1^2 + (p.1-p.2)^2 + p.2^2

/-- The second-order tangential motions at the two corners and two marks.
The signs at the two endpoints come from their walls. -/
def ContactRows (p : ℝ × ℝ) (a b c d : ℝ) : Prop :=
  0 ≤ a ∧ d ≤ 0 ∧ 1 ≤ b-a + 3/2*p.1^2 ∧
    1 ≤ c-b + 3/2*(p.1-p.2)^2 ∧ 1 ≤ d-c + 3/2*p.2^2

/-- Eliminating the tangential variables loses no side constraint, even
when both endpoints are subsequently fixed. -/
theorem contact_reduction {p : ℝ × ℝ} (hx : 0 ≤ p.1) (hy : 0 ≤ p.2) :
    (∃ a b c d, ContactRows p a b c d) ↔ SideJet p := by
  constructor
  · rintro ⟨a,b,c,d,ha,hd,h1,h2,h3⟩
    exact ⟨hx,hy,by linarith⟩
  · rintro ⟨_,_,hs⟩
    refine ⟨0,1-3/2*p.1^2,3/2*p.2^2-1,0,le_rfl,le_rfl,?_,?_,?_⟩ <;> linarith

def pick (b : Bool) : ℝ × ℝ := if b then (0,1) else (1,0)

theorem side_cost {p : ℝ × ℝ} (hp : SideJet p) :
    1 ≤ p.1+p.2 ∧ (p.1+p.2 = 1 ↔ ∃ b, p = pick b) := by
  obtain ⟨x,y⟩ := p
  change 0 ≤ x ∧ 0 ≤ y ∧ 2 ≤ x^2+(x-y)^2+y^2 at hp
  obtain ⟨hx,hy,h⟩ := hp
  have hxy := mul_nonneg hx hy
  change 1 ≤ x+y ∧ (x+y = 1 ↔ ∃ b, (x,y) = pick b)
  constructor
  · nlinarith
  constructor
  · intro hs
    have he : x*y = 0 := by nlinarith [congrArg (fun r : ℝ => r^2) hs]
    rcases mul_eq_zero.mp he with h0 | h0
    · exact ⟨true,Prod.ext h0 (show y = 1 by linarith)⟩
    · exact ⟨false,Prod.ext (show x = 1 by linarith) h0⟩
  · rintro ⟨b,hb⟩
    cases b <;> simp [pick] at hb <;> linarith

abbrev Word := Fin 4 → Bool
abbrev Speeds := Fin 4 → ℝ × ℝ

def Admissible (v : Speeds) : Prop := ∀ i, SideJet (v i)
def choice (w : Word) : Speeds := fun i => pick (w i)
def leadingLoss (v : Speeds) : ℝ := weight * ∑ i, ((v i).1 + (v i).2)

theorem choice_admissible (w : Word) : Admissible (choice w) := by
  intro i
  unfold choice SideJet
  cases w i <;> norm_num [pick]

theorem four_side_minimum {v : Speeds} (hv : Admissible v) :
    firstCoefficient ≤ leadingLoss v ∧
      (leadingLoss v = firstCoefficient ↔ ∃ w : Word, v = choice w) := by
  have h (j : Fin 4) (_ : j ∈ univ) : (1:ℝ) ≤ (v j).1 + (v j).2 := (side_cost (hv j)).1
  have w : 0 < weight := by unfold weight; positivity
  have c : ∑ _ : Fin 4, (1:ℝ) = 4 := by simp
  unfold leadingLoss firstCoefficient
  rw [mul_comm 4, ← c]
  constructor
  · exact mul_le_mul_of_nonneg_left (sum_le_sum h) w.le
  rw [mul_right_inj' w.ne', eq_comm, Finset.sum_eq_sum_iff_of_le h]
  constructor
  · intro he
    have e (i : Fin 4) : ∃ b, v i = pick b :=
      (side_cost (hv i)).2.mp (he i (mem_univ i)).symm
    choose b hb using e
    exact ⟨b,funext hb⟩
  · rintro ⟨b,rfl⟩ i _
    exact ((side_cost (choice_admissible b i)).2.mpr ⟨b i,rfl⟩).symm

theorem number_of_minimizers :
    Fintype.card Word = 16 ∧ Function.Injective choice := by
  constructor
  · simp [Word]
  intro v w h
  funext i
  have he : pick (v i) = pick (w i) := congrFun h i
  cases hv : v i <;> cases hw : w i <;> simp [hv, hw, pick] at he ⊢

/-! ## The quadratic score on the sixteen minimizers -/

/-- Tangential gradient and diagonal normal Hessian for a bottom site.
Both inputs to the geometry use units of one third. In score units the
diagonal Hessian has an extra factor of three. -/
def singleTerm (p : ℝ × ℝ) : ℝ :=
  let x := 1 - p.1
  let r := x^2 + p.2^2
  x / Real.sqrt r / 2 + 3*x^2 / (2*r*Real.sqrt r)

/-- On the two marks the tangential motions at order h are -1/2 and -1.
By reflection the tangential gradients are opposite, giving the factor
1/2 in the first summand of singleTerm. One mark moves normally. -/
def commonTerm : ℝ := 4 * ∑ j, singleTerm (neighbours j)

set_option maxHeartbeats 800000 in
private lemma common_sum : commonTerm =
    13 + 9 / (2*Real.sqrt 2) + 4 / Real.sqrt 5 +
    6 / (5*Real.sqrt 10) - 28 / (13*Real.sqrt 13) := by
  have hs : Real.sqrt 9 = 3 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have hf : Real.sqrt 4 = 2 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num [commonTerm, Fin.sum_univ_succ, neighbours, singleTerm, sqrt_eight, hs, hf]
  ring

def planarDot (x y : ℝ × ℝ) : ℝ := x.1*y.1 + x.2*y.2

/-- Mixed contribution of two moving marks separated by z/3 with
velocities v and w, from the Euclidean distance Hessian. -/
def mixedTerm (z v w : ℝ × ℝ) : ℝ :=
  let r := planarDot z z
  3*(planarDot z v * planarDot z w - r * planarDot v w) / (r * Real.sqrt r)

def position (a : Bool) : ℝ := if a then 2 else 1

def adjacent (a b : Bool) : ℝ :=
  mixedTerm (3-position a,position b) (0,1) (-1,0)
def opposite (a b : Bool) : ℝ :=
  mixedTerm (3-position a-position b,3) (0,1) (0,-1)

def around (f : Bool → Bool → ℝ) (w : Word) : ℝ :=
  f (w 0) (w 1) + f (w 1) (w 2) + f (w 2) (w 3) + f (w 3) (w 0)
def across (f : Bool → Bool → ℝ) (w : Word) : ℝ :=
  f (w 0) (w 2) + f (w 1) (w 3)
def different (a b : Bool) : ℝ := if a = b then 0 else 1

def secondCoefficient (w : Word) : ℝ :=
  commonTerm + around adjacent w + across opposite w

def adjacentPenalty : ℝ := 9 / (8*Real.sqrt 2) - 6 / (5*Real.sqrt 5)
def oppositePenalty : ℝ := 3 / (10*Real.sqrt 10)

/-- An oriented transition has an extra term that telescopes around
the cycle. Keeping this term distinguishes the 01 and 10 cases. -/
private def offset (a : Bool) : ℝ := if a then 3 / (8*Real.sqrt 2) else 0

private lemma adjacent_formula (a b : Bool) :
    adjacent a b = -6 / (5*Real.sqrt 5) - different a b * adjacentPenalty -
      offset a + offset b := by
  cases a <;> cases b <;>
    norm_num [adjacent, mixedTerm, planarDot, position, different, offset, adjacentPenalty,
      sqrt_eight] <;> ring

private lemma opposite_formula (a b : Bool) :
    opposite a b = oppositePenalty - different a b * oppositePenalty := by
  cases a <;> cases b <;>
    norm_num [opposite, mixedTerm, planarDot, position, different, oppositePenalty]

/-- The order-h difference is determined by two counts of unequal bits. -/
theorem second_order_penalty (w : Word) :
    secondCoefficient (fun _ => false) - secondCoefficient w =
      around different w * adjacentPenalty + across different w * oppositePenalty := by
  unfold secondCoefficient around across
  simp only [adjacent_formula, opposite_formula, show different false false = 0 by
    simp [different]]
  ring

private lemma inv_sqrt (x : ℝ) (hx : 0 < x) :
    (Real.sqrt x)⁻¹ = Real.sqrt x / x := by
  apply (inv_eq_iff_eq_inv).mpr
  field_simp
  nlinarith [Real.sq_sqrt hx.le]

theorem second_coefficient_exact :
    secondCoefficient (fun _ => false) =
      13 + 9*Real.sqrt 2/4 - 4*Real.sqrt 5/25 +
        9*Real.sqrt 10/50 - 28*Real.sqrt 13/169 := by
  unfold secondCoefficient around across
  simp only [common_sum, adjacent_formula, opposite_formula,
    show different false false = 0 by simp [different], zero_mul, sub_zero,
    sub_add_cancel, oppositePenalty]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_sqrt 2 (by norm_num), inv_sqrt 5 (by norm_num),
    inv_sqrt 10 (by norm_num), inv_sqrt 13 (by norm_num)]
  ring

theorem penalties_positive : 0 < adjacentPenalty ∧ 0 < oppositePenalty := by
  unfold adjacentPenalty oppositePenalty
  refine ⟨?_,by positivity⟩
  rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
  apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
  norm_num [mul_pow, Real.sq_sqrt]

theorem second_bounds : 15.79605017 < secondCoefficient (fun _ => false) ∧
    secondCoefficient (fun _ => false) < 15.79605018 := by
  have h : (1.41421356237 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.41421356238 := by
    rw [Real.lt_sqrt (by norm_num), Real.sqrt_lt' (by norm_num)]
    norm_num
  have f : (2.23606797749 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 2.23606797750 := by
    rw [Real.lt_sqrt (by norm_num), Real.sqrt_lt' (by norm_num)]
    norm_num
  have t : (3.16227766016 : ℝ) < Real.sqrt 10 ∧ Real.sqrt 10 < 3.16227766017 := by
    rw [Real.lt_sqrt (by norm_num), Real.sqrt_lt' (by norm_num)]
    norm_num
  have r : (3.60555127546 : ℝ) < Real.sqrt 13 ∧ Real.sqrt 13 < 3.60555127547 := by
    rw [Real.lt_sqrt (by norm_num), Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [second_coefficient_exact]
  constructor <;> linarith

def ConstantWord (w : Word) : Prop := ∃ b, w = fun _ => b

private lemma nonnegative (a b : Bool) : 0 ≤ different a b := by
  unfold different
  split <;> norm_num

private lemma no_changes (w : Word) (h : around different w = 0) : ConstantWord w := by
  have h0 := nonnegative (w 0) (w 1)
  have h1 := nonnegative (w 1) (w 2)
  have h2 := nonnegative (w 2) (w 3)
  have h3 := nonnegative (w 3) (w 0)
  unfold around at h
  have vanish (a b : Bool) (e : different a b = 0) : a = b := by
    by_contra hn
    simp [different, hn] at e
  have e0 : w 0 = w 1 := vanish _ _ (by linarith)
  have e1 : w 1 = w 2 := vanish _ _ (by linarith)
  have e2 : w 2 = w 3 := vanish _ _ (by linarith)
  refine ⟨w 0,?_⟩
  funext i
  fin_cases i <;> simp [e0,e1,e2]

theorem second_order_maximum (w : Word) :
    secondCoefficient w ≤ secondCoefficient (fun _ => false) ∧
    (secondCoefficient w = secondCoefficient (fun _ => false) ↔ ConstantWord w) := by
  have ha : 0 ≤ around different w :=
    add_nonneg (add_nonneg (add_nonneg (nonnegative _ _) (nonnegative _ _))
      (nonnegative _ _)) (nonnegative _ _)
  have ho : 0 ≤ across different w := add_nonneg (nonnegative _ _) (nonnegative _ _)
  obtain ⟨hpa,hpo⟩ := penalties_positive
  have ho' := mul_nonneg ho hpo.le
  constructor
  · rw [← sub_nonneg, second_order_penalty]
    exact add_nonneg (mul_nonneg ha hpa.le) ho'
  rw [eq_comm, ← sub_eq_zero, second_order_penalty]
  constructor
  · intro he
    apply no_changes
    by_contra hne
    linarith [mul_pos (lt_of_le_of_ne ha (Ne.symm hne)) hpa]
  · rintro ⟨b,rfl⟩
    simp [around,across,different]

theorem only_constant_words (w : Word) :
    (∀ u, secondCoefficient u ≤ secondCoefficient w) ↔ ConstantWord w := by
  constructor
  · intro h
    exact (second_order_maximum w).2.mp (le_antisymm (second_order_maximum w).1 (h _))
  · intro h u
    rw [(second_order_maximum w).2.mpr h]
    exact (second_order_maximum u).1

open Filter Topology

/-- Transfer from the reduced calculation. If the scores have the given
expansions, all nonconstant words lose strictly on one common right interval. -/
theorem eventually_strict (score : Word → ℝ → ℝ) (base : ℝ)
    (expansion : ∀ w, Tendsto (fun h =>
      (score w h - base + firstCoefficient * Real.sqrt h) / h)
        (𝓝[>] 0) (𝓝 (secondCoefficient w))) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ w, ¬ ConstantWord w →
      score w h < score (fun _ => false) h := by
  rw [eventually_all]
  intro w
  by_cases he : ConstantWord w
  · exact Eventually.of_forall fun _ hn => False.elim (hn he)
  obtain ⟨hle,hiff⟩ := second_order_maximum w
  have hg := sub_pos.mpr (lt_of_le_of_ne hle (mt hiff.mp he))
  have hh := ((expansion fun _ => false).sub (expansion w)).eventually_const_lt hg
  filter_upwards [hh,eventually_mem_nhdsWithin] with h hp hm _
  rw [← sub_div, div_pos_iff_of_pos_right (show 0 < h from hm)] at hp
  linarith

end Separation.Square.Twelve
