import Separation.TwelveKinks
import Separation.TwelveSecond
import Separation.TwelveSeventh
import Separation.TwelveRelease

/-!
# The eleven transitions in the square with twelve sites

The global hypothesis is the closed-row theorem from Paper I. Scalar
implicit functions and numerical enclosures are kept separate from it.
The depth here is the selected depth in the squared-separation fibre.
-/
noncomputable section
namespace Separation.Square.Twelve
open Geometry Filter Topology Real Event

/-- Local scalar data from the coordinate and interval proofs. The auxiliary
function y is the second, losing release at the fifth cut. -/
structure Starts (d : Data) (y : ℝ → ℝ) : Prop where
  iv : 0.37288 < d.s3 ∧ d.s3 < 0.37290
  v : 0.373408 < d.s4 ∧ d.s4 < 0.373409
  vi : Release.Input d.s5 d.x6 y
  vii : 0.373619132118757 < d.s6 ∧ d.s6 < 0.373619132118758
  viii : Tail.StartVIIIScalar d.s7 d.x8
  ix : Tail.StartIX d.s8 d.x9
  ten : Tail.StartX d.s9
  xi : Tail.StartXI d.s10 d.x11
  last : Tail.StartXII Tail.s₁₁ d.x12

variable {d : Data} {y : ℝ → ℝ} {t : ℝ}

theorem Starts.ordered (S : Starts d y) : StrictMono d.cut := by
  have h : 1.73205 < √3 ∧ √3 < 1.73206 := by
    constructor <;> nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3),sqrt_nonneg 3]
  have h₂ : 1/3 < Middle.s₂ ∧ Middle.s₂ < 0.37 := by
    unfold Middle.s₂
    rw [lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
    constructor <;> linarith only [h.1,h.2]
  have h₁₁ : 0.38743 < Tail.s₁₁ ∧ Tail.s₁₁ < 0.388 := by
    have hp : 0 ≤ 80-24*√3 := by linarith only [h.2]
    unfold Tail.s₁₁
    constructor <;> nlinarith only [h.1,h.2,sq_sqrt hp,sqrt_nonneg (80-24*√3)]
  have ht : 0.388 < terminal := by
    unfold terminal
    nlinarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 34),sqrt_nonneg 34]
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · exact (by norm_num : (0:ℝ) < 1/3)
  · exact h₂.1
  · exact h₂.2.trans (by linarith only [S.iv.1] : (0.37:ℝ) < d.s3)
  · change d.s3 < d.s4
    linarith only [S.iv.2,S.v.1]
  · change d.s4 < d.s5
    linarith only [S.v.2,S.vi.window.1]
  · change d.s5 < d.s6
    linarith only [S.vi.window.2,S.vii.1]
  · change d.s6 < d.s7
    linarith only [S.vii.2,S.viii.1]
  · change d.s7 < d.s8
    linarith only [S.viii.2.1,S.ix.1]
  · change d.s8 < d.s9
    linarith only [S.ix.2.1,S.ten.1]
  · change d.s9 < d.s10
    linarith only [S.ten.2,S.xi.1]
  · change d.s10 < Tail.s₁₁
    linarith only [S.xi.2.1,h₁₁.1]
  · exact h₁₁.2.trans ht

set_option maxHeartbeats 1200000 in
/-- The actual winning configuration, exponent, normalized feasible jet,
positive minimum and value limit at each cut. No order or jet optimality
assumptions occur in Starts or Atlas. -/
theorem classify (S : Starts d y) (H : Atlas d) (i : Fin 11) :
    Solved (d.atCut i) (d.incoming i) (index i) (d.speed i) := by
  have hs := (cut_interior S.ordered i).1
  have ho := H.incoming_wins S.ordered i
  fin_cases i
  · exact solve_root hs Middle.rootII ho
  · exact solve_root hs Middle.rootIII ho
  · exact solve_regular hs (Middle.smoothIV S.iv) ho
  · exact solve_regular hs (Middle.smoothV S.v) ho
  · exact solve_root hs (Release.dataC S.vi) ho
  · have h : 0.373619 < d.s6 ∧ d.s6 < 0.373620 := by
      constructor <;> linarith only [S.vii.1,S.vii.2]
    exact solve_regular hs (Middle.smoothVII h) ho
  · exact solve_root hs (Tail.rowVIII_data S.viii.startVIII) ho
  · exact solve_regular hs (Tail.rowIX_smooth S.ix) ho
  · exact solve_regular hs (Tail.rowX_smooth S.ten) ho
  · exact solve_regular hs (Tail.rowXI_smooth S.xi) ho
  · exact solve_regular hs (Tail.rowXII_smooth S.last) ho

theorem no_jump (S : Starts d y) (H : Atlas d) (ht : 0 < t) (hu : t < terminal) :
    jump edges N B t = 0 := by
  by_cases he : ∃ i, t = d.atCut i
  · obtain ⟨i,rfl⟩ := he
    exact (classify S H i).noJump
  · obtain ⟨_,_,hr⟩ := H.interior ht hu (not_exists.mp he)
    exact hr.noJump

theorem root_cut (d : Data) :
    (∃ i, t = d.atCut i ∧ event i = root) ↔
    t = 1/3 ∨ t = Middle.s₂ ∨ t = d.s5 ∨ t = d.s7 := by
  constructor
  · rintro ⟨i,rfl,hr⟩
    have h : ∀ j, event j = root → j = 0 ∨ j = 1 ∨ j = 4 ∨ j = 6 := by decide
    rcases h i hr with rfl|rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0,rfl,rfl⟩
    · exact ⟨1,rfl,rfl⟩
    · exact ⟨4,rfl,rfl⟩
    · exact ⟨6,rfl,rfl⟩

/-- Sharp bound and complete equality set, excluding zero and the packing endpoint. -/
theorem depth_le_one (S : Starts d y) (H : Atlas d) (ht : 0 < t) (hu : t < terminal) :
    bestDepth edges N B (t^2) ≤ 1 ∧
    (bestDepth edges N B (t^2) = 1 ↔
      t = 1/3 ∨ t = Middle.s₂ ∨ t = d.s5 ∨ t = d.s7) := by
  rw [← root_cut d]
  by_cases he : ∃ i, t = d.atCut i
  · obtain ⟨i,rfl⟩ := he
    rw [(classify S H i).depth,index]
    constructor
    · split <;> decide
    · constructor
      · intro he
        exact ⟨i,rfl,by split at he <;> first | assumption | contradiction⟩
      · rintro ⟨j,e,hj⟩
        have hij : i = j := Fin.succ_injective _ (Fin.castSucc_injective _
          (S.ordered.injective (show d.cut i.succ.castSucc = d.cut j.succ.castSucc from e)))
        exact if_pos (hij.symm ▸ hj)
  · obtain ⟨_,_,hr⟩ := H.interior ht hu (not_exists.mp he)
    rw [hr.depth]
    exact ⟨Nat.zero_le _,iff_of_false (by decide) (fun ⟨i,e,_⟩ => he ⟨i,e⟩)⟩

/-- The four root losses preclude a finite derivative. -/
theorem root_singular {i : Fin 11} (he : event i = root)
    (hr : Solved (d.atCut i) (d.incoming i) (index i) (d.speed i)) :
    ¬ DifferentiableAt ℝ (value 12) (d.atCut i) := by
  intro hd
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have lim := (ht.sqrt.mul hd.hasDerivAt.tendsto_slope_zero_right).neg
  rw [Real.sqrt_zero,zero_mul,neg_zero] at lim
  have hz : Tendsto (fun h => (value 12 (d.atCut i) - value 12 (d.atCut i+h)) /
      h ^ exponent (index i)) (𝓝[>] 0) (𝓝 0) := by
    refine lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hp
    have p : 0 < h := hp
    have eq : √h * h⁻¹ = (√h)⁻¹ := by
      have lt := Real.sqrt_pos_of_pos p
      field_simp
      exact Real.sq_sqrt p.le
    rw [show exponent (index i) = 1/2 by norm_num [index,he,exponent],← Real.sqrt_eq_rpow,
      smul_eq_mul,← mul_assoc,eq,div_eq_inv_mul,← mul_neg,neg_sub]
  exact hr.positive.ne' (tendsto_nhds_unique hr.limit hz)

/-- The five switches have two orbits and the two remaining finite kinks
have one. The limits of the signed slopes are ordered in opposite ways. -/
theorem transition (S : Starts d y) (H : Atlas d) (J : Joins d) (b : Kinks.Bounds d)
    (i : Fin 11) :
    (orbits (d.atCut i)).ncard = multiplicity i ∧
    Solved (d.atCut i) (d.incoming i) (index i) (d.speed i) ∧
    (event i ≠ root → Kinks.Result d i) ∧
    ¬ DifferentiableAt ℝ (value 12) (d.atCut i) := by
  have sol := classify S H i
  have reg := fun he => Kinks.at_cut H S.ordered b (i := i) he sol
  refine ⟨H.orbit_count J S.ordered i, sol, reg, ?_⟩
  by_cases he : event i = root
  · exact root_singular he sol
  · exact (reg he).nondiff

/-- Enclosures in ordinary-spacing units. Only the last two projections
use interval inputs. The first two are evaluated from the site lists. -/
theorem root_bounds (S : Starts d y) (hs : Tail.Seventh d.s7)
    (hw : 13.270289737340 < coeff (Tail.rowVIII d.x8 d.s7) (Tail.velocity d.s7) ∧
      coeff (Tail.rowVIII d.x8 d.s7) (Tail.velocity d.s7) < 13.270289737342) :
    (25.94108495 < d.a 0 ∧ d.a 0 < 25.94108496) ∧
    (16.02025235 < d.a 1 ∧ d.a 1 < 16.02025237) ∧
    (11.4045765877 < d.a 4 ∧ d.a 4 < 11.4045765879) ∧
    (37.91721265 < d.a 6 ∧ d.a 6 < 37.91721267) := by
  have eq : d.a 0 = firstCoefficient := by
    change coeff (Middle.rowII (1/3)) (√(1:ℝ) • Middle.velII (1/3)) = _
    rw [Real.sqrt_one,one_smul,coeff_rowII]
  rw [eq]
  exact ⟨first_bounds,coeff_rowIII_bounds,Release.coeffC S.vi,Tail.seventh_bounds S.viii hs hw⟩

/-- Every interior point on an open row has the derivative of that row. -/
theorem open_derivative (H : Atlas d) (ht : 0 < t) (hu : t < terminal)
    {r : Fin 12} (h : t ∈ Set.Ioo (d.lo r) (d.hi r)) :
    HasDerivAt (value 12) (-coeff (d.row r t) (deriv (d.row r) t)) t := by
  have hd := (H.smooth r).differentiableAt (Ioo_mem_nhds h.1 h.2)
  have ho := H.wins (r := r) ht hu h.1.le h.2
  apply (Kinks.branch_derivative hd ht ho.1.1).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds h.1 h.2,Ioo_mem_nhds ht hu] with u hr hb
  have hw := H.wins (r := r) hb.1 hb.2 hr.1.le hr.2
  rw [value,hw.1.2]

/-- The eleven cuts exhaust the singularities of the value in the open interval. -/
theorem singular_iff (S : Starts d y) (H : Atlas d) (J : Joins d) (b : Kinks.Bounds d)
    (ht : 0 < t) (hu : t < terminal) :
    ¬ DifferentiableAt ℝ (value 12) t ↔ ∃ i, t = d.atCut i := by
  constructor
  · intro hn
    by_contra he
    obtain ⟨_,hr,_⟩ := H.interior ht hu (not_exists.mp he)
    exact hn (open_derivative H ht hu hr).differentiableAt
  · rintro ⟨i,rfl⟩
    exact (transition S H J b i).2.2.2

end Separation.Square.Twelve
