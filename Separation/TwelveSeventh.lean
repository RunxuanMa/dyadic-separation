import Separation.TwelveSlope
import Separation.TwelveCost

/-!
# Certified coefficient at the seventh transition

The input intervals enclose the crossing and the projection sum for the
two moving corners. All intermediate intervals are deductions from the
scalar equation, including the slope of its implicit root.
-/

noncomputable section
namespace Separation.Square.Twelve.Tail
open Real

variable {s : ℝ} {u : ℝ → ℝ}

def Seventh (s : ℝ) : Prop :=
  0.38206939566005489458 < s ∧ s < 0.38206939566005489459

private theorem coords (h : StartVIIIScalar s u) (hs : Seventh s) :
    (0.2247609066431640992 < u s ∧ u s < 0.2247609066431640993) ∧
    (0.3089653021699725527 < y s (u s) ∧ y s (u s) < 0.3089653021699725528) := by
  obtain ⟨hl,hh⟩ := hs
  have hu := h.2.2.1
  have hp : 0 < s^2-((1-s)/2)^2 := by nlinarith
  constructor
  · rw [hu, lt_sqrt (by norm_num), sqrt_lt' (by norm_num)]
    constructor <;> nlinarith
  · have hy : s^2-(u s)^2 = ((1-s)/2)^2 := by rw [hu,sq_sqrt hp.le]; ring
    unfold y
    rw [hy,sqrt_sq (by linarith)]
    constructor <;> linarith

set_option maxHeartbeats 900000 in
theorem StartVIIIScalar.slope_bounds (h : StartVIIIScalar s u) (hs : Seventh s) :
    -4.95621293652627 < deriv u s ∧ deriv u s < -4.95621293652625 := by
  obtain ⟨ha,hy⟩ := coords h hs
  obtain ⟨hl,hh⟩ := hs
  have hr : (1.7320508075688772935 : ℝ) < √3 ∧ √3 < 1.7320508075688772936 := by
    rw [lt_sqrt (by norm_num), sqrt_lt' (by norm_num)]
    norm_num
  have hp : 0.379952253888713627 < p s (u s) ∧ p s (u s) < 0.379952253888713628 := by
    unfold p
    constructor <;> nlinarith only [ha.1,ha.2,hy.1,hy.2,hr.1,hr.2]
  have hb : 0.170525932824958173 < b (u s)-p s (u s) ∧
      b (u s)-p s (u s) < 0.170525932824958175 := by
    unfold b
    constructor <;> linarith only [ha.1,ha.2,hp.1,hp.2]
  have hk : 0.762719978727694580 < kVIII s (u s) ∧
      kVIII s (u s) < 0.762719978727694589 := by
    unfold kVIII
    rw [mul_sub,mul_one,← mul_assoc,← sq,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    constructor <;> linarith only [hb.1,hb.2,hp.1,hp.2,hr.1,hr.2]
  have hf : 0.080332007691232862 < √3*u s-y s (u s) ∧
      √3*u s-y s (u s) < 0.080332007691232864 := by
    constructor <;> nlinarith only [ha.1,ha.2,hy.1,hy.2,hr.1,hr.2]
  have hd : 0.14947555825490843 < denomVIII s (u s) ∧
      denomVIII s (u s) < 0.14947555825490846 := by
    unfold denomVIII
    constructor <;> nlinarith only [hy.1,hy.2,hb.1,hb.2,hk.1,hk.2,hf.1,hf.2]
  have hv : 1.93900035944416541 < 2*y s (u s)+√3*kVIII s (u s) ∧
      2*y s (u s)+√3*kVIII s (u s) < 1.93900035944416544 := by
    constructor <;> nlinarith only [hy.1,hy.2,hr.1,hr.2,hk.1,hk.2]
  have hd' : 0 < denomVIII s (u s) := by linarith only [hd.1]
  rw [h.slope,slopeVIII,lt_div_iff₀ hd',div_lt_iff₀ hd']
  constructor <;> nlinarith only [hl,hh,hd.1,hd.2,hv.1,hv.2]


theorem StartVIIIScalar.root_bounds (h : StartVIIIScalar s u) (hs : Seventh s) :
    2.857301039372 < √(cVIII s u) ∧ √(cVIII s u) < 2.857301039373 := by
  obtain ⟨ha,hy⟩ := coords h hs
  obtain ⟨hd₁,hd₂⟩ := h.slope_bounds hs
  obtain ⟨hl,hh⟩ := hs
  have ht : 1.49603230879027 < s-u s*deriv u s ∧
      s-u s*deriv u s < 1.49603230879028 := by
    constructor <;> nlinarith only [hl,hh,ha.1,ha.2,hd₁,hd₂]
  have hy' : 0 < y s (u s) := by linarith only [hy.1]
  have hv : 7.400030438278 < 4*s*(s-u s*deriv u s)/y s (u s) ∧
      4*s*(s-u s*deriv u s)/y s (u s) < 7.400030438279 := by
    rw [lt_div_iff₀ hy',div_lt_iff₀ hy']
    constructor <;> nlinarith only [hl,hh,ht.1,ht.2,hy.1,hy.2]
  rw [lt_sqrt (by norm_num),sqrt_lt' (by norm_num)]
  unfold cVIII
  constructor <;> linarith only [hl,hh,hv.1,hv.2]

theorem seventh_bounds (h : StartVIIIScalar s u) (hs : Seventh s)
    (hw : 13.270289737340 < coeff (rowVIII u s) (velocity s) ∧
      coeff (rowVIII u s) (velocity s) < 13.270289737342) :
    37.91721265 < coeff (rowVIII u s) (√(cVIII s u) • velocity s) ∧
    coeff (rowVIII u s) (√(cVIII s u) • velocity s) < 37.91721267 := by
  have eq : coeff (rowVIII u s) (√(cVIII s u) • velocity s) =
      √(cVIII s u) * coeff (rowVIII u s) (velocity s) := by
    simp only [coeff,map_smul,smul_eq_mul]
    ring
  have hr := h.root_bounds hs
  rw [eq]
  constructor <;> nlinarith only [hw.1,hw.2,hr.1,hr.2]

end Separation.Square.Twelve.Tail

