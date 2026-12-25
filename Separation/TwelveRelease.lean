import Separation.TwelveMiddle
import Separation.TwelveCost

/-!
# Comparing the two square-root releases at the fifth transition

The numerical inputs are bounds on partial derivatives of the *contact*
equation and directional weights before multiplication by the opening
factor. We derive the scalar inverse slopes, the two opening speeds, the
coefficients of loss and the strict score comparison.
-/

noncomputable section
namespace Separation.Square.Twelve.Release

open Real Geometry Filter Topology Distance Middle

/-- The extra contact between U₁ and U₂, with b₂ free. -/
def gVI (z : ℝ × ℝ) : ℝ :=
  let X := bridge z.1 z.1 z.2
  ‖X 4 - X 7‖ - z.1

/-- The same extra contact, now with b₀ free. -/
def gE (z : ℝ × ℝ) : ℝ :=
  let X := bridge z.1 z.2 (phi z.1 (phi z.1 z.2))
  ‖X 4 - X 7‖ - z.1

def dt (G : ℝ × ℝ → ℝ) (s a : ℝ) : ℝ := fderiv ℝ G (s,a) (1,0)
def dx (G : ℝ × ℝ → ℝ) (s a : ℝ) : ℝ := fderiv ℝ G (s,a) (0,1)

/-- Two local scalar roots, not their derivative values. -/
structure Input (s : ℝ) (x y : ℝ → ℝ) : Prop where
  window : 0.373619027965296 < s ∧ s < 0.373619027965297
  feasible : rowV s ∈ levelAt N B s
  startC : x s = q s
  startE : y s = s
  smoothC : DifferentiableAt ℝ x s
  smoothE : DifferentiableAt ℝ y s
  contactC : ∀ᶠ t in 𝓝 s, gVI (t,x t) = 0
  contactE : ∀ᶠ t in 𝓝 s, gE (t,y t) = 0
  tC : -17.22153838331645 < dt gVI s (q s) ∧ dt gVI s (q s) < -17.22153838331643
  xC : -1.56878202928565 < dx gVI s (q s) ∧ dx gVI s (q s) < -1.56878202928563
  tE : -30.19672395637931 < dt gE s s ∧ dt gE s s < -30.19672395637929
  xE : -2.80387112528162 < dx gE s s ∧ dx gE s s < -2.80387112528160
  weightC : 5.21187919959567 < coeff (rowV s) (velVI x s) ∧
    coeff (rowV s) (velVI x s) < 5.21187919959569
  weightE : 6.58818019029279 < coeff (rowV s) (velE s) ∧
    coeff (rowV s) (velE s) < 6.58818019029281

variable {s : ℝ} {x y : ℝ → ℝ}

/-- Differentiate g(t,x(t)) = 0. The strict partial bound also ensures
that the total derivative exists, since Lean sets fderiv to zero otherwise. -/
theorem implicit_slope {G : ℝ × ℝ → ℝ} {a : ℝ}
    (eq : ∀ᶠ t in 𝓝 s, G (t,x t) = 0)
    (hx : DifferentiableAt ℝ x s) (ha : x s = a) (hn : dx G s a < 0) :
    deriv x s = -dt G s a / dx G s a := by
  subst a
  let L := fderiv ℝ G (s,x s)
  have hd : DifferentiableAt ℝ G (s,x s) := by
    by_contra h
    unfold dx at hn
    rw [fderiv_zero_of_not_differentiableAt h] at hn
    exact (lt_irrefl 0) hn
  have hp : HasDerivAt (fun t => (t,x t)) (1,deriv x s) s :=
    (hasDerivAt_id' s).prodMk hx.hasDerivAt
  have hc := hd.hasFDerivAt.comp_hasDerivAt_of_eq s hp rfl
  have he : L (1,deriv x s) = 0 :=
    hc.unique ((hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq eq)
  have hv : ((1,deriv x s) : ℝ × ℝ) = (1,0) + deriv x s • (0,1) := by
    ext <;> simp
  rw [hv,map_add,map_smul,smul_eq_mul] at he
  apply (eq_div_iff hn.ne).mpr
  change deriv x s * L (0,1) = -L (1,0)
  linarith

theorem slopeC (H : Input s x y) :
    -10.977648941555 < deriv x s ∧ deriv x s < -10.977648941553 := by
  have hn : dx gVI s (q s) < 0 := by linarith [H.xC.2]
  rw [implicit_slope H.contactC H.smoothC H.startC hn,
    lt_div_iff_of_neg hn,div_lt_iff_of_neg hn]
  constructor <;> linarith only [H.tC.1,H.tC.2,H.xC.1,H.xC.2]

theorem slopeE (H : Input s x y) :
    -10.769654740587 < deriv y s ∧ deriv y s < -10.769654740584 := by
  have hn : dx gE s s < 0 := by linarith [H.xE.2]
  rw [implicit_slope H.contactE H.smoothE H.startE hn,
    lt_div_iff_of_neg hn,div_lt_iff_of_neg hn]
  constructor <;> linarith only [H.tE.1,H.tE.2,H.xE.1,H.xE.2]

private lemma step {s x a b c d l h : ℝ}
    (hs : a < s ∧ s < b) (hx : c < x ∧ x < d)
    (ha : 0 < a) (hd : d < 1) (hl : 0 < l) (hh : 0 < h)
    (hl' : l^2 < 4*a^2-(1-c)^2) (hh' : 4*b^2-(1-d)^2 < h^2) :
    l < phi s x ∧ phi s x < h := by
  have ha' := sq_lt_sq₀ ha.le (ha.trans hs.1).le |>.mpr hs.1
  have hb' := sq_lt_sq₀ (ha.trans hs.1).le ((ha.trans hs.1).trans hs.2).le |>.mpr hs.2
  have hc' : (1-x)^2 < (1-c)^2 := by
    apply (sq_lt_sq₀ (by linarith [hx.2]) (by linarith [hx.1,hx.2])).mpr
    linarith [hx.1]
  have hd' : (1-d)^2 < (1-x)^2 := by
    apply (sq_lt_sq₀ (by linarith) (by linarith [hx.2])).mpr
    linarith [hx.2]
  unfold phi
  exact ⟨(Real.lt_sqrt hl.le).mpr (by linarith), (Real.sqrt_lt' hh).mpr (by linarith)⟩

private lemma prod {a b c d v w : ℝ}
    (hv : a < v ∧ v < b) (hw : c < w ∧ w < d) (ha : 0 < a) (hc : 0 < c) :
    a*c < v*w ∧ v*w < b*d := by
  have vp := ha.trans hv.1
  have wp := hc.trans hw.1
  exact ⟨mul_lt_mul_of_pos_left hw.1 ha |>.trans (mul_lt_mul_of_pos_right hv.1 wp),
    mul_lt_mul_of_pos_left hw.2 vp |>.trans (mul_lt_mul_of_pos_right hv.2 (wp.trans hw.2))⟩

theorem openingC (H : Input s x y) :
    4.788170977014 < cVI x s ∧ cVI x s < 4.788170977021 := by
  have hp : 0.40744519889647 < p s ∧ p s < 0.40744519889649 := by
    apply step H.window H.window <;> norm_num
  have hq : 0.45524006844749 < q s ∧ q s < 0.45524006844755 := by
    apply step H.window hp <;> norm_num
  have hpp : 0 < p s := by linarith [hp.1]
  have dr : 5.2052572705235 < (3*s+1)/p s ∧ (3*s+1)/p s < 5.2052572705240 := by
    rw [lt_div_iff₀ hpp,div_lt_iff₀ hpp]
    constructor <;> linarith only [hp.1,hp.2,H.window.1,H.window.2]
  have ht : 0.59255480110351 < 1-p s ∧ 1-p s < 0.59255480110353 := by
    constructor <;> linarith only [hp.1,hp.2]
  have dn : 10.977648941553 < -deriv x s ∧ -deriv x s < 10.977648941555 := by
    constructor <;> linarith only [(slopeC H).1,(slopeC H).2]
  obtain ⟨l₁,u₁⟩ := prod hq dn (by norm_num) (by norm_num)
  obtain ⟨l₂,u₂⟩ := prod ht dr (by norm_num) (by norm_num)
  unfold cVI
  rw [H.startC]
  constructor <;> linarith only [l₁,u₁,l₂,u₂,H.window.1,H.window.2]

theorem openingE (H : Input s x y) :
    8.794733927326 < cE y s ∧ cE y s < 8.794733927334 := by
  have dn : 10.769654740584 < -deriv y s ∧ -deriv y s < 10.769654740587 := by
    constructor <;> linarith only [(slopeE H).1,(slopeE H).2]
  obtain ⟨l,u⟩ := prod H.window dn (by norm_num) (by norm_num)
  unfold cE
  rw [H.startE]
  constructor <;> linarith only [l,u,H.window.1,H.window.2]


theorem dataC (H : Input s x y) :
    RootData s (fVI x) (cVI x s) (YVI x) (velVI x) :=
  rootVI (by constructor <;> linarith [H.window.1,H.window.2]) H.startC
    H.smoothC (by linarith [(slopeC H).2])

theorem dataE (H : Input s x y) :
    RootData s (fE y) (cE y s) (YE y) velE :=
  rootE (by constructor <;> linarith [H.window.1,H.window.2]) H.startE
    H.smoothE (by linarith [(slopeE H).2])

theorem common_base (H : Input s x y) : rowVI x s = rowV s ∧ rowE y s = rowV s := by
  constructor
  · unfold rowVI lifted
    rw [(dataC H).1,Real.sqrt_zero]
    simp [YVI,affine,baseVI,H.startC,rowV]
  · unfold rowE lifted
    rw [(dataE H).1,Real.sqrt_zero]
    simp [YE,affine,baseE,H.startE,rowV,q,p]

def firstC (x : ℝ → ℝ) (s : ℝ) : ℝ := coeff (rowVI x s) (√(cVI x s) • velVI x s)
def firstE (y : ℝ → ℝ) (s : ℝ) : ℝ := coeff (rowE y s) (√(cE y s) • velE s)

private lemma scaling (X v : Sites) (a : ℝ) :
    coeff X (a • v) = a * coeff X v := by
  simp only [coeff,map_smul,smul_eq_mul]
  ring

theorem coeffC (H : Input s x y) :
    11.4045765877 < firstC x s ∧ firstC x s < 11.4045765879 := by
  have h : 2.18818897196 < √(cVI x s) ∧ √(cVI x s) < 2.18818897197 := by
    rw [Real.lt_sqrt (by norm_num),Real.sqrt_lt' (by norm_num)]
    constructor <;> linarith only [(openingC H).1,(openingC H).2]
  obtain ⟨l,u⟩ := prod h H.weightC (by norm_num) (by norm_num)
  rw [firstC,(common_base H).1,scaling]
  constructor <;> linarith only [l,u]

theorem coeffE (H : Input s x y) :
    19.5378522640 < firstE y s ∧ firstE y s < 19.5378522642 := by
  have h : 2.96559166564 < √(cE y s) ∧ √(cE y s) < 2.96559166565 := by
    rw [Real.lt_sqrt (by norm_num),Real.sqrt_lt' (by norm_num)]
    constructor <;> linarith only [(openingE H).1,(openingE H).2]
  obtain ⟨l,u⟩ := prod h H.weightE (by norm_num) (by norm_num)
  rw [firstE,(common_base H).2,scaling]
  constructor <;> linarith only [l,u]

theorem coeff_lt (H : Input s x y) : firstC x s < firstE y s := by
  linarith only [(coeffC H).2,(coeffE H).1]

private lemma distinct (H : Input s x y) :
    ∀ e ∈ edges, rowV s e.1 ≠ rowV s e.2 := by
  intro e he eq
  have hp : 0 < s := by linarith only [H.window.1]
  have h := H.feasible.1 e.1 e.2 ((zero_eligible (Fin 12) (by simp)).list.proper e he)
  rw [eq,sub_self,norm_zero] at h
  nlinarith

/-- Comparing the two actual scores uses a common base tuple and a
strict separation of limits. No winning hypothesis is used. -/
theorem eventually_wins (H : Input s x y) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, score edges (rowE y (s+h)) < score edges (rowVI x (s+h)) := by
  have b := common_base H
  have hc : Scale s (rowVI x) 1 (√(cVI x s) • velVI x s) := root_scale (dataC H)
  have he : Scale s (rowE y) 1 (√(cE y s) • velE s) := root_scale (dataE H)
  have lc := score_limit hc (by rw [b.1]; exact distinct H)
  have le := score_limit he (by rw [b.2]; exact distinct H)
  have lt : -gradient edges (rowVI x s) (√(cVI x s) • velVI x s) <
      -gradient edges (rowE y s) (√(cE y s) • velE s) := by
    have h := coeff_lt H
    unfold firstC firstE coeff at h
    linarith only [h]
  obtain ⟨a,h₁,h₂⟩ := exists_between lt
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ^ exponent 1 :=
    (positive_root 1).eventually self_mem_nhdsWithin
  filter_upwards [lc.eventually_lt_const h₁,le.eventually_const_lt h₂,hp] with h hl hr hpos
  have ht := (div_lt_div_iff_of_pos_right hpos).mp (hl.trans hr)
  rw [b.1,b.2] at ht
  exact (sub_lt_sub_iff_left _).mp ht

structure Comparison (s : ℝ) (x y : ℝ → ℝ) : Prop where
  common : rowVI x s = rowV s ∧ rowE y s = rowV s
  boundC : 11.4045765877 < firstC x s ∧ firstC x s < 11.4045765879
  boundE : 19.5378522640 < firstE y s ∧ firstE y s < 19.5378522642
  smaller : firstC x s < firstE y s
  higher : ∀ᶠ h : ℝ in 𝓝[>] 0, score edges (rowE y (s+h)) < score edges (rowVI x (s+h))

theorem release_comparison (H : Input s x y) : Comparison s x y :=
  ⟨common_base H, coeffC H, coeffE H, coeff_lt H, eventually_wins H⟩

end Separation.Square.Twelve.Release
