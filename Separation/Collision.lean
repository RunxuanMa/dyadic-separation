import Separation.LeftPlateau

/-! # First variation with coincident labels -/
noncomputable section
namespace Separation.Geometry
open scoped RealInnerProductSpace
open Deletion Filter Topology Set Distance Contact
variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E]
  {T : Finset (V × V)} {n : F → E} {b : F → ℝ} {s : ℝ} {x : V → E}
  {K : Set (V → E)} {d : ℝ → ℝ} {k : ℕ}

open Finset
open scoped Classical
def splitPairs (T : Finset (V × V)) (x : V → E) := T.filter fun e => x e.1 ≠ x e.2
def tiedPairs (T : Finset (V × V)) (x : V → E) := T.filter fun e => x e.1 = x e.2
def zeroCost (T : Finset (V × V)) (x v : V → E) :=
  -gradient (splitPairs T x) x v - score (tiedPairs T x) v

def WallDir (n : F → E) (b : F → ℝ) (x v : V → E) :=
  ∀ i j, ⟪n j,x i⟫ = b j → 0 ≤ ⟪n j,v i⟫
def SeparateTies (x v : V → E) :=
  ∀ i j, i ≠ j → x i = x j → 1 ≤ ‖v i-v j‖
def Launch (n : F → E) (b : F → ℝ) (x v : V → E) :=
  WallDir n b x v ∧ SeparateTies x v
def zeroCosts (T : Finset (V × V)) (n : F → E) (b : F → ℝ) :=
  {a | ∃ x v, Old T n b 0 x ∧ Launch n b x v ∧ zeroCost T x v = a}
def zeroLoss (T : Finset (V × V)) (n : F → E) (b : F → ℝ) (h : ℝ) :=
  best T n b 0 - best T n b h

structure ZeroData (T : Finset (V × V)) (n : F → E) (b : F → ℝ) : Prop where
  list : PairList T
  wide : Wide n b
  compact : IsCompact (levelAt (V := V) n b 0)
  room : ∃ r : ℝ, 0 < r ∧ (levelAt (V := V) n b r).Nonempty

variable {v : V → E}
omit [Fintype V] [Fintype F] [FiniteDimensional ℝ E] in
lemma ZeroData.max (H : ZeroData T n b) (hy : x ∈ levelAt n b s) :
    score T x ≤ best T n b s :=
  (attained T (H.compact.of_isClosed_subset (isClosed_level n b (s^2) 0)
    (level_subset_zero s)) ⟨x,hy⟩).2 x hy

omit [Fintype V] [FiniteDimensional ℝ E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma split_sep (T : Finset (V × V)) (x : V → E) :
    ∀ e ∈ splitPairs T x, x e.1 ≠ x e.2 := fun _ he => (mem_filter.mp he).2

omit [Fintype V] [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
lemma score_split (T : Finset (V × V)) (x y : V → E) :
    score T y = score (splitPairs T x) y + score (tiedPairs T x) y := by
  simpa [score,splitPairs,tiedPairs,ne_eq] using
    (sum_filter_add_sum_filter_not T (fun e => x e.1 ≠ x e.2) (fun e => ‖y e.1-y e.2‖)).symm

omit [Fintype V] [FiniteDimensional ℝ E] in
lemma score_ray (T : Finset (V × V)) (x v : V → E) {t : ℝ} (ht : 0 ≤ t) :
    score T (x + t • v) = score (splitPairs T x) (x + t • v) + t * score (tiedPairs T x) v := by
  rw [score_split T x]
  congr 1
  rw [score,score,mul_sum]
  refine sum_congr rfl fun e he => ?_
  have hh : x e.1 = x e.2 := (mem_filter.mp he).2
  rw [Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,hh,add_sub_add_left_eq_sub,
    ← smul_sub,norm_smul,Real.norm_of_nonneg ht]

omit [Fintype V] [FiniteDimensional ℝ E] in
lemma old_split (T : Finset (V × V)) (x : V → E) : score T x = score (splitPairs T x) x := by
  simpa using score_ray T x 0 (le_refl (0:ℝ))

omit [Fintype F] [FiniteDimensional ℝ E] in
lemma cost_limit {α : Type*} {l : Filter α} {f : α → V → E} {t : α → ℝ}
    (ht : Tendsto t l (𝓝 0)) (hp : ∀ᶠ h in l, 0 < t h) (hf : Tendsto f l (𝓝 v))
    (T : Finset (V × V)) (x : V → E) :
    Tendsto (fun h => (score T x - score T (x + t h • f h)) / t h)
      l (𝓝 (zeroCost T x v)) := by
  have h := (loss_limit (Distance.derivative (split_sep T x)) ht hp hf).sub
    ((score_continuous (tiedPairs T x)).continuousAt.tendsto.comp hf)
  refine h.congr' ?_
  filter_upwards [hp] with a ha
  rw [shift_zero,shift,score_ray T x (f a) ha.le,old_split T x]
  simp only [Function.comp_apply]
  field_simp
  ring

omit [FiniteDimensional ℝ E] in
lemma wall_ray (hx : x ∈ levelAt n b 0) (hv : WallDir n b x v) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x+t • v ∈ levelAt n b 0 := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  refine Eventually.and (Eventually.of_forall fun _ _ _ _ => by simp)
    (eventually_all.mpr fun i => eventually_all.mpr fun j => ?_)
  have h : Tendsto (fun t => ⟪n j,(x+t • v) i⟫) (𝓝[>] (0:ℝ)) (𝓝 ⟪n j,x i⟫) := by
    simpa using (tendsto_const_nhds (x := n j)).inner
      ((ht.smul (tendsto_const_nhds (x := v i))).const_add (x i))
  rcases (hx.2 i j).eq_or_lt with he|he
  · filter_upwards [hp] with t hh
    rw [Pi.add_apply,Pi.smul_apply,inner_add_right,real_inner_smul_right,he]
    exact le_add_of_nonneg_right (mul_nonneg hh.le (hv i j he.symm))
  exact (h.eventually_const_lt he).mono fun _ h => h.le

omit [FiniteDimensional ℝ E] in
lemma launch_ray (hx : x ∈ levelAt n b 0) (hv : Launch n b x v) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x+t • v ∈ levelAt n b t := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine Eventually.and (eventually_all.mpr fun i => eventually_all.mpr fun j => ?_)
    ((wall_ray hx hv.1).mono fun _ h => h.2)
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ h => (h hij).elim
  by_cases he : x i = x j
  · filter_upwards [hp] with h hh _
    rw [Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,he,add_sub_add_left_eq_sub,
      ← smul_sub,norm_smul,Real.norm_of_nonneg hh.le,add_zero]
    exact pow_le_pow_left₀ hh.le (le_mul_of_one_le_right hh.le (hv.2 i j hij he)) 2
  have hl : Tendsto (fun h : ℝ => ‖(x+h • v) i - (x+h • v) j‖) (𝓝[>] 0)
      (𝓝 ‖x i-x j‖) := by
    simpa using (((ht.smul (tendsto_const_nhds (x := v i))).const_add (x i)).sub
      ((ht.smul (tendsto_const_nhds (x := v j))).const_add (x j))).norm
  filter_upwards [hp,ht.eventually_lt hl (norm_pos_iff.mpr (sub_ne_zero.mpr he))] with h hh h1 _
  rw [add_zero];exact pow_le_pow_left₀ hh.le h1.le 2

omit [Fintype V] [Fintype F] [FiniteDimensional ℝ E] in
lemma launch_of_feasible {h : ℝ} (hh : 0 < h)
    (hy : x + h • v ∈ levelAt n b h) : Launch n b x v := by
  constructor
  · intro i j he
    have ha := hy.2 i j
    rw [Pi.add_apply,Pi.smul_apply,inner_add_right,real_inner_smul_right,he] at ha
    exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ h * ⟪n j,v i⟫) hh
  intro i j hij he
  have ha := hy.1 i j hij
  rw [Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,he,add_sub_add_left_eq_sub,
    ← smul_sub,norm_smul,Real.norm_of_nonneg hh.le,add_zero] at ha
  have hle : h ≤ h * ‖v i-v j‖ := by nlinarith [mul_nonneg hh.le (norm_nonneg (v i-v j))]
  exact (mul_le_mul_iff_right₀ hh).mp (by simpa using hle)

end Separation.Geometry
