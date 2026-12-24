import Separation.ZeroExpansion

/-! # Existence and independent minimization at the occupied vertices -/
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

omit [FiniteDimensional ℝ E] [Fintype V] in
lemma cost_continuous (T : Finset (V × V)) (x : V → E) : Continuous (zeroCost T x) :=
  (gradient (splitPairs T x) x).continuous.neg.sub (score_continuous _)

omit [Fintype V] [Fintype F] [FiniteDimensional ℝ E] in
lemma wall_closed (n : F → E) (b : F → ℝ) (x : V → E) : IsClosed {v | WallDir n b x v} := by
  simp only [WallDir,Set.setOf_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_const.inner (continuous_apply i))

omit [Fintype V] [Fintype F] [FiniteDimensional ℝ E] in
lemma launch_closed (n : F → E) (b : F → ℝ) (x : V → E) : IsClosed {v | Launch n b x v} := by
  apply (wall_closed n b x).inter (s₂ := {v | SeparateTies x v})
  simp only [SeparateTies,Set.setOf_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_le continuous_const
      ((continuous_apply i).sub (continuous_apply j)).norm

lemma zero_coercive (H : ZeroData T n b) (hx : Old T n b 0 x) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, WallDir n b x v → c * ‖v‖ ≤ zeroCost T x v := by
  let K := Metric.sphere (0:V → E) 1 ∩ {v | WallDir n b x v}
  have hc : IsCompact K := (isCompact_sphere _ _).inter_right (wall_closed n b x)
  obtain ⟨c,hc',hmin⟩ : ∃ c : ℝ, 0 < c ∧ ∀ w ∈ K, c ≤ zeroCost T x w := by
    by_cases he : K.Nonempty
    · obtain ⟨w,hw,hm⟩ := hc.exists_isMinOn he (cost_continuous T x).continuousOn
      have hne : w ≠ 0 := by
        have h : ‖w‖ = 1 := by simpa [Metric.mem_sphere] using hw.1
        exact norm_ne_zero_iff.mp (h.trans_ne one_ne_zero)
      exact ⟨_,zero_strict H hx hw.2 hne,fun _ h => hm h⟩
    exact ⟨1,one_pos,fun w hw => (he ⟨w,hw⟩).elim⟩
  refine ⟨c,hc',?_⟩
  intro v hv
  by_cases he : v = 0
  · simp [he,zeroCost,score]
  have hn := norm_pos_iff.mpr he
  have hh : ‖v‖⁻¹ • v ∈ K := by
    refine ⟨?_,?_⟩
    · rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hn.ne']
    intro i j hij
    rw [Pi.smul_apply,real_inner_smul_right]
    exact mul_nonneg (by positivity) (hv i j hij)
  have hm := hmin _ hh
  have eq : zeroCost T x (‖v‖⁻¹ • v) = ‖v‖⁻¹ * zeroCost T x v := by
    simp only [zeroCost,map_smul,smul_eq_mul,score,Pi.smul_apply,← smul_sub,
      norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn.le),← mul_sum]
    ring
  rwa [eq,le_inv_mul_iff₀ hn,mul_comm ‖v‖] at hm

lemma local_launch_min (H : ZeroData T n b) (hx : Old T n b 0 x) :
    ∃ v, Launch n b x v ∧ ∀ w, Launch n b x w → zeroCost T x v ≤ zeroCost T x w := by
  obtain ⟨r,hr,y,hy⟩ := H.room
  let u := r⁻¹ • (y-x)
  have hu : Launch n b x u := by
    apply launch_of_feasible hr
    rw [show r • u = y-x from smul_inv_smul₀ hr.ne' _,add_sub_cancel]
    exact hy
  obtain ⟨c,hc,hb⟩ := zero_coercive H hx
  let R := zeroCost T x u / c
  have bound (w) (hw : Launch n b x w) (he : zeroCost T x w ≤ zeroCost T x u) :
      w ∈ Metric.closedBall (0:V → E) R := by
    rw [Metric.mem_closedBall,dist_zero_right,le_div_iff₀ hc,mul_comm]
    exact (hb w hw.1).trans he
  have hu' := And.intro (bound u hu le_rfl) hu
  obtain ⟨v,hv,hm⟩ := ((isCompact_closedBall 0 R).inter_right (launch_closed n b x)).exists_isMinOn
    ⟨u,hu'⟩ (cost_continuous T x).continuousOn
  refine ⟨v,hv.2,fun w hw => ?_⟩
  rcases le_total (zeroCost T x w) (zeroCost T x u) with h|h
  · exact hm (show w ∈ _ from ⟨bound w hw h,hw⟩)
  exact (hm (show u ∈ _ from hu')).trans h

def occupied (x : V → E) := Finset.univ.image x
def mask (x : V → E) (p : E) (v : V → E) : V → E :=
  fun i => if x i = p then v i else 0
def localCost (T : Finset (V × V)) (x : V → E) (p : E) (v : V → E) :=
  zeroCost T x (mask x p v)
def localLaunch (n : F → E) (b : F → ℝ) (x : V → E) (p : E) (v : V → E) :=
  (∀ i, x i = p → ∀ j, ⟪n j,p⟫ = b j → 0 ≤ ⟪n j,v i⟫) ∧
  ∀ i j, i ≠ j → x i = p → x j = p → 1 ≤ ‖v i-v j‖
def clusterValues (T : Finset (V × V)) (n : F → E) (b : F → ℝ) (x : V → E) (p : E) :=
  localCost T x p '' {v | localLaunch n b x p v}

omit [FiniteDimensional ℝ E] in
lemma cluster_sum (T : Finset (V × V)) (x v : V → E) :
    zeroCost T x v = ∑ p ∈ occupied x, localCost T x p v := by
  have hi (i) : x i ∈ occupied x := mem_image_of_mem _ (mem_univ i)
  have ht : ∑ p ∈ occupied x, mask x p v = v := by
    funext i
    rw [sum_apply,sum_eq_single_of_mem (x i) (hi i)]
    · simp [mask]
    intro p _ hp
    simp [mask,Ne.symm hp]
  unfold localCost zeroCost
  rw [sum_sub_distrib,sum_neg_distrib,← map_sum,ht]
  simp only [score]
  rw [sum_comm (s := occupied x)]
  congr 1
  refine sum_congr rfl fun e he => ?_
  have hh : x e.1 = x e.2 := (mem_filter.mp he).2
  rw [sum_eq_single_of_mem (x e.2) (hi e.2)]
  · simp [mask,hh]
  intro p _ hp
  simp [mask,hh,Ne.symm hp]

omit [Fintype V] [Fintype F] [FiniteDimensional ℝ E] in
lemma local_launch {v : V → E} (hv : Launch n b x v) (p : E) : localLaunch n b x p v := by
  refine ⟨?_,fun i j hij hi hj => hv.2 i j hij (hi.trans hj.symm)⟩
  intro i hi j he
  exact hv.1 i j (by rwa [hi])

omit [Fintype F] [FiniteDimensional ℝ E] in
lemma cluster_min {v : V → E} (hv : Launch n b x v)
    (hmin : ∀ w, Launch n b x w → zeroCost T x v ≤ zeroCost T x w)
    (p : E) (hp : p ∈ occupied x) :
    IsLeast (clusterValues T n b x p) (localCost T x p v) := by
  refine ⟨⟨v,local_launch hv p,rfl⟩,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  change localLaunch n b x p w at hw
  let u := fun i => if x i = p then w i else v i
  have hu : Launch n b x u := by
    constructor
    · intro i j he
      by_cases hi : x i = p
      · rw [show u i = w i from if_pos hi];exact hw.1 i hi j (hi ▸ he)
      rw [show u i = v i from if_neg hi];exact hv.1 i j he
    intro i j hij he
    by_cases hi : x i = p
    · have hj := he.symm.trans hi
      simp only [u,hi,hj,if_true]
      exact hw.2 i j hij hi hj
    have hj : x j ≠ p := fun h => hi (he.trans h)
    simpa [u,hi,hj] using hv.2 i j hij he
  have h := hmin u hu
  rw [cluster_sum,cluster_sum,← sum_erase_add _ _ hp,← sum_erase_add _ (fun q => localCost T x q u) hp] at h
  have he : ∑ q ∈ (occupied x).erase p, localCost T x q u =
      ∑ q ∈ (occupied x).erase p, localCost T x q v := by
    refine sum_congr rfl fun q hq => ?_
    have hn := (mem_erase.mp hq).1
    have hm : mask x q u = mask x q v := by
      funext i
      by_cases hi : x i = q
      · simp [mask,hi,u,hn]
      simp [mask,hi]
    rw [localCost,hm,localCost]
  have hm : mask x p u = mask x p w := by
    funext i
    by_cases hi : x i = p <;> simp [mask,hi,u]
  rw [he,add_le_add_iff_left] at h
  unfold localCost at h
  rw [hm] at h
  exact h

/-- Every unrestricted maximizer has a well-defined family of attained
cluster minima. Masking keeps each cross-cluster derivative exactly once
per moving endpoint. -/
theorem cluster_attainment (H : ZeroData T n b) (hx : Old T n b 0 x) :
    ∃ v, Launch n b x v ∧ ∀ p ∈ occupied x,
      IsLeast (clusterValues T n b x p) (localCost T x p v) := by
  obtain ⟨v,hv,hm⟩ := local_launch_min H hx
  exact ⟨v,hv,cluster_min hv hm⟩

def decoupled (T : Finset (V × V)) (n : F → E) (b : F → ℝ) :=
  {a | ∃ x, Old T n b 0 x ∧ ∑ p ∈ occupied x, sInf (clusterValues T n b x p) = a}

theorem decoupling (H : ZeroData T n b) :
    ∃ a, IsLeast (decoupled T n b) a ∧ IsLeast (zeroCosts T n b) a ∧
      Tendsto (fun h => zeroLoss T n b h / h) (𝓝[>] 0) (𝓝 a) ∧
      ∃ C : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0, 0 ≤ h*a - zeroLoss T n b h ∧
        h*a - zeroLoss T n b h ≤ C*h^2 := by
  obtain ⟨a,ha,_,hl,he⟩ := zero_coefficient H
  refine ⟨a,⟨?_,?_⟩,ha,hl,he⟩
  · obtain ⟨x,v,hx,hv,h⟩ := ha.1
    refine ⟨x,hx,?_⟩
    rw [← h,cluster_sum]
    exact sum_congr rfl fun p hp =>
      (cluster_min hv (fun w hw => h.le.trans (ha.2 ⟨x,w,hx,hw,rfl⟩)) p hp).csInf_eq
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨v,hv,hm⟩ := cluster_attainment H hx
  have h := ha.2 ⟨x,v,hx,hv,rfl⟩
  change _ ≤ zeroCost T x v at h
  rw [cluster_sum] at h
  exact h.trans_eq (sum_congr rfl fun p hp => (hm p hp).csInf_eq.symm)

end Separation.Geometry
