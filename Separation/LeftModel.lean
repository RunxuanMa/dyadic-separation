import Separation.SecondVariation

/-! # Ordinary-distance left increments and their linearized feasible sets -/
noncomputable section
namespace Separation.Geometry
open scoped RealInnerProductSpace
open Deletion Filter Topology Set Distance Contact
variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E]
  {T : Finset (V × V)} {n : F → E} {b : F → ℝ} {s : ℝ} {x : V → E}
  {K : Set (V → E)} {d : ℝ → ℝ} {k : ℕ}

def levelAt (n : F → E) (b : F → ℝ) (s : ℝ) : Set (V → E) := Level n b (s^2) 0
def best (T : Finset (V × V)) (n : F → E) (b : F → ℝ) (s : ℝ) :=
  maximumScore T (levelAt n b s)
def gainLeft (T : Finset (V × V)) (n : F → E) (b : F → ℝ) (s h : ℝ) :=
  best T n b (s-h) - best T n b s
def Old (T : Finset (V × V)) (n : F → E) (b : F → ℝ) (s : ℝ) (x : V → E) :=
  x ∈ levelAt n b s ∧ score T x = best T n b s
def Motion (n : F → E) (b : F → ℝ) (s : ℝ) (x v : V → E) :=
  (∀ i ∈ pairs (active x n b (s^2)), -(2*s) ≤ A x i v) ∧
  ∀ j ∈ walls (active x n b (s^2)), 0 ≤ B n j v
def derivatives (T : Finset (V × V)) (n : F → E) (b : F → ℝ) (s : ℝ) :=
  {a | ∃ x v, Old T n b s x ∧ Motion n b s x v ∧ gradient T x v = a}
def curvatures (T : Finset (V × V)) (n : F → E) (b : F → ℝ) (s : ℝ) :=
  {a | ∃ x v, Old T n b s x ∧ Motion n b s x v ∧ gradient T x v = 0 ∧ curvature T x v = a}

structure LeftData (T : Finset (V × V)) (n : F → E) (b : F → ℝ) (s : ℝ) : Prop where
  list : PairList T
  wide : Wide n b
  pos : 0 < s
  compact : IsCompact (levelAt (V := V) n b 0)
  room : (levelAt (V := V) n b s).Nonempty

omit [Fintype F] [Fintype V] [FiniteDimensional ℝ E] in
lemma level_subset_zero (s : ℝ) : levelAt (V := V) n b s ⊆ levelAt n b 0 := by
  intro y hy
  exact ⟨fun i j hij => by linarith [hy.1 i j hij,sq_nonneg s],hy.2⟩

omit [Fintype F] [Fintype V] [FiniteDimensional ℝ E] in
lemma LeftData.max (H : LeftData T n b s) {r : ℝ} (hy : x ∈ levelAt n b r) :
    score T x ≤ best T n b r :=
  (attained T (H.compact.of_isClosed_subset (isClosed_level n b (r^2) 0)
    (level_subset_zero r)) ⟨x,hy⟩).2 x hy

omit [Fintype F] [Fintype V] [FiniteDimensional ℝ E] in
lemma LeftData.value (H : LeftData T n b s) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ y, Old T n b (s-h) y ∧ best T n b s ≤ score T y := by
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  obtain ⟨z,hz,he⟩ := (attained T (H.compact.of_isClosed_subset (isClosed_level n b (s^2) 0)
    (level_subset_zero s)) H.room).1
  filter_upwards [hp,ht.eventually_lt_const H.pos] with h hh hu
  have hz' : z ∈ levelAt n b (s-h) := by
    refine ⟨fun i j hij => ?_,hz.2⟩
    nlinarith [hz.1 i j hij]
  obtain ⟨y,hy,hey⟩ := (attained T (H.compact.of_isClosed_subset
    (isClosed_level n b ((s-h)^2) 0) (level_subset_zero (s-h))) ⟨z,hz'⟩).1
  exact ⟨y,⟨hy,hey⟩,he.ge.trans ((H.max hz').trans hey.ge)⟩

omit [Fintype V] [Fintype F] [FiniteDimensional ℝ E] in
lemma LeftData.sep (H : LeftData T n b s) (hx : Old T n b s x) :
    ∀ e ∈ T, x e.1 ≠ x e.2 := by
  intro e he hh
  have h := hx.1.1 _ _ (H.list.proper e he)
  rw [hh,sub_self,norm_zero] at h
  linarith [sq_pos_of_pos H.pos]

omit [FiniteDimensional ℝ E] in
lemma LeftData.localMax (H : LeftData T n b s) (hx : Old T n b s x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : V → E, ‖z‖ < δ →
      Feasible (A x) D (B n) (pairs (active x n b (s^2)))
        (walls (active x n b (s^2))) z 0 → shift T x z ≤ score T x := by
  obtain ⟨δ,hδ,chart⟩ := local_chart x n b (s^2) hx.1
  refine ⟨δ,hδ,fun z hz hf => ?_⟩
  rw [hx.2]
  exact H.max (r := s) ((chart z 0 hz le_rfl hδ).mp hf)

omit [FiniteDimensional ℝ E] in
lemma LeftData.negative (H : LeftData T n b s) (hx : Old T n b s x) :
    ∀ v, Cone (A x) (B n) (pairs (active x n b (s^2))) (walls (active x n b (s^2))) v →
      v ≠ 0 → gradient T x v < 0 :=
  negative_of_max hx.1 H.wide (H.sep hx) H.list.existsPair H.list.covers (H.localMax hx)

omit [FiniteDimensional ℝ E] in
lemma left_ray {v : V → E} (hs : 0 < s) (hx : x ∈ levelAt n b s) (hv : Motion n b s x v) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, x + h • v ∈ levelAt n b (s-h) := by
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  have hy : Tendsto (fun h : ℝ => x + h • v) (𝓝[>] 0) (𝓝 x) := by
    simpa using (ht.smul (tendsto_const_nhds (x := v))).const_add x
  refine Eventually.and (eventually_all.mpr fun i => eventually_all.mpr fun j => ?_)
    (eventually_all.mpr fun i => eventually_all.mpr fun f => ?_)
  · by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    by_cases he : ‖x i-x j‖^2 = s^2
    · have ha := hv.1 (i,j) ((mem_pairs _ _).mpr ⟨hij,he⟩)
      rw [A_apply] at ha
      have hnorm : ‖x i-x j‖ = s := by nlinarith [norm_nonneg (x i-x j)]
      have h1 : -s ≤ ⟪x i-x j,v i-v j⟫ := by simpa using (show -s ≤
        ⟪x (i,j).1 - x (i,j).2,v (i,j).1 - v (i,j).2⟫ by linarith)
      filter_upwards [hp,ht.eventually_lt_const hs] with h hh hl _
      simp only [Pi.add_apply,Pi.smul_apply,add_sub_add_comm,← smul_sub,add_zero]
      apply pow_le_pow_left₀ (sub_nonneg.mpr hl.le)
      apply (mul_le_mul_iff_right₀ hs).mp
      have hb := real_inner_le_norm (x i-x j) ((x i-x j) + h • (v i-v j))
      rw [inner_add_right,real_inner_self_eq_norm_sq,real_inner_smul_right,hnorm] at hb
      nlinarith
    have hl : s^2+0 < ‖x i-x j‖^2 := lt_of_le_of_ne (hx.1 i j hij) (by simpa using Ne.symm he)
    have ht' : Tendsto (fun h : ℝ => (s-h)^2+0) (𝓝[>] 0) (𝓝 (s^2+0)) := by
      simpa using ((ht.const_sub s).pow 2).add_const 0
    exact (ht'.eventually_lt (((tendsto_pi_nhds.mp hy i).sub
      (tendsto_pi_nhds.mp hy j)).norm.pow 2) hl).mono fun _ h _ => h.le
  by_cases he : ⟪n f,x i⟫ = b f
  · have ha : 0 ≤ ⟪n f,v i⟫ := hv.2 (i,f) ((mem_walls _ _).mpr he)
    filter_upwards [hp] with h hh
    simp only [Pi.add_apply,Pi.smul_apply,inner_add_right,he,real_inner_smul_right]
    exact le_add_of_nonneg_right (mul_nonneg hh.le ha)
  exact ((tendsto_const_nhds.inner (tendsto_pi_nhds.mp hy i)).eventually_const_lt
    (lt_of_le_of_ne (hx.2 i f) (Ne.symm he))).mono fun _ h => h.le

end Separation.Geometry
