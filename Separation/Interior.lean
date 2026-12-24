import Separation.Value

/-! # Components have dense relative interior

Minimize the number of active incidences in a neighbourhood inside the
component. Every cone ray then preserves all these incidences, so the
remaining edges are locked. This uses no triangulation or curve selection.
-/
noncomputable section
namespace Separation.Geometry
open scoped RealInnerProductSpace
open Deletion Filter Topology Set Distance Contact
variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E]
  {T : Finset (V × V)} {n : F → E} {b : F → ℝ} {s : ℝ} {x : V → E}
  {K : Set (V → E)} {d : ℝ → ℝ} {k : ℕ}


abbrev fixedSet (n : F → E) (b : F → ℝ) (s : ℝ) (x : V → E) :=
  core (model x n) (active x n b s)

abbrev piece (n : F → E) (b : F → ℝ) (s : ℝ) (x : V → E) :=
  connectedComponentIn (Level n b s 0) x

abbrev direction (n : F → E) (b : F → ℝ) (s : ℝ) (x v : V → E) :=
  Cone (A x) (B n) (pairs (active x n b s)) (walls (active x n b s)) v

theorem same_core (hx : x ∈ Level n b s 0) {y : V → E} (hy : y ∈ piece n b s x) :
    fixedSet n b s y = fixedSet n b s x ∧ ∀ i ∈ fixedSet n b s x, y i = x i := by
  rw [piece,connectedComponentIn_eq_image hx] at hy
  obtain ⟨y,hy,rfl⟩ := hy
  have he := locatedCore_eq_of_connectedComponent n b s ⟨x,hx⟩ y hy
  have hr (i) (hi : i ∈ fixedSet n b s x) : (i,x i) ∈ LocatedCore y.val n b s :=
    he.symm ▸ (show (i,x i) ∈ LocatedCore x n b s from ⟨hi,rfl⟩)
  refine ⟨Set.Subset.antisymm ?_ (fun i hi => (hr i hi).1),fun i hi => (hr i hi).2.symm⟩
  intro i hi
  have h : (i,y.val i) ∈ LocatedCore y.val n b s := ⟨hi,rfl⟩
  rw [he] at h
  exact h.1

lemma join_ray {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {L : Set X}
    {a v : X} (h : ∀ t ∈ Icc (0:ℝ) 1, a + t • v ∈ L) : a+v ∈ connectedComponentIn L a := by
  let f : ℝ → X := fun t => a + t • v
  have hcf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have hi : IsPreconnected (f '' Icc (0:ℝ) 1) := isPreconnected_Icc.image f hcf.continuousOn
  have h0 : a ∈ f '' Icc (0:ℝ) 1 := ⟨0,left_mem_Icc.mpr zero_le_one,by simp [f]⟩
  have h1 : a+v ∈ f '' Icc (0:ℝ) 1 := ⟨1,right_mem_Icc.mpr zero_le_one,by simp [f]⟩
  refine hi.subset_connectedComponentIn (F := L) h0 ?_ h1
  rintro _ ⟨t,ht,rfl⟩
  exact h t ht

set_option maxHeartbeats 800000 in
omit [FiniteDimensional ℝ E] in
lemma small_cone_piece (hx : x ∈ Level n b s 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : V → E, ‖v‖ < δ → direction n b s x v →
      x + v ∈ piece n b s x := by
  obtain ⟨δ,hδ,hf⟩ := local_chart x n b s hx
  refine ⟨δ,hδ,fun v hv hc => ?_⟩
  refine join_ray (L := Level n b s 0) (a := x) (v := v) ?_
  intro t ht
  have h : ‖t • v‖ < δ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans_lt hv
  have hr : Contact.Feasible (A x) D (B n) (pairs (active x n b s))
      (walls (active x n b s)) (t • v) 0 := Cone.ray D hc ht.1
  change RealFeas n b s (x + t • v) 0
  exact (hf (t • v) 0 h le_rfl hδ).mp hr

def countRows (n : F → E) (b : F → ℝ) (s : ℝ) (x : V → E) :=
  (pairs (active x n b s)).card + (walls (active x n b s)).card

omit [FiniteDimensional ℝ E] in
lemma minimal_rows (hx : x ∈ Level n b s 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ piece n b s x, dist y x < ε ∧ ∀ v, direction n b s y v →
      (∀ e ∈ pairs (active y n b s), D e v = 0) ∧
      ∀ w ∈ walls (active y n b s), B n w v = 0 := by
  classical
  have h : ∃ m, ∃ y ∈ piece n b s x, dist y x < ε ∧ countRows n b s y = m :=
    ⟨_,x,mem_connectedComponentIn hx,by simpa,rfl⟩
  obtain ⟨y,hy,hd,he⟩ := Nat.find_spec h
  refine ⟨y,hy,hd,fun v hv => ?_⟩
  obtain ⟨δ,hδ,hc⟩ := small_cone_piece (connectedComponentIn_subset _ _ hy)
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hi.smul (tendsto_const_nhds (x := v))
  have ht' : Tendsto (fun t : ℝ => y + t • v) (𝓝[>] 0) (𝓝 y) := by simpa using ht.const_add y
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,⟨⟨ht0,ht1⟩,ht2⟩,hp',hw'⟩ := (((hp.and
    (ht.norm.eventually_lt_const (by simpa using hδ : ‖(0:V → E)‖ < δ))).and
    ((ht'.dist (tendsto_const_nhds (x := x))).eventually_lt_const hd)).and
    (ht'.eventually (eventually_fewer_contacts y n b s))).exists
  let z := y + t • v
  have hz : z ∈ piece n b s x := by
    rw [piece,connectedComponentIn_eq hy]
    exact hc _ ht1 ⟨fun e he => by rw [map_smul,smul_eq_mul];exact mul_nonneg ht0.le (hv.1 e he),
      fun w hw => by rw [map_smul,smul_eq_mul];exact mul_nonneg ht0.le (hv.2 w hw)⟩
  have hm : countRows n b s y ≤ countRows n b s z := he.le.trans (Nat.find_min' h ⟨z,hz,ht2,rfl⟩)
  have hs : pairs (active z n b s) ⊆ pairs (active y n b s) :=
    fun e h => (mem_pairs _ _).mpr (hp' ((mem_pairs _ _).mp h))
  have hu : walls (active z n b s) ⊆ walls (active y n b s) :=
    fun w h => (mem_walls _ _).mpr (hw' _ _ ((mem_walls _ _).mp h))
  have hc1 := Finset.card_le_card hs
  have hc2 := Finset.card_le_card hu
  unfold countRows at hm
  have he1 := Finset.eq_of_subset_of_card_le hs (by omega)
  have he2 := Finset.eq_of_subset_of_card_le hu (by omega)
  constructor
  · intro e he
    have hy' : ‖y e.1 - y e.2‖^2 = s := ((mem_pairs _ _).mp he).2
    rw [← he1] at he
    have hz' : ‖(y e.1 + (t • v) e.1) - (y e.2 + (t • v) e.2)‖^2 = s :=
      ((mem_pairs _ _).mp he).2
    rw [pair_gain,hy',map_smul,map_smul,smul_eq_mul] at hz'
    rw [he1] at he
    by_contra hn
    have hn' := sq_pos_of_pos (norm_pos_iff.mpr (smul_ne_zero ht0.ne' hn))
    linarith [mul_nonneg ht0.le (hv.1 e he)]
  intro w hw
  have hy' : ⟪n w.2,y w.1⟫ = b w.2 := (mem_walls _ _).mp hw
  rw [← he2] at hw
  have hz' : ⟪n w.2,y w.1 + t • v w.1⟫ = b w.2 := (mem_walls _ _).mp hw
  rw [inner_add_right,hy',real_inner_smul_right,add_eq_left] at hz'
  exact (mul_eq_zero.mp hz').resolve_left ht0.ne'


omit [FiniteDimensional ℝ E] in
lemma endpoints_of_minimal {y : V → E}
    (hv : ∀ v, direction n b s y v → ∀ e ∈ pairs (active y n b s), D e v = 0)
    {i j} (hij : (active y n b s).graph.Adj i j) : i ∈ fixedSet n b s y := by
  have h : Locked (model y n) (active y n b s) := by
    intro i j hij v ha
    exact sub_eq_zero.mp (hv v ((cone_iff _ _ _ _).mpr ha) (i,j) ((mem_pairs _ _).mpr hij))
  have hd : depth (model y n) (active y n b s) = 0 := by
    by_contra h'
    exact before_depth _ _ (Nat.pos_of_ne_zero h') (Or.inr h)
  unfold fixedSet core
  rw [hd]
  exact ⟨j,hij,h i j hij⟩

/-- A common strict interior point of the wall system. -/
def StrictRoom (n : F → E) (b : F → ℝ) := ∃ p, ∀ f, b f < ⟪n f,p⟫

/-- Every neighbourhood contains a relative ball. All its free coordinates
can be varied independently and all its points belong to the same component. -/
theorem relative_ball (hi : StrictRoom n b) (hx : x ∈ Level n b s 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ piece n b s x, dist y x < ε ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ v : V → E, ‖v‖ < δ → (∀ i ∈ fixedSet n b s x, v i = 0) → y+v ∈ piece n b s x := by
  classical
  obtain ⟨y,hy,hd,hm⟩ := minimal_rows hx hε
  obtain ⟨δ,hδ,hc⟩ := small_cone_piece (connectedComponentIn_subset _ _ hy)
  have hp {i j} (h : (active y n b s).graph.Adj i j) : i ∈ fixedSet n b s x :=
    (same_core hx hy).1 ▸ endpoints_of_minimal (fun v hv => (hm v hv).1) h
  have hp' {v : V → E} (hv : ∀ i ∈ fixedSet n b s x, v i = 0) :
      ∀ e ∈ pairs (active y n b s), 0 ≤ A y e v := by
    intro e he
    have h := (mem_pairs _ _).mp he
    rw [A_apply,hv _ (hp h),hv _ (hp h.symm),sub_self,inner_zero_right,mul_zero]
  obtain ⟨p,hp0⟩ := hi
  let w (i : V) : E := if i ∈ fixedSet n b s x then 0 else p-y i
  have hw : direction n b s y w := by
    refine ⟨hp' (fun i hi => if_pos hi),fun e he => ?_⟩
    have h : ⟪n e.2,y e.1⟫ = b e.2 := (mem_walls _ _).mp he
    rw [B_apply]
    by_cases hh : e.1 ∈ fixedSet n b s x
    · simp [w,hh]
    simp only [w,if_neg hh,inner_sub_right,h]
    exact sub_nonneg.mpr (hp0 _).le
  refine ⟨y,hy,hd,δ,hδ,fun v hv hf => ?_⟩
  rw [piece,connectedComponentIn_eq hy]
  apply hc v hv
  refine ⟨hp' hf,fun e he => ?_⟩
  have hf' : e.1 ∈ fixedSet n b s x := by
    by_contra hn
    have h : ⟪n e.2,y e.1⟫ = b e.2 := (mem_walls _ _).mp he
    have hh := (hm w hw).2 e he
    rw [B_apply,show w e.1 = p-y e.1 from if_neg hn,inner_sub_right,h] at hh
    exact (sub_pos.mpr (hp0 e.2)).ne' hh
  rw [B_apply,hf _ hf',inner_zero_right]

/-- The converse to invariance of the located core. -/
theorem fixed_iff [Nontrivial E] (hi : StrictRoom n b) (hx : x ∈ Level n b s 0) (i : V) :
    i ∈ fixedSet n b s x ↔ ∀ y ∈ piece n b s x, y i = x i := by
  classical
  refine ⟨fun h y hy => (same_core hx hy).2 i h,fun h => ?_⟩
  by_contra hn
  obtain ⟨y,hy,_,δ,hδ,hf⟩ := relative_ball hi hx zero_lt_one
  obtain ⟨a,ha⟩ := exists_ne (0:E)
  let v : V → E := Pi.single i a
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
    have ht' : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ht'.smul (tendsto_const_nhds (x := v))
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht0,ht1⟩ := (hp.and (ht.norm.eventually_lt_const
    (by simpa using hδ : ‖(0:V → E)‖ < δ))).exists
  have hz := h _ (hf (t • v) ht1 fun j hj => by
    have hij : j ≠ i := fun he => hn (he ▸ hj)
    simp [v,Pi.single_eq_of_ne hij])
  simp only [Pi.add_apply,Pi.smul_apply,v,Pi.single_eq_same,h y hy,add_eq_left] at hz
  exact smul_ne_zero ht0.ne' ha hz
