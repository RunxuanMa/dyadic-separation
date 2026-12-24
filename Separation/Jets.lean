import Separation.Main

/-! # Finite jets in squared separation
The first vector is exposed, later vectors are existential. At step k
the divided right side is t^(2^k-1), whose limit is rhs k. -/
noncomputable section
namespace Separation.Contact
open Filter Topology Set
variable {E F I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : I → E →L[ℝ] ℝ} {D : I → E →L[ℝ] F} {B : J → E →L[ℝ] ℝ}
variable {S T : Finset I} {W U : Finset J} {k : ℕ} {v w : E}

def rhs (k : ℕ) : ℝ := if k = 0 then 1 else 0

inductive Jet (A : I → E →L[ℝ] ℝ) (D : I → E →L[ℝ] F) (B : J → E →L[ℝ] ℝ) :
    Finset I → Finset J → ℕ → E → Prop
  | last {S W v} (openRows : ∀ i ∈ S, 1 ≤ A i v)
      (walls : ∀ j ∈ W, 0 ≤ B j v) : Jet A D B S W 0 v
  | next {S W T U k v w}
      (pairs : ∀ i, i ∈ T ↔ i ∈ S ∧ ∀ y, Cone A B S W y → D i y = 0)
      (walls : ∀ j, j ∈ U ↔ j ∈ W ∧ ∀ y, Cone A B S W y → B j y = 0)
      (head : Cone A B S W v)
      (transition : ∀ i ∈ S, i ∉ T → (∀ y, Cone A B S W y → A i y = 0) →
        rhs k ≤ A i w + ‖D i v‖^2)
      (tail : Jet A D B T U k w) : Jet A D B S W (k+1) v

variable {α : Type*} {l : Filter α} {t : α → ℝ}

lemma rhs_limit (k : ℕ) (ht : Tendsto t l (𝓝 0)) :
    Tendsto (fun a => t a ^ (2^k-1 : ℕ)) l (𝓝 (rhs k)) := by
  cases k with
  | zero => simp [rhs]; exact tendsto_const_nhds
  | succ k =>
    have he : (2^(k+1)-1 : ℕ) ≠ 0 := by
      have : 1 < (2:ℕ)^(k+1) := one_lt_pow₀ (by decide) (by omega)
      omega
    simpa [rhs, zero_pow he] using ht.pow (2^(k+1)-1 : ℕ)

lemma split_power (k : ℕ) (x : ℝ) : x ^ (2^k : ℕ) = x * x ^ (2^k-1 : ℕ) := by
  rw [← pow_succ', Nat.sub_add_cancel (by exact Nat.one_le_pow _ _ (by decide))]

lemma square_power (k : ℕ) (x : ℝ) :
    x ^ (2^(k+1) : ℕ) = (x^2) ^ (2^k : ℕ) := by rw [pow_succ', pow_mul]

lemma divided {x : ℝ} (hx : 0 < x) (i : I) :
    x ^ (2^k : ℕ) ≤ A i (x • v) + ‖D i (x • v)‖^2 ↔
      x ^ (2^k-1 : ℕ) ≤ A i v + x * ‖D i v‖^2 := by
  rw [split_power, map_smul, smul_eq_mul, map_smul, norm_smul, Real.norm_of_nonneg hx.le]
  conv_rhs => rw [← mul_le_mul_iff_right₀ hx]
  ring_nf

lemma ultraLimit {u : Ultrafilter α} {f : α → E} [FiniteDimensional ℝ E]
    {C : ℝ} (hb : ∀ᶠ a in (u : Filter α), ‖f a‖ ≤ C) :
    ∃ x, Tendsto f (u : Filter α) (𝓝 x) := by
  have he : (u.map f : Filter E) ≤ 𝓟 (Metric.closedBall 0 C) := by
    rw [Ultrafilter.coe_map, le_principal_iff]
    exact mem_map.mpr (hb.mono fun a ha => by simpa using ha)
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall (0:E) C).ultrafilter_le_nhds _ he
  exact ⟨x,by rwa [Ultrafilter.coe_map] at hx⟩

variable [FiniteDimensional ℝ E]

private lemma projection (C : Set E) :
    ∃ P : E →L[ℝ] E, (∀ y ∈ C, P y = 0) ∧ ∀ z, P z - z ∈ Submodule.span ℝ C := by
  let K := Submodule.span ℝ C
  obtain ⟨g,hg⟩ := K.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr K.mkQ_surjective)
  refine ⟨(g.comp K.mkQ).toContinuousLinearMap,?_,?_⟩
  · intro y hy
    have h : K.mkQ y = 0 := LinearMap.mem_ker.mp (by rw [K.ker_mkQ]; exact Submodule.subset_span hy)
    change g (K.mkQ y) = 0
    rw [h,map_zero]
  intro z
  change g (K.mkQ z) - z ∈ K
  apply (le_of_eq K.ker_mkQ : LinearMap.ker K.mkQ ≤ K)
  rw [LinearMap.mem_ker,map_sub,← LinearMap.comp_apply,hg]
  simp

omit [FiniteDimensional ℝ E] in
private lemma preserve {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {C : Set E} {P : E →L[ℝ] E} (hP : ∀ z, P z - z ∈ Submodule.span ℝ C)
    {L : E →L[ℝ] G} (hL : ∀ y ∈ C, L y = 0) (z : E) : L (P z) = L z := by
  have h : Submodule.span ℝ C ≤ LinearMap.ker L.toLinearMap :=
    Submodule.span_le.mpr fun y hy => hL y hy
  have he : L (P z - z) = 0 := h (hP z)
  rwa [map_sub, sub_eq_zero] at he


omit [FiniteDimensional ℝ E] in
lemma second {x : ℝ} (hx : 0 < x) (i : I) :
    x ^ (2^(k+1) : ℕ) ≤ A i (x^2 • w) + ‖D i (x • v)‖^2 ↔
      (x^2) ^ (2^k-1 : ℕ) ≤ A i w + ‖D i v‖^2 := by
  rw [square_power,split_power,map_smul,smul_eq_mul,map_smul,norm_smul,
    Real.norm_of_nonneg hx.le,mul_pow,← mul_add,mul_le_mul_iff_right₀ (sq_pos_of_pos hx)]

omit [FiniteDimensional ℝ E] in
private lemma first [l.NeBot] {f : α → E} (ht : Tendsto t l (𝓝 0))
    (hp : ∀ᶠ a in l, 0 < t a) (hf : Tendsto f l (𝓝 v))
    (hg : ∀ᶠ a in l, Feasible A D B S W (t a • f a) (t a ^ (2^k : ℕ))) :
    (∀ i ∈ S, rhs k ≤ A i v) ∧ ∀ j ∈ W, 0 ≤ B j v := by
  constructor
  · intro i hi
    have h := ((A i).continuous.continuousAt.tendsto.comp hf).add
      (ht.mul (((D i).continuous.continuousAt.tendsto.comp hf).norm.pow 2))
    simp only [zero_mul,add_zero] at h
    apply le_of_tendsto_of_tendsto (rhs_limit k ht) h
    filter_upwards [hp,hg] with a ha hfeas
    exact (divided ha i).mp (hfeas.1 i hi)
  intro j hj
  apply ge_of_tendsto ((B j).continuous.continuousAt.tendsto.comp hf)
  filter_upwards [hp,hg] with a ha hfeas
  have h := hfeas.2 j hj
  rw [map_smul,smul_eq_mul] at h
  exact nonneg_of_mul_nonneg_right h ha

/-- Project away the span of the cone, retaining all forced rows. The
quadratic Hoffman estimate yields a bounded next velocity. -/
theorem Chain.extract (ch : Chain A D B S W k)
    (compat : ∀ i z, D i z = 0 → A i z = 0)
    {u : Ultrafilter α} {f : α → E}
    (ht : Tendsto t (u : Filter α) (𝓝 0))
    (hp : ∀ᶠ a in (u : Filter α), 0 < t a)
    (hf : Tendsto f (u : Filter α) (𝓝 v))
    (hg : ∀ᶠ a in (u : Filter α), Feasible A D B S W (t a • f a) (t a ^ (2^k : ℕ))) :
    Jet A D B S W k v := by
  induction ch generalizing f v t with
  | last _ =>
    obtain ⟨h1,h2⟩ := first ht hp hf hg
    exact .last h1 h2
  | @next S W T U k _ pairs walls _ ih =>
    obtain ⟨h1,h2⟩ := first ht hp hf hg
    obtain ⟨P,hP,pres⟩ := projection {y | Cone A B S W y}
    let z := fun a => t a • f a
    let g := fun a => (t a ^ 2)⁻¹ • P (z a)
    have eq : ∀ a, 0 < t a → t a ^ 2 • g a = P (z a) :=
      fun a ha => smul_inv_smul₀ (by positivity) _
    obtain ⟨C,_,hc⟩ := forced_bound (A := A) (D := D) (B := B) (S := S) (W := W) P hP
    let R := ∑ i ∈ S, (‖D i v‖+1)
    have hr : ∀ᶠ a in (u : Filter α), ∀ i ∈ S, ‖D i (f a)‖ ≤ R := by
      apply (eventually_all_finset S).mpr
      intro i hi
      have hr' : ‖D i v‖+1 ≤ R := Finset.single_le_sum
        (f := fun j => ‖D j v‖+1) (fun j _ => by positivity) hi
      exact (((D i).continuous.continuousAt.tendsto.comp hf).norm.eventually_lt_const
        (show ‖D i v‖ < R by linarith)).mono fun _ h => h.le
    have hb : ∀ᶠ a in (u : Filter α), ‖g a‖ ≤ C*R^2 := by
      filter_upwards [hp,hg,hr] with a ha hfe he
      have h := hc (z a) _ (t a * R) (by positivity) hfe (by
        intro i hi
        simp only [z,map_smul,norm_smul,Real.norm_of_nonneg ha.le]
        exact mul_le_mul_of_nonneg_left (he i hi) ha.le)
      rw [← mul_le_mul_iff_right₀ (sq_pos_of_pos ha)]
      have hq := congrArg norm (eq a ha)
      rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)] at hq
      rw [hq]
      linarith
    obtain ⟨w,hw⟩ := ultraLimit hb
    have ht2 : Tendsto (fun a => t a ^ 2) (u : Filter α) (𝓝 0) := by simpa using ht.pow 2
    refine .next (w := w) pairs walls ⟨by simpa [rhs] using h1,h2⟩ ?_ (ih ht2
      (hp.mono fun _ h => sq_pos_of_pos h) hw ?_)
    · intro i hi _ hi0
      apply le_of_tendsto_of_tendsto (rhs_limit k ht2)
        (((A i).continuous.continuousAt.tendsto.comp hw).add
          (((D i).continuous.continuousAt.tendsto.comp hf).norm.pow 2))
      filter_upwards [hp,hg] with a ha he
      apply (second ha i).mp
      rw [eq a ha,preserve pres (L := A i) hi0]
      exact he.1 i hi
    filter_upwards [hp,hg] with a ha he
    rw [eq a ha,← square_power]
    constructor
    · intro i hi
      obtain ⟨hi',hid⟩ := (pairs i).mp hi
      rw [preserve pres (L := D i) hid,preserve pres (L := A i) (fun y hy => compat i y (hid y hy))]
      exact he.1 i hi'
    intro j hj
    obtain ⟨hj',hjb⟩ := (walls j).mp hj
    rw [preserve pres (L := B j) hjb]
    exact he.2 j hj'

end Separation.Contact
