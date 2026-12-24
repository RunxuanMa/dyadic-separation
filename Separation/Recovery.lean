import Separation.Jets

/-! # Recovery of every admissible jet up to arbitrarily small perturbation -/
noncomputable section
namespace Separation.Contact
open Filter Topology Set
variable {E F I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : I → E →L[ℝ] ℝ} {D : I → E →L[ℝ] F} {B : J → E →L[ℝ] ℝ}
variable {S T : Finset I} {W U : Finset J} {k : ℕ} {v w : E}

private lemma generic (A : I → E →L[ℝ] ℝ) (D : I → E →L[ℝ] F)
    (B : J → E →L[ℝ] ℝ) (S : Finset I) (W : Finset J) :
    ∃ g, Cone A B S W g ∧
      (∀ i ∈ S, A i g = 0 → ∀ y, Cone A B S W y → A i y = 0) ∧
      (∀ i ∈ S, D i g = 0 → ∀ y, Cone A B S W y → D i y = 0) ∧
      (∀ j ∈ W, B j g = 0 → ∀ y, Cone A B S W y → B j y = 0) := by
  let Q : (I ⊕ I) ⊕ J → E →L[ℝ] (ℝ × F) :=
    Sum.elim (Sum.elim (fun i => (A i).prod 0) (fun i => (0 : E →L[ℝ] ℝ).prod (D i)))
      (fun j => (B j).prod 0)
  obtain ⟨g,hg,h⟩ := simultaneous A B S W ((S.disjSum S).disjSum W) Q
  refine ⟨g,hg,?_,?_,?_⟩
  · intro i hi hz y hy
    exact congrArg Prod.fst (h (.inl (.inl i)) (by simp [hi]) (Prod.ext hz rfl) y hy)
  · intro i hi hz y hy
    exact congrArg Prod.snd (h (.inl (.inr i)) (by simp [hi]) (Prod.ext rfl hz) y hy)
  intro j hj hz y hy
  exact congrArg Prod.fst (h (.inr j) (by simp [hj]) (Prod.ext hz rfl) y hy)

private lemma perturb {c : ℝ} (hc : 1 < c) (hv : Cone A B S W v)
    (pairs : ∀ i, i ∈ T ↔ i ∈ S ∧ ∀ y, Cone A B S W y → D i y = 0)
    (walls : ∀ j, j ∈ U ↔ j ∈ W ∧ ∀ y, Cone A B S W y → B j y = 0)
    (tr : ∀ i ∈ S, i ∉ T → (∀ y, Cone A B S W y → A i y = 0) →
        rhs k ≤ A i w + ‖D i v‖^2)
    {O : Set E} (hO : O ∈ 𝓝 (c • v)) :
    ∃ x ∈ O, Cone A B S W x ∧ (∀ j ∈ W, j ∉ U → 0 < B j x) ∧
      ∀ᶠ y in 𝓝 (c • w), ∀ i ∈ S, i ∉ T → A i x = 0 →
        rhs k < A i y + ‖D i x‖^2 := by
  obtain ⟨g,hg,ga,gd,gb⟩ := generic A D B S W
  have hc0 : 0 < c := by linarith
  let f := fun t : ℝ => c • v + t • g
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hf : Tendsto f (𝓝[>] 0) (𝓝 (c • v)) := by
    have hh : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
    simpa [f] using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have htr : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i ∈ S, i ∉ T → A i (f t) = 0 →
      rhs k < A i (c • w) + ‖D i (f t)‖^2 := by
    apply (eventually_all_finset S).mpr
    intro i hi
    by_cases he : i ∈ T
    · exact Eventually.of_forall fun _ h => (h he).elim
    by_cases h0 : A i g = 0
    · have hh := tr i hi he (ga i hi h0)
      by_cases hz : D i v = 0
      · have hn : D i g ≠ 0 := fun h => he ((pairs i).mpr ⟨hi,gd i hi h⟩)
        simp only [hz,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero] at hh
        filter_upwards [hp] with t ht _ _
        have hn' : D i (f t) ≠ 0 := by
          simp only [f,map_add,map_smul,hz,smul_zero,zero_add]
          exact smul_ne_zero ht.ne' hn
        rw [map_smul,smul_eq_mul]
        have hr : 0 ≤ rhs k := by unfold rhs; split <;> norm_num
        nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hn')]
      have hlim := (((D i).continuous.continuousAt.tendsto.comp hf).norm.pow 2).const_add (A i (c • w))
      have hlt : rhs k < A i (c • w) + ‖D i (c • v)‖^2 := by
        rw [map_smul,smul_eq_mul,map_smul,norm_smul,Real.norm_of_nonneg hc0.le]
        have hr : 0 ≤ rhs k := by unfold rhs; split <;> norm_num
        have hn := mul_pos (show 0 < c^2-c by nlinarith) (sq_pos_of_pos (norm_pos_iff.mpr hz))
        nlinarith [mul_le_mul_of_nonneg_left hh hc0.le]
      exact (hlim.eventually_const_lt hlt).mono fun _ h _ _ => h
    filter_upwards [hp] with t ht _ hz
    have hpos := mul_pos ht (lt_of_le_of_ne (hg.1 i hi) (Ne.symm h0))
    simp only [f,map_add,map_smul,smul_eq_mul] at hz
    linarith [mul_nonneg hc0.le (hv.1 i hi)]
  obtain ⟨t,ht,hmem,he⟩ := (hp.and ((hf.eventually hO).and htr)).exists
  have hv' : Cone A B S W (c • v) := by
    simpa using (show Cone A B S W (0:E) by simp [Cone]).add_smul hv hc0.le
  refine ⟨f t,hmem,hv'.add_smul hg ht.le,?_,(eventually_all_finset S).mpr ?_⟩
  · intro j hj he'
    have h0 : B j g ≠ 0 := fun h => he' ((walls j).mpr ⟨hj,gb j hj h⟩)
    simp only [f,map_add,map_smul,smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hc0.le (hv.2 j hj))
      (mul_pos ht (lt_of_le_of_ne (hg.2 j hj) (Ne.symm h0)))
  intro i hi
  by_cases hi' : i ∈ T
  · exact Eventually.of_forall fun _ h => (h hi').elim
  by_cases h0 : A i (f t) = 0
  · exact (((A i).continuous.tendsto (c • w)).add_const _ |>.eventually_const_lt
      (he i hi hi' h0)).mono fun _ h _ _ => h
  exact Eventually.of_forall fun _ _ h => (h0 h).elim


/-- Recovery uses successively chosen neighbourhoods, so a later
perturbation cannot spoil a previously strict transition. -/
theorem Jet.recover (hj : Jet A D B S W k v)
    (compat : ∀ i z, D i z = 0 → A i z = 0)
    {c : ℝ} (hc : 1 < c) {O : Set E} (hO : O ∈ 𝓝 (c • v)) :
    ∃ x ∈ O, ∃ f : ℝ → E, Tendsto f (𝓝[>] 0) (𝓝 x) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), Feasible A D B S W (t • f t) (t ^ (2^k : ℕ)) := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  induction hj generalizing O with
  | @last S W v ha hb =>
    refine ⟨c • v,mem_of_mem_nhds hO,fun _ => c • v,tendsto_const_nhds,?_⟩
    filter_upwards [hp] with t h
    constructor
    · intro i hi
      apply (divided h i).mpr
      simp only [pow_zero, Nat.sub_self,map_smul,smul_eq_mul]
      have hh := mul_le_mul_of_nonneg_left (ha i hi) (show 0 ≤ c by linarith)
      nlinarith [mul_nonneg h.le (sq_nonneg ‖c • D i v‖)]
    intro j hj
    simp only [map_smul,smul_eq_mul]
    exact mul_nonneg h.le (mul_nonneg (by linarith) (hb j hj))
  | @next S W T U k v w pairs walls head tr _ ih =>
    obtain ⟨x,hxo,hx,hb,he⟩ := perturb hc head pairs walls tr hO
    obtain ⟨y,hy,g,hg,hfe⟩ := ih he
    change ∀ i ∈ S, i ∉ T → A i x = 0 → rhs k < A i y + ‖D i x‖^2 at hy
    have ht2 : Tendsto (fun t : ℝ => t^2) (𝓝[>] 0) (𝓝 0) := by simpa using ht.pow 2
    have ht2' : Tendsto (fun t : ℝ => t^2) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht2,hp.mono fun _ h => sq_pos_of_pos h⟩
    have hg' := hg.comp ht2'
    let f := fun t : ℝ => x + t • g (t^2)
    have hf : Tendsto f (𝓝[>] 0) (𝓝 x) := by
      simpa [f,Function.comp_def] using (ht.smul hg').const_add x
    have expand : ∀ t : ℝ, t • f t = t • x + t^2 • g (t^2) := by
      intro t
      rw [show f t = x + t • g (t^2) from rfl,smul_add,smul_smul,← sq]
    refine ⟨x,hxo,f,hf,Eventually.and ((eventually_all_finset S).mpr ?_)
      ((eventually_all_finset W).mpr ?_)⟩
    · intro i hi
      by_cases keep : i ∈ T
      · have hd := ((pairs i).mp keep).2 x hx
        filter_upwards [ht2'.eventually hfe] with t h
        rw [square_power,expand,map_add,map_smul,compat i x hd,smul_zero,zero_add,
          map_add,map_smul (D i),hd,smul_zero,zero_add]
        exact h.1 i keep
      by_cases h0 : A i x = 0
      · have hlim := ((A i).continuous.continuousAt.tendsto.comp hg').add
          (((D i).continuous.continuousAt.tendsto.comp hf).norm.pow 2)
        filter_upwards [hp,Tendsto.eventually_lt (rhs_limit k ht2) hlim
          (hy i hi keep h0)] with t h hp'
        have heq : A i (t • f t) = A i (t^2 • g (t^2)) := by
          rw [expand,map_add,map_smul,h0,smul_zero,zero_add]
        rw [heq]
        exact (second h i).mpr hp'.le
      have ha : rhs (k+1) < A i x := by
        simpa [rhs] using lt_of_le_of_ne (hx.1 i hi) (Ne.symm h0)
      filter_upwards [hp,Tendsto.eventually_lt (rhs_limit (k+1) ht)
        ((A i).continuous.continuousAt.tendsto.comp hf) ha] with t h hp'
      exact (divided h i).mpr (hp'.le.trans (le_add_of_nonneg_right
        (mul_nonneg h.le (sq_nonneg _))))
    intro j hj
    by_cases keep : j ∈ U
    · filter_upwards [ht2'.eventually hfe] with t h
      rw [expand,map_add,map_smul,((walls j).mp keep).2 x hx,smul_zero,zero_add]
      exact h.2 j keep
    filter_upwards [hp,((B j).continuous.continuousAt.tendsto.comp hf).eventually_const_lt
      (hb j hj keep)] with t h hp'
    rw [map_smul,smul_eq_mul]
    exact (mul_pos h hp').le

end Separation.Contact
