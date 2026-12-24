import Separation.Distance
import Separation.Parallel
import Separation.Geometry

/-!
# Collinearity exclusion and sharpness for weak local maxima

A container admitting a point off each given line suffices. At a collinear
configuration, an intermediate site can move perpendicularly to the common
line while satisfying all its active walls. This increases the score.
-/

noncomputable section
namespace Separation.Geometry
open scoped RealInnerProductSpace

variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {P : V → E} {n : F → E} {b : F → ℝ} {s : ℝ} {T : Finset (V × V)}

private lemma interior_axis {e : E} {r : V → ℝ}
    (hd : ∀ i j, P i - P j = (r i - r j) • e)
    (hp : RealFeas n b s P 0)
    {l k u : V} (hl : r l < r k) (hu : r k < r u)
    {f : F} (hf : ⟪n f, P k⟫ = b f) :
    ⟪n f, e⟫ = 0 := by
  have h : ∀ j, 0 ≤ (r j - r k) * ⟪n f, e⟫ := by
    intro j
    rw [← real_inner_smul_right, ← hd, inner_sub_right, hf]
    exact sub_nonneg.mpr (hp.2 j f)
  apply le_antisymm
  · exact le_of_not_gt (fun hn =>
      (mul_neg_of_neg_of_pos (sub_neg.mpr hl) hn).not_ge (h l))
  exact le_of_not_gt (fun hn =>
    (mul_neg_of_pos_of_neg (sub_pos.mpr hu) hn).not_ge (h u))

private lemma transverse {e : E} (he : e ≠ 0)
    (inside : ∀ p d : E, d ≠ 0 → ∃ y, (∀ f, b f ≤ ⟪n f,y⟫) ∧ ¬∃ t : ℝ, y-p = t • d)
    {p : E} (ha : ∀ f, ⟪n f,p⟫ = b f → ⟪n f,e⟫ = 0) :
    ∃ w : E, w ≠ 0 ∧ ⟪e,w⟫ = 0 ∧ ∀ f, ⟪n f,p⟫ = b f → 0 ≤ ⟪n f,w⟫ := by
  obtain ⟨y,hy,hline⟩ := inside p e he
  let t := ⟪e,y-p⟫ / ‖e‖^2
  refine ⟨(y-p) - t • e, fun h => hline ⟨t, sub_eq_zero.mp h⟩, ?_, ?_⟩
  · rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr he)), sub_self]
  intro f hf
  rw [inner_sub_right, real_inner_smul_right, ha f hf, mul_zero, sub_zero,
    inner_sub_right, hf]
  exact sub_nonneg.mpr (hy f)

variable [Fintype V] [Fintype F]

private lemma improving_velocity {r : V → ℝ} {e : E}
    (hd : ∀ i j, P i - P j = (r i - r j) • e)
    (hp : RealFeas n b s P 0)
    (inside : ∀ p d : E, d ≠ 0 → ∃ y, (∀ f, b f ≤ ⟪n f,y⟫) ∧ ¬∃ t : ℝ, y-p = t • d)
    (he : e ≠ 0) {l k u : V} (hl : r l < r k) (hu : r k < r u) :
    ∃ v : V → E, Contact.Cone (A P) (B n) (pairs (active P n b s))
      (walls (active P n b s)) v ∧
      (∀ i j, ⟪P i - P j, v i - v j⟫ = 0) ∧ v k ≠ v l := by
  classical
  obtain ⟨w,hw,heq,hwall⟩ := transverse he inside
    (fun _ hf => interior_axis hd hp hl hu hf)
  let v : V → E := fun j => if j = k then w else 0
  have hk : v k = w := if_pos rfl
  have hj (j : V) (hne : j ≠ k) : v j = 0 := if_neg hne
  have hv (j : V) : ⟪e, v j⟫ = 0 := by
    by_cases h : j = k
    · rw [h, hk, heq]
    rw [hj j h, inner_zero_right]
  have ha (i j : V) : ⟪P i - P j, v i - v j⟫ = 0 := by
    rw [hd, real_inner_smul_left, inner_sub_right, hv, hv, sub_self, mul_zero]
  refine ⟨v, ⟨?_,?_⟩, ha, ?_⟩
  · intro i _
    rw [A_apply, ha, mul_zero]
  · intro p h
    rw [B_apply]
    by_cases hpk : p.1 = k
    · have hf : ⟪n p.2, P p.1⟫ = b p.2 := (mem_walls _ p).mp h
      rw [hpk, hk]
      exact hwall p.2 (by rwa [← hpk])
    rw [hj _ hpk, inner_zero_right]
  rw [hk, hj _ (ne_of_apply_ne r hl.ne)]
  exact hw

omit [Fintype F] in
private lemma interior_label
    (hx : ∀ e ∈ T, P e.1 ≠ P e.2) (ht : T.Nonempty)
    (covers : ∀ i j, i ≠ j → (i,j) ∈ T ∨ (j,i) ∈ T)
    (h3 : ¬∃ a b : V, ∀ i, i = a ∨ i = b)
    (hc : ¬ Parallel.Noncollinear P) :
    ∃ (e : E) (r : V → ℝ) (l k u : V), e ≠ 0 ∧
      (∀ i j, P i - P j = (r i - r j) • e) ∧ r l < r k ∧ r k < r u := by
  classical
  obtain ⟨q,hq⟩ := ht
  have hq' := hx q hq
  let e := P q.1 - P q.2
  have he : e ≠ 0 := sub_ne_zero.mpr hq'
  choose r hr using Parallel.collinear_from_pair hc hq'
  have hd (i j : V) : P i - P j = (r i - r j) • e := by
    rw [sub_smul, ← hr, ← hr, sub_sub_sub_cancel_right]
  have inj : Function.Injective r := by
    intro i j hij
    by_contra hne
    have heq : P i = P j := sub_eq_zero.mp (by rw [hd, hij, sub_self, zero_smul])
    rcases covers i j hne with h | h
    · exact hx _ h heq
    exact hx _ h heq.symm
  have hun : (Finset.univ : Finset V).Nonempty := ⟨q.1,Finset.mem_univ _⟩
  obtain ⟨l, _, hmin⟩ := Finset.univ.exists_min_image r hun
  obtain ⟨u, _, hmaxr⟩ := Finset.univ.exists_max_image r hun
  have missing : ¬∀ i, i = l ∨ i = u := fun h => h3 ⟨l,u,h⟩
  push_neg at missing
  obtain ⟨k,hkl,hku⟩ := missing
  have hl : r l < r k :=
    lt_of_le_of_ne (hmin k (Finset.mem_univ _)) (fun h => hkl (inj h.symm))
  have hu : r k < r u :=
    lt_of_le_of_ne (hmaxr k (Finset.mem_univ _)) (fun h => hku (inj h))
  exact ⟨e,r,l,k,u,he,hd,hl,hu⟩

omit [Fintype F] in
private lemma strict_direction
    {I J : Type*} {α : I → (V → E) →L[ℝ] ℝ} {d : I → (V → E) →L[ℝ] E}
    {β : J → (V → E) →L[ℝ] ℝ} {S : Finset I} {W : Finset J}
    (covers : ∀ i j, i ≠ j → (i,j) ∈ T ∨ (j,i) ∈ T)
    (hmax : ∃ δ : ℝ, 0 < δ ∧ ∀ z : V → E, ‖z‖ < δ →
      Contact.Feasible α d β S W z 0 → Distance.shift T P z ≤ Distance.score T P)
    {v : V → E} (hv : Contact.Cone α β S W v)
    (ha : ∀ i j, ⟪P i - P j, v i - v j⟫ = 0) {k l : V} (hne : v k ≠ v l) :
    False := by
  obtain ⟨δ,hδ,h⟩ := hmax
  let t := δ / (‖v‖ + 1)
  have hvp : 0 < ‖v‖ + 1 := by positivity
  have htpos : 0 < t := div_pos hδ hvp
  have hb : ‖t • v‖ < δ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
    exact (mul_lt_mul_of_pos_left (lt_add_one _) htpos).trans_eq (div_mul_cancel₀ _ hvp.ne')
  apply (h _ hb (hv.ray d htpos.le)).not_gt
  apply Distance.score_grows covers
  · intro i j
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, real_inner_smul_right, ha, mul_zero]
  refine ⟨k, l, ?_⟩
  rw [Pi.smul_apply, Pi.smul_apply]
  exact (smul_right_injective E htpos.ne').ne hne

/-- With at least three labels, a weak local score maximum is noncollinear. -/
theorem noncollinear_of_max
    (hp : RealFeas n b s P 0)
    (inside : ∀ p e : E, e ≠ 0 → ∃ y, (∀ f, b f ≤ ⟪n f,y⟫) ∧ ¬∃ t : ℝ, y-p = t • e)
    (hx : ∀ e ∈ T, P e.1 ≠ P e.2) (ht : T.Nonempty)
    (covers : ∀ i j, i ≠ j → (i,j) ∈ T ∨ (j,i) ∈ T)
    (hmax : ∃ δ : ℝ, 0 < δ ∧ ∀ z : V → E, ‖z‖ < δ →
      Contact.Feasible (A P) D (B n) (pairs (active P n b s))
        (walls (active P n b s)) z 0 → Distance.shift T P z ≤ Distance.score T P)
    (h3 : ¬∃ a b : V, ∀ i, i = a ∨ i = b) :
    Parallel.Noncollinear P := by
  classical
  by_contra hc
  obtain ⟨e,r,l,k,u,he,hd,hl,hu⟩ := interior_label hx ht covers h3 hc
  obtain ⟨v,hv,ha,hne⟩ := improving_velocity hd hp inside he hl hu
  exact strict_direction covers hmax hv ha hne

/-- Negative first variation follows from weak local optimality for the
    actual finite-site model, including the two-site case. -/
theorem negative_of_max
    (hp : RealFeas n b s P 0)
    (inside : ∀ p e : E, e ≠ 0 → ∃ y, (∀ f, b f ≤ ⟪n f,y⟫) ∧ ¬∃ t : ℝ, y-p = t • e)
    (hx : ∀ e ∈ T, P e.1 ≠ P e.2) (ht : T.Nonempty)
    (covers : ∀ i j, i ≠ j → (i,j) ∈ T ∨ (j,i) ∈ T)
    (hmax : ∃ δ : ℝ, 0 < δ ∧ ∀ z : V → E, ‖z‖ < δ →
      Contact.Feasible (A P) D (B n) (pairs (active P n b s))
        (walls (active P n b s)) z 0 → Distance.shift T P z ≤ Distance.score T P) :
    ∀ v, Contact.Cone (A P) (B n) (pairs (active P n b s))
      (walls (active P n b s)) v → v ≠ 0 → Distance.gradient T P v < 0 := by
  refine Distance.negative_of_local_max hx ht covers ?_ ?_ ?_ hmax
  · intro u hu
    by_cases h2 : ∃ a b : V, ∀ i, i = a ∨ i = b
    · obtain ⟨a,d,had⟩ := h2
      exact Parallel.two_labels had hu
    exact Parallel.homothety (noncollinear_of_max hp inside hx ht covers hmax h2) hu
  · intro u hall e _
    rw [A_apply]
    exact mul_nonneg (by norm_num) (hall _ _)
  · intro w _
    exact ⟨w.1, fun u v h => by rw [B_apply, B_apply, h]⟩


omit [Fintype F] [Fintype V] in
/-- Three feasible points forming a triangle certify the container condition. -/
theorem inside_of_triangle {a c d : E}
    (ha : ∀ f, b f ≤ ⟪n f,a⟫) (hc : ∀ f, b f ≤ ⟪n f,c⟫)
    (hd : ∀ f, b f ≤ ⟪n f,d⟫) (hi : LinearIndependent ℝ ![c-a,d-a]) :
    ∀ p e : E, e ≠ 0 → ∃ y, (∀ f, b f ≤ ⟪n f,y⟫) ∧ ¬∃ t : ℝ, y-p = t • e := by
  intro p e _
  by_contra hm
  have line (y : E) (hy : ∀ f, b f ≤ ⟪n f,y⟫) : ∃ t : ℝ, y-p = t • e :=
    not_not.mp fun h => hm ⟨y, hy, h⟩
  obtain ⟨r,hr⟩ := line a ha
  obtain ⟨s,hs⟩ := line c hc
  obtain ⟨t,ht⟩ := line d hd
  have h₁ : c - a = (s-r) • e := by rw [sub_smul, ← hs, ← hr, sub_sub_sub_cancel_right]
  have h₂ : d - a = (t-r) • e := by rw [sub_smul, ← ht, ← hr, sub_sub_sub_cancel_right]
  obtain ⟨hne, h⟩ := linearIndependent_fin2.mp hi
  have htr : t-r ≠ 0 := by
    intro hz
    exact hne (h₂.trans (by rw [hz, zero_smul]))
  apply h ((s-r)/(t-r))
  change ((s-r)/(t-r)) • (d-a) = c-a
  rw [h₂, h₁, smul_smul, div_mul_cancel₀ _ htr]

/-- Linear loss for every local maximum on the full squared-separation
    fibre. Inactive inequalities are restored by the local chart. -/
theorem sharpness_of_max [FiniteDimensional ℝ E]
    (hp : RealFeas n b s P 0)
    (inside : ∀ p e : E, e ≠ 0 → ∃ y, (∀ f, b f ≤ ⟪n f,y⟫) ∧ ¬∃ t : ℝ, y-p = t • e)
    (hx : ∀ e ∈ T, P e.1 ≠ P e.2) (ht : T.Nonempty)
    (covers : ∀ i j, i ≠ j → (i,j) ∈ T ∨ (j,i) ∈ T)
    (hmax : ∃ δ : ℝ, 0 < δ ∧ ∀ z : V → E, ‖z‖ < δ →
      RealFeas n b s (P + z) 0 → Distance.score T (P + z) ≤ Distance.score T P) :
    ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ z : V → E, ‖z‖ < δ →
      RealFeas n b s (P + z) 0 →
        c * ‖z‖ ≤ Distance.score T P - Distance.score T (P + z) := by
  obtain ⟨r,hr,h⟩ := hmax
  obtain ⟨ρ,hρ,chart⟩ := local_chart P n b s hp
  have hneg := negative_of_max hp inside hx ht covers
    ⟨min r ρ, lt_min hr hρ, fun z hz hf =>
      h _ (lt_min_iff.mp hz).1 ((chart z 0 (lt_min_iff.mp hz).2 le_rfl hρ).mp hf)⟩
  obtain ⟨c,hc,δ,hδ,hs⟩ := Contact.sharpness D hneg (Distance.derivative hx)
  refine ⟨c,hc,δ,hδ,?_⟩
  intro z hz hf
  simpa only [Distance.shift, add_zero] using
    hs z hz (active_of_real P n b s hf)

end Separation.Geometry


