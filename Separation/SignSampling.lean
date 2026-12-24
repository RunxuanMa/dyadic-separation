import Separation.RootPatterns

/-! # Sampling points, bounded gaps and both unbounded tails -/
noncomputable section
namespace Separation.Signs
open Polynomial Filter Real Set
open scoped Classical
variable {A I B : Type} [CommRing A]

lemma gap {p : ℝ[X]} (hp : p ≠ 0)
    {g : ℝ → B} {L R : B} (hl : ∀ᶠ x in atBot, g x = L) (hr : ∀ᶠ x in atTop, g x = R)
    (hc : ∀ U : Set ℝ, IsPreconnected U → (∀ x ∈ U, p.eval x ≠ 0) →
      ∀ x ∈ U, ∀ y ∈ U, g x = g y) (z : ℝ) :
    L = g z ∨ R = g z ∨ (∃ y ∈ rootsOf p, g y = g z) ∨
      ∃ y ∈ rootsOf (derivative p), g y = g z := by
  by_cases hz : p.eval z = 0
  · exact .inr (.inr (.inl ⟨z,(mem hp).mpr hz,rfl⟩))
  let l := (rootsOf p).filter (· < z)
  let r := (rootsOf p).filter (z < ·)
  by_cases h : l.Nonempty
  case neg =>
    left
    obtain ⟨t,ht,ht'⟩ := (hl.and (eventually_lt_atBot z)).exists
    have hn : ∀ x ∈ Iic z, p.eval x ≠ 0 := by
      intro x hx he
      exact h ⟨x,Finset.mem_filter.mpr ⟨(mem hp).mpr he,lt_of_le_of_ne hx
        (fun e => hz (e ▸ he))⟩⟩
    exact ht.symm.trans (hc _ isPreconnected_Iic hn t ht'.le z (le_refl z))
  right
  by_cases k : r.Nonempty
  case neg =>
    left
    obtain ⟨t,ht,ht'⟩ := (hr.and (eventually_gt_atTop z)).exists
    have hn : ∀ x ∈ Ici z, p.eval x ≠ 0 := by
      intro x hx he
      exact k ⟨x,Finset.mem_filter.mpr ⟨(mem hp).mpr he,lt_of_le_of_ne hx
        (fun e => hz (e.symm ▸ he))⟩⟩
    exact ht.symm.trans (hc _ isPreconnected_Ici hn t ht'.le z (le_refl z))
  right; right
  let a := l.max' h
  let b := r.min' k
  have ha : a ∈ rootsOf p ∧ a < z := Finset.mem_filter.mp (l.max'_mem h)
  have hb : b ∈ rootsOf p ∧ z < b := Finset.mem_filter.mp (r.min'_mem k)
  have hn : ∀ x ∈ Ioo a b, p.eval x ≠ 0 := by
    intro x hx he
    rcases lt_trichotomy x z with ht|rfl|ht
    · exact hx.1.not_ge (l.le_max' x (Finset.mem_filter.mpr ⟨(mem hp).mpr he,ht⟩))
    · exact hz he
    exact hx.2.not_ge (r.min'_le x (Finset.mem_filter.mpr ⟨(mem hp).mpr he,ht⟩))
  have hd : derivative p ≠ 0 := (derivative_right hp ((mem hp).mp ha.1)).1
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_zero (ha.2.trans hb.2)
    p.differentiable.continuous.continuousOn
    (((mem hp).mp ha.1).trans ((mem hp).mp hb.1).symm) (fun t _ => p.hasDerivAt t)
  exact ⟨y,(mem hd).mpr he,hc _ isPreconnected_Ioo hn y hy z ⟨ha.2,hb.2⟩⟩

lemma Tests.pi [Finite I] {g : (A →+* ℝ) → I → B}
    (h : ∀ i, Tests (fun x => g x i)) : Tests g := by
  letI := Fintype.ofFinite I
  choose S hS using h
  refine ⟨Finset.univ.biUnion S,fun x y h => funext fun i => hS i x y ?_⟩
  exact fun a ha => h a (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,ha⟩)

variable [Fintype I] (f : I → A[X]) (x : A →+* ℝ)

def used (x : A →+* ℝ) := Finset.univ.filter (fun i => (f i).map x ≠ 0)
def plusPat (x : A →+* ℝ) := fun i => 0 < plus ((f i).map x)
def minusPat (x : A →+* ℝ) := fun i => 0 < minus ((f i).map x)

lemma id_sign (t : ℝ) : (0 < t) = (0 < sign t) := by
  rcases lt_trichotomy t 0 with h|rfl|h
  · norm_num [h.not_gt,sign_of_neg h]
  · simp
  simp [h,sign_of_pos h]

lemma pattern_top : ∀ᶠ t in atTop, pattern f x t = plusPat f x := by
  have h : ∀ᶠ t in atTop, ∀ i, sign (((f i).map x).eval t) = plus ((f i).map x) :=
    eventually_all.mpr fun _ => tail _
  exact h.mono fun _ e => funext fun i => (id_sign _).trans (congrArg (0 < ·) (e i))

lemma pattern_bot : ∀ᶠ t in atBot, pattern f x t = minusPat f x := by
  have h : ∀ᶠ t in atBot, ∀ i, sign (((f i).map x).eval t) = minus ((f i).map x) :=
    eventually_all.mpr fun _ => left_tail _
  exact h.mono fun _ e => funext fun i => (id_sign _).trans (congrArg (0 < ·) (e i))

lemma samples (r : I → Prop) :
    let p := ∏ i ∈ used f x, f i
    (∃ t, pattern f x t = r) ↔
      minusPat f x = r ∨ plusPat f x = r ∨ (∃ t ∈ rootsOf (p.map x), pattern f x t = r) ∨
        ∃ t ∈ rootsOf ((derivative p).map x), pattern f x t = r := by
  intro p
  have he : p.map x = ∏ i ∈ used f x, (f i).map x := Polynomial.map_prod _ _ _
  have hp : p.map x ≠ 0 := by
    rw [he,Finset.prod_ne_zero_iff]
    exact fun _ hi => (Finset.mem_filter.mp hi).2
  rw [← derivative_map]
  constructor
  · rintro ⟨t,rfl⟩
    refine gap hp (pattern_bot f x) (pattern_top f x) ?_ t
    intro U hu hn a ha b hb
    funext i
    by_cases h : (f i).map x = 0
    · simp [pattern,h]
    have hk : ∀ t ∈ U, ((f i).map x).eval t ≠ 0 := by
      intro t ht hg
      apply hn t ht
      rw [he,eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩) hg
    have hk' : ∀ a ∈ U, ∀ b ∈ U, 0 < ((f i).map x).eval a → 0 < ((f i).map x).eval b := by
      intro a ha b hb hg
      by_contra! hl
      obtain ⟨t,ht,hz⟩ := hu.intermediate_value hb ha
        ((f i).map x).differentiable.continuous.continuousOn ⟨hl,hg.le⟩
      exact hk t ht hz
    exact propext ⟨hk' a ha b hb,hk' b hb a ha⟩
  rintro (rfl|rfl|⟨t,_,ht⟩|⟨t,_,ht⟩)
  · exact (pattern_bot f x).exists
  · exact (pattern_top f x).exists
  · exact ⟨t,ht⟩
  exact ⟨t,ht⟩


lemma usedTest : Tests (used f) := by
  have h : Tests (fun x : A →+* ℝ => fun i => (f i).map x = 0) :=
    Tests.pi fun i => polyZero (f i)
  apply h.of_eq
  intro x y e
  ext i
  have hi := congrFun e i
  simp only [used,Finset.mem_filter,ne_eq,hi]

lemma patternTest (r : I → Prop) : Tests (fun x => ∃ t, pattern f x t = r) := by
  have L : Tests (minusPat f) :=
    Tests.pi fun i => (minusTest (f i)).of_eq fun _ _ he => congrArg (0 < ·) he
  have R : Tests (plusPat f) :=
    Tests.pi fun i => (plusTest (f i)).of_eq fun _ _ he => congrArg (0 < ·) he
  let P (S : Finset I) := ∏ i ∈ S, f i
  let G (S : Finset I) (x : A →+* ℝ) :=
    ((∃ t ∈ rootsOf ((P S).map x), pattern f x t = r),
      (∃ t ∈ rootsOf ((derivative (P S)).map x), pattern f x t = r))
  have h : Tests (fun x => fun S => G S x) :=
    Tests.pi fun S => (rootTest (P S) f r).pair (rootTest (derivative (P S)) f r)
  apply (((usedTest f).pair (L.pair R)).pair h).of_eq
  intro x y e
  obtain ⟨he,hg⟩ := Prod.mk.inj e
  obtain ⟨hu,hk⟩ := Prod.mk.inj he
  obtain ⟨hl,hr⟩ := Prod.mk.inj hk
  obtain ⟨h1,h2⟩ := Prod.mk.inj (congrFun hg (used f y))
  rw [propext (samples f x r),propext (samples f y r)]
  rw [hu,hl,hr]
  exact congrArg (fun u => _ ∨ _ ∨ u) (congrArg₂ Or h1 h2)

theorem all_patterns : Tests (fun x => Set.range (pattern f x)) := by
  exact Tests.pi (fun r => patternTest f r)

end Separation.Signs
