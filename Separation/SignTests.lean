import Separation.CauchyIndex

/-! # Finite coefficient tests for Tarski queries
The coefficient ring need not be an integral domain. All exceptional fibers with
a vanishing leading coefficient are handled by induction on the formal degree. -/
noncomputable section
namespace Separation.Signs
open Polynomial Real
open scoped Classical
variable {A : Type} [CommRing A] {B D : Type}

/-- Determination by a single finite list of polynomial sign tests. -/
def Tests (f : (A →+* ℝ) → B) : Prop :=
  ∃ S : Finset A, ∀ x y : A →+* ℝ, (∀ i ∈ S, sign (x i) = sign (y i)) → f x = f y

lemma Tests.const (b : B) : Tests (A := A) (fun _ => b) :=
  ⟨∅,fun _ _ _ => rfl⟩

lemma Tests.atom (a : A) : Tests (fun x : A →+* ℝ => sign (x a)) :=
  ⟨{a}, fun _ _ h => h a (by simp)⟩

lemma Tests.of_eq {f : (A →+* ℝ) → B} (h : Tests f) {g : (A →+* ℝ) → D}
    (he : ∀ x y, f x = f y → g x = g y) : Tests g := by
  obtain ⟨S,hS⟩ := h
  exact ⟨S,fun x y h => he x y (hS x y h)⟩

lemma Tests.pair {f : (A →+* ℝ) → B} {g : (A →+* ℝ) → D} (h : Tests f) (k : Tests g) :
    Tests (fun x => (f x,g x)) := by
  obtain ⟨S,hS⟩ := h
  obtain ⟨U,hU⟩ := k
  exact ⟨S ∪ U,fun x y e => Prod.ext (hS x y fun a ha => e a (Finset.mem_union_left _ ha))
    (hU x y fun a ha => e a (Finset.mem_union_right _ ha))⟩

lemma Tests.cases (P : (A →+* ℝ) → Prop) (hd : Tests P)
    {g h : (A →+* ℝ) → B} (hg : Tests g) (hh : Tests h)
    {f : (A →+* ℝ) → B} (ht : ∀ x, P x → f x = g x) (hf : ∀ x, ¬ P x → f x = h x) :
    Tests f := by
  apply (hd.pair (hg.pair hh)).of_eq
  intro x y he
  simp only [Prod.mk.injEq] at he
  by_cases hx : P x
  · rw [ht x hx,ht y (he.1.mp hx),he.2.1]
  rw [hf x hx,hf y (mt he.1.mpr hx),he.2.2]

lemma zeroTest (a : A) : Tests (fun x : A →+* ℝ => x a = 0) := by
  apply (Tests.atom a).of_eq
  intro x y e
  rw [← sign_eq_zero_iff,e,sign_eq_zero_iff]

lemma dropLead {p : A[X]} {x : A →+* ℝ} (h : x p.leadingCoeff = 0) :
    p.map x = p.eraseLead.map x := by
  have e := congrArg (Polynomial.map x) (eraseLead_add_C_mul_X_pow p)
  simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,h,map_zero,zero_mul,add_zero] using e.symm

lemma plusTest (p : A[X]) : Tests (fun x : A →+* ℝ => plus (p.map x)) := by
  induction h : p.degree using WellFoundedLT.induction generalizing p with
  | ind n ih =>
    subst n
    by_cases hp : p = 0
    · subst p
      simp only [Polynomial.map_zero]
      exact Tests.const _
    apply Tests.cases _ (zeroTest p.leadingCoeff) (ih _ (degree_eraseLead_lt hp) _ rfl)
      (Tests.atom p.leadingCoeff)
    · intro x h
      rw [dropLead h]
    intro x h
    rw [plus,leadingCoeff_map_of_leadingCoeff_ne_zero x h]

lemma minusTest (p : A[X]) : Tests (fun x : A →+* ℝ => minus (p.map x)) := by
  simpa [map_comp,minus] using plusTest (p.comp (-X))

lemma polyZero (p : A[X]) : Tests (fun x : A →+* ℝ => p.map x = 0) := by
  apply (plusTest p).of_eq
  intro x y h
  simp only [plus] at h
  rw [← leadingCoeff_eq_zero,← sign_eq_zero_iff,h,sign_eq_zero_iff,leadingCoeff_eq_zero]

def size (p : A[X]) : ℕ := if p = 0 then 0 else p.natDegree+1

lemma size_lt {p q : A[X]} (h : p.degree < q.degree) : size p < size q := by
  have hq : q ≠ 0 := fun he => by simp [he] at h
  rw [size,size,if_neg hq]
  split
  · omega
  exact Nat.succ_lt_succ (natDegree_lt_natDegree (by assumption) h)

def cancel (p q : A[X]) : A[X] :=
  C (p.leadingCoeff ^ 2) * q - C (p.leadingCoeff * q.leadingCoeff) *
      (p * X^(q.natDegree-p.natDegree))

lemma cancel_lt {p q : A[X]} (hq : q ≠ 0) (hd : p.natDegree ≤ q.natDegree) :
    size (cancel p q) < size q := by
  apply size_lt
  rw [degree_eq_natDegree hq,degree_lt_iff_coeff_zero]
  intro m hm
  rw [cancel,coeff_sub,coeff_C_mul,coeff_C_mul]
  rcases hm.eq_or_lt with hl|hl
  · subst m
    have h : (p * X^(q.natDegree-p.natDegree)).coeff q.natDegree = p.leadingCoeff := by
      simpa only [Nat.add_sub_of_le hd] using coeff_mul_X_pow p (q.natDegree-p.natDegree) p.natDegree
    rw [h,← leadingCoeff]
    ring
  have h : (p * X^(q.natDegree-p.natDegree)).natDegree ≤ q.natDegree := by
    apply natDegree_mul_le.trans
    have := natDegree_X_pow_le (R := A) (n := q.natDegree-p.natDegree)
    omega
  rw [coeff_eq_zero_of_natDegree_lt hl,coeff_eq_zero_of_natDegree_lt (h.trans_lt hl)]
  ring

lemma cancel_ok (p q : A[X]) (x : A →+* ℝ) (hx : x p.leadingCoeff ≠ 0) :
    idx (p.map x) (q.map x) = idx (p.map x) ((cancel p q).map x) := by
  symm
  apply adjust (t := -(C (x (p.leadingCoeff * q.leadingCoeff)) *
    X^(q.natDegree-p.natDegree))) (sq_pos_of_ne_zero hx)
  simp [cancel]
  ring


theorem indexTest (p q : A[X]) : Tests (fun x : A →+* ℝ => idx (p.map x) (q.map x)) := by
  induction n : size p + size q using Nat.strong_induction_on generalizing p q with
  | h m ih =>
    subst m
    by_cases hp : p = 0
    · subst p
      simp only [Polynomial.map_zero,idx,rootsOf,roots_zero,Multiset.toFinset_zero,Finset.sum_empty]
      exact Tests.const _
    by_cases hq : q = 0
    · subst q
      simp [idx,weight,pole]
      exact Tests.const _
    have dp := ih _ (Nat.add_lt_add_right (size_lt (degree_eraseLead_lt hp)) (size q))
      p.eraseLead q rfl
    have dq := ih _ (Nat.add_lt_add_left (size_lt (degree_eraseLead_lt hq)) (size p))
      p q.eraseLead rfl
    have hh : ∃ f : (A →+* ℝ) → ℝ, Tests f ∧ ∀ x, x p.leadingCoeff ≠ 0 →
        x q.leadingCoeff ≠ 0 → idx (p.map x) (q.map x) = f x := by
      rcases le_total p.natDegree q.natDegree with h|h
      · exact ⟨_,ih _ (Nat.add_lt_add_left (cancel_lt hq h) (size p)) p (cancel p q) rfl,
          fun x hx _ => cancel_ok p q x hx⟩
      have hl : size q + size (cancel q p) < size p + size q := by
        have := cancel_lt hp h
        omega
      have hh := ih _ hl q (cancel q p) rfl
      let f (x : A →+* ℝ) := plus ((p*q).map x) - minus ((p*q).map x) -
        idx (q.map x) ((cancel q p).map x)
      refine ⟨f,?_,?_⟩
      · apply ((plusTest (p*q)).pair ((minusTest (p*q)).pair hh)).of_eq
        intro x y e
        simp only [Prod.mk.injEq] at e
        unfold f
        rw [e.1,e.2.1,e.2.2]
      intro x hx hy
      have hp' : p.map x ≠ 0 := leadingCoeff_ne_zero.mp
        ((leadingCoeff_map_of_leadingCoeff_ne_zero x hx).trans_ne hx)
      have hq' : q.map x ≠ 0 := leadingCoeff_ne_zero.mp
        ((leadingCoeff_map_of_leadingCoeff_ne_zero x hy).trans_ne hy)
      unfold f
      rw [Polynomial.map_mul,← cancel_ok q p x hy]
      exact eq_sub_of_add_eq (reciprocity hp' hq')
    obtain ⟨f,hf,he⟩ := hh
    apply (((zeroTest p.leadingCoeff).pair (zeroTest q.leadingCoeff)).pair
      (dp.pair (dq.pair hf))).of_eq
    intro x y e
    simp only [Prod.mk.injEq] at e
    by_cases hx : x p.leadingCoeff = 0
    · rw [dropLead hx,dropLead (e.1.1.mp hx)]
      exact e.2.1
    by_cases hy : x q.leadingCoeff = 0
    · rw [dropLead hy,dropLead (e.1.2.mp hy)]
      exact e.2.2.1
    rw [he x hx hy,he y (mt e.1.1.mpr hx) (mt e.1.2.mpr hy),e.2.2.2]

theorem queryTest (p q : A[X]) : Tests (fun x : A →+* ℝ => query (p.map x) (q.map x)) := by
  apply (indexTest p (derivative p * q)).of_eq
  intro x y h
  rw [Polynomial.map_mul,Polynomial.map_mul,← derivative_map,← derivative_map,
    sturm_tarski,sturm_tarski] at h
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) h

end Separation.Signs
