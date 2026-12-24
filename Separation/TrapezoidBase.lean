import Separation.SquareGrowth

/-! # Three labels in the rational trapezoid -/
noncomputable section
namespace Separation.Trapezoid
open Geometry Distance Square Filter Topology
open scoped Classical


def pt (a b : ℝ) : Plane := WithLp.toLp 2 ![a,b]
@[simp] lemma pt0 (a b : ℝ) : pt a b 0 = a := rfl
@[simp] lemma pt1 (a b : ℝ) : pt a b 1 = b := rfl
abbrev Triple := Fin 3 → Plane
def base : Triple := ![pt 0 0,pt 1 0,pt 0 1]
@[simp] lemma base0 : base 0 = pt 0 0 := rfl
@[simp] lemma base1 : base 1 = pt 1 0 := rfl
@[simp] lemma base2 : base 2 = pt 0 1 := rfl
def InTrap (p : Plane) := Inside p ∧ p 0 + p 1 / 2 ≤ 1
def feasible (t : ℝ) (x : Triple) :=
  (∀ i, InTrap (x i)) ∧ ∀ i j, i ≠ j → t ≤ ‖x i - x j‖
def total (x : Triple) := score (allPairs (Fin 3)) x / 2
def optimum (t : ℝ) := sSup (total '' {x | feasible t x})
def Orbit (x y : Triple) := ∃ e : Equiv.Perm (Fin 3), x = y ∘ e
def Optimal (t : ℝ) (y : Triple) :=
  feasible t y ∧ ∀ x, feasible t x → total y ≤ total x → Orbit x y

variable {x : Triple} {t h : ℝ} {p q r : Plane}


lemma norm_sub (p q : Plane) : ‖p-q‖^2 = (p 0-q 0)^2+(p 1-q 1)^2 := norm_eq (p-q)
lemma len (p q : Plane) : ‖p-q‖ = Real.sqrt ((p 0-q 0)^2+(p 1-q 1)^2) := by
  rw [← norm_sub,Real.sqrt_sq (norm_nonneg _)]

lemma per (x : Triple) : total x = ‖x 0-x 1‖ + ‖x 0-x 2‖ + ‖x 1-x 2‖ := by
  have h (f : Fin 3 → ℝ) : ∑ i, f i = f 0 + (f 1 + f 2) := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_two]
    rfl
  rw [total,score_all]
  simp only [h,sub_self,norm_zero,zero_add,add_zero]
  rw [norm_sub_rev (x 1) (x 0),norm_sub_rev (x 2) (x 0),norm_sub_rev (x 2) (x 1)]
  ring

lemma base_score : total base = 2+Real.sqrt 2 := by
  rw [per]
  norm_num [len]

lemma reindex (x : Triple) (e : Equiv.Perm (Fin 3)) : total (x ∘ e) = total x := by
  rw [total,total,score_all,score_all]
  have hr (i : Fin 3) : ∑ j, ‖x (e i) - x (e j)‖ = ∑ j, ‖x (e i) - x j‖ :=
    Equiv.sum_comp e (fun j => ‖x (e i) - x j‖)
  simp only [Function.comp_apply,hr]
  exact congrArg (· / 2) (Equiv.sum_comp e (fun i => ∑ j, ‖x i-x j‖))

lemma Optimal.value (ho : Optimal t x) : optimum t = total x := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨x,ho.1,rfl⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  by_contra! h
  obtain ⟨e,rfl⟩ := ho.2 y hy h.le
  exact h.ne (reindex _ _).symm

lemma feasible_three (hi : ∀ i, InTrap (x i))
    (a : t ≤ ‖x 0-x 1‖) (b : t ≤ ‖x 0-x 2‖) (c : t ≤ ‖x 1-x 2‖) : feasible t x := by
  refine ⟨hi,?_⟩
  intro i j h
  fin_cases i <;> fin_cases j <;> first | exact a | exact b | exact c | exact (h rfl).elim |
    (rw [norm_sub_rev];first | exact a | exact b | exact c)

lemma base_feasible (h : t ≤ 1) : feasible t base := by
  apply feasible_three
  · intro i
    fin_cases i <;> constructor
    all_goals first | (intro j;fin_cases j <;> norm_num [base,pt]) | norm_num [base,pt]
  all_goals apply h.trans;norm_num [len]


lemma far (hp : Corner p) (hq : Corner q) (hl : 1 < ‖p-q‖) :
    ‖p-q‖ = Real.sqrt 2 ∧ ∀ a, q a = 1 - p a := by
  have h : gap p q 0 = 1 ∧ gap p q 1 = 1 := by
    rw [radius_eq] at hl
    rcases gap_bit hp hq 0 with h|h <;> rcases gap_bit hp hq 1 with k|k <;>
      (norm_num [radius,h,k] at hl <;> simp [h,k])
  constructor
  · rw [radius_eq,h.1,h.2]
    norm_num [radius]
  intro a
  have hz : gap p q a = 1 := by fin_cases a;exact h.1;exact h.2
  rcases hp a with ha|ha <;> rcases hq a with hb|hb <;>
    (norm_num [gap,ha,hb] at hz <;> norm_num [ha,hb])

lemma sum_bound (hp : Corner p) (hq : Corner q) (hr : Corner r) :
    ‖p-q‖ + ‖p-r‖ + ‖q-r‖ ≤ 2+Real.sqrt 2 := by
  have h (u v w : Plane) (hu : Corner u) (hv : Corner v) (hw : Corner w)
      (h1 : 1 < ‖u-v‖) (h2 : 1 < ‖u-w‖) :
      ‖u-v‖ + ‖u-w‖ + ‖v-w‖ ≤ 2+Real.sqrt 2 := by
    obtain ⟨h1,hv'⟩ := far hu hv h1
    obtain ⟨h2,hw'⟩ := far hu hw h2
    have he : v = w := by ext a;rw [hv',hw']
    rw [h1,h2,he,sub_self,norm_zero]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have lo : 1 ≤ Real.sqrt 2 := by norm_num [Real.le_sqrt]
  rcases le_or_gt ‖p-q‖ 1 with h1|h1 <;> rcases le_or_gt ‖p-r‖ 1 with h2|h2
  · rcases le_or_gt ‖q-r‖ 1 with h3|h3
    · linarith
    linarith [(far hq hr h3).1]
  · rcases le_or_gt ‖q-r‖ 1 with h3|h3
    · linarith [(far hp hr h2).1]
    rw [norm_sub_rev p r] at h2 ⊢
    rw [norm_sub_rev q r] at h3 ⊢
    linarith [h r p q hr hp hq h2 h3]
  · rcases le_or_gt ‖q-r‖ 1 with h3|h3
    · linarith [(far hp hq h1).1]
    rw [norm_sub_rev p q] at h1 ⊢
    linarith [h q p r hq hp hr h1 h3]
  exact h p q r hp hq hr h1 h2

lemma identify (hp : Corner p) (ht : InTrap p) : ∃ i, p = base i := by
  have he {a b} (h0 : p 0 = a) (h1 : p 1 = b) : p = pt a b := by
    ext i
    fin_cases i
    exact h0
    exact h1
  rcases hp 0 with h0|h0 <;> rcases hp 1 with h1|h1
  · exact ⟨0,he h0 h1⟩
  · exact ⟨2,he h0 h1⟩
  · exact ⟨1,he h0 h1⟩
  linarith [ht.2]

lemma square_bound (hx : ∀ i, InTrap (x i)) :
    total x ≤ total base ∧ (total base ≤ total x → ∀ i, Corner (x i)) := by
  let H := zero_eligible (Fin 3) (by decide)
  have h0 : x ∈ levelAt N B 0 := ⟨by simp,fun i => inside_iff.mp (hx i).1⟩
  obtain ⟨z,hz,he⟩ := (attained (allPairs (Fin 3)) H.compact ⟨x,h0⟩).1
  have hc := corners H (x := z) ⟨hz,he⟩
  have hu : total z ≤ total base := by
    rw [per,base_score]
    exact sum_bound (hc _) (hc _) (hc _)
  have hl : score (allPairs (Fin 3)) x ≤ score (allPairs (Fin 3)) z :=
    (H.max h0).trans he.ge
  unfold total at *
  refine ⟨by linarith,fun hh => corners H ⟨h0,?_⟩⟩
  exact (show score (allPairs (Fin 3)) x = score (allPairs (Fin 3)) z by linarith).trans he

theorem plateau (ht : t ≤ 1) (hp : 0 < t) : Optimal t base := by
  refine ⟨base_feasible ht,fun x hx h => ?_⟩
  choose f hf using fun i => identify ((square_bound hx.1).2 h i) (hx.1 i)
  have hi : Function.Injective f := by
    intro i j he
    by_contra hn
    have hh := hx.2 i j hn
    rw [hf i,hf j,he,sub_self,norm_zero] at hh
    exact hp.not_ge hh
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),funext hf⟩

end Separation.Trapezoid
