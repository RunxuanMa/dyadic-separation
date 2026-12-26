import Separation.JumpPeriod
import Separation.JumpTransport

/-! # The full uniform grid as a marginal of a finite matching -/
noncomputable section
namespace Separation.Square.JumpPeriod
open Jump JumpWeights Finset
open scoped Classical
variable {m : ℕ} {t : ℝ} {P : Finset Plane}

lemma bad_card (ht : 0 < t) :
    ((univ.filter (fun i : Cell m => ¬safe t i)).card:ℝ) ≤
      4*t*(m:ℝ)^2 + 2*m := by
  let k := ⌊(m:ℝ)-2*t*m⌋₊
  have hkm : k ≤ m := Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
  let e (i : Cell k) : Cell m := fun a => Fin.castLE hkm (i a)
  have hi : Function.Injective e := by
    intro i j h
    funext a
    exact Fin.ext (congrArg (Fin.val (n := m)) (congrFun h a))
  have hs (i : Cell k) : safe t (e i) := by
    intro a
    have hk : 0 < k := Nat.zero_lt_of_lt (i a).isLt
    have hk' : 0 ≤ (m:ℝ)-2*t*m := by
      by_contra! h
      exact hk.ne' (Nat.floor_of_nonpos h.le)
    have hh : ((i a).val:ℝ)+1 ≤ k := by exact_mod_cast (i a).isLt
    exact hh.trans (Nat.floor_le hk')
  have he : Disjoint (univ.filter (fun i : Cell m => ¬safe t i)) (univ.image e) := by
    apply disjoint_left.mpr
    intro i h hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hu
    exact (mem_filter.mp h).2 (hs j)
  have hc := card_le_univ ((univ.filter (fun i : Cell m => ¬safe t i)) ∪ univ.image e)
  rw [card_union_of_disjoint he, card_image_of_injective _ hi, card_univ,card_cell,card_cell] at hc
  have hr : ((univ.filter (fun i : Cell m => ¬safe t i)).card:ℝ) + (k:ℝ)^2 ≤ (m:ℝ)^2 :=
    by exact_mod_cast hc
  have hl : (m:ℝ)-2*t*m < k+1 := Nat.lt_floor_add_one _
  linarith only [hr, mul_le_mul_of_nonneg_right hl.le (Nat.cast_nonneg (α := ℝ) m),
    sq_nonneg ((m:ℝ)-k)]

lemma match_phase (ht : 0 < t) (hm : 0 < m) (hp : Pack t P)
    (hmax : ∀ Q, Pack t Q → Q.card ≤ P.card) (s : Cell m) :
    ∃ e : Equiv.Perm P, ∀ i : P,
      ‖(e i).val-grid m (s+code ht hm i.val (hp.1 _ i.property))‖ ≤
        5*t+2/(m:ℝ) + 2*(if ¬ safe t (s+code ht hm i.val (hp.1 _ i.property)) then 1 else 0) := by
  let k (i : P) := code ht hm i.val (hp.1 _ i.property)
  let D := univ.filter fun i : P => ¬ safe t (s+k i)
  have hs (i : P) (hi : i ∉ D) : safe t (s+k i) := by simpa [D] using hi
  obtain ⟨f,hf,hr⟩ := representatives ht hp hmax (by simp : Fintype.card P ≤ P.card) D
    (fun i => shift t s i.val)
    (fun i hi => (shift_control ht hm (hp.1 _ i.property) s (hs i hi)).1)
    (fun i _ j _ hij => shift_apart ht (hp.1 _ i.property) (hp.1 _ j.property)
      (hp.2 _ i.property _ j.property (fun h => hij (Subtype.ext h))) s)
  let E : P → P := fun i => ⟨f i,(hr i).1⟩
  have hinj : Function.Injective E := fun i j h => hf (congrArg Subtype.val h)
  refine ⟨Equiv.ofBijective E (Finite.injective_iff_bijective.mp hinj),fun i => ?_⟩
  change ‖f i-grid m (s+k i)‖ ≤ 5*t+2/(m:ℝ) + 2*(if ¬safe t (s+k i) then 1 else 0)
  by_cases h : safe t (s+k i)
  · rw [if_neg (not_not.mpr h)]
    have h1 := (hr i).2 (by simp [D,h])
    have h2 : ‖shift t s i.val-grid m (s+k i)‖ ≤ 4*t+2/(m:ℝ) :=
      (shift_control ht hm (hp.1 _ i.property) s h).2
    rw [norm_sub_rev] at h1
    linarith only [h1,h2,norm_sub_le_norm_sub_add_norm_sub (f i) (shift t s i.val) (grid m (s+k i))]
  rw [if_pos h]
  exact (diameter (hp.1 _ (hr i).1) (grid_inside _)).trans (by
    linarith [show 0 ≤ 2/(m:ℝ) by positivity])

lemma perm_marginal {ι ν : Type} [Fintype ι] [Fintype ν]
    (hι : 0 < Fintype.card ι) (e : ι → Equiv.Perm ν) :
    Marginal (prob (ι × ν)) (fun p => e p.1 p.2) (prob ν) := by
  intro h
  simp only [prob,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,← mul_sum,
    Equiv.sum_comp,sum_const,card_univ,nsmul_eq_mul]
  have h' : (Fintype.card ι:ℝ) ≠ 0 := by positivity
  rw [mul_inv_rev,← mul_assoc, mul_assoc _ _ (Fintype.card ι:ℝ), inv_mul_cancel₀ h', mul_one]

lemma perm_marginal' {ι ν : Type} [Fintype ι] [Fintype ν]
    (hν : 0 < Fintype.card ν) (e : ν → Equiv.Perm ι) :
    Marginal (prob (ι × ν)) (fun p => e p.2 p.1) (prob ι) := by
  intro h
  rw [Fintype.sum_prod_type,sum_comm]
  simpa only [prob,Fintype.card_prod,mul_comm (Fintype.card ν),Fintype.sum_prod_type] using
    perm_marginal hν e h

theorem match_grid (ht : 0 < t) (hm : 0 < m) (hp : Pack t P)
    (hmax : ∀ Q, Pack t Q → Q.card ≤ P.card) (hc : 0 < P.card) :
    ∃ (f : Cell m × P → P) (g : Cell m × P → Cell m),
      Marginal (prob (Cell m × P)) f (prob P) ∧
      Marginal (prob (Cell m × P)) g (prob (Cell m)) ∧
      ∑ i, prob (Cell m × P) i * ‖(f i).val-grid m (g i)‖ ≤ 13*t + 6/(m:ℝ) := by
  choose e he using match_phase ht hm hp hmax
  haveI : NeZero m := ⟨hm.ne'⟩
  let k (i : P) := code ht hm i.val (hp.1 _ i.property)
  let g (p : Cell m × P) := p.1+k p.2
  let f (p : Cell m × P) := e p.1 p.2
  let u := prob (Cell m × P)
  have hf : Marginal u f (prob P) := perm_marginal (by rw [card_cell]; positivity) e
  have hg : Marginal u g (prob (Cell m)) :=
    perm_marginal' (by simpa only [Fintype.card_coe] using hc) (fun i => Equiv.addRight (k i))
  refine ⟨f,g,hf,hg,?_⟩
  let d (i : Cell m) := if ¬safe t i then (1:ℝ) else 0
  have ht' : ∑ i, u i = 1 := hg.total.trans (sum_prob hm)
  have hh : (∑ i, u i * d (g i)) ≤ 4*t+2/(m:ℝ) := by
    rw [hg d]
    simp only [d,prob_cell,← mul_sum,sum_boole]
    rw [← div_eq_inv_mul,div_le_iff₀ (by positivity)]
    apply (bad_card ht).trans
    have hm' : 0 < (m:ℝ) := by positivity
    field_simp
    exact le_of_eq (by ring)
  calc
    _ ≤ ∑ i, u i*((5*t+2/(m:ℝ))+2*d (g i)) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he i.1 i.2) (prob_nonneg _ i)
    _ = (∑ i, u i)*(5*t+2/(m:ℝ)) + 2*∑ i, u i*d (g i) := by
      simp only [mul_add,sum_add_distrib,sum_mul,mul_sum]
      congr 1
      exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := by
      rw [ht']
      linarith [show (6:ℝ)/m = 3*(2/(m:ℝ)) by ring]

end Separation.Square.JumpPeriod
