import Separation.SquareGrowth

/-! # A small exceptional set for strict separation in the square

Deleting a light vertical strip and a light horizontal strip allows a
simultaneous expansion about four corners. No assumption of optimality
is needed here. Distances in this file are ordinary, not squared.
-/
noncomputable section
namespace Separation.Square.Jump
open Geometry Finset
open scoped Classical
variable {V : Type} [Fintype V] {t : ℝ} {x : V → Plane}

lemma side_bound (p q : Plane) (a : Fin 2) : |p a - q a| ≤ ‖p-q‖ := by
  have h := norm_eq (p-q)
  simp only [PiLp.sub_apply] at h
  fin_cases a <;> simp only [Fin.zero_eta, Fin.reduceFinMk] <;>
    nlinarith [sq_abs (p 0-q 0),sq_abs (p 1-q 1),
      sq_nonneg (p 0-q 0),sq_nonneg (p 1-q 1), norm_nonneg (p-q)]

/-- A finite capacity bound also used to select a largest strict packing. -/
lemma capacity (ht : 0 < t) (hx : ∀ i, Inside (x i))
    (hsep : ∀ i j, i ≠ j → t ≤ ‖x i-x j‖) :
    Fintype.card V ≤ (⌊2/t⌋₊+1)^2 := by
  let cell (i : V) (a : Fin 2) : Fin (⌊2/t⌋₊+1) :=
    ⟨⌊2*x i a/t⌋₊,Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (by linarith [(hx i a).2]) ht.le))⟩
  have hinj : Function.Injective cell := by
    intro i j he
    by_contra h
    have g (a : Fin 2) : |x i a-x j a| < t/2 := by
      have h1 := (hx i a).1
      have h2 := (hx j a).1
      have hh := half_cell (a := 2*x i a/t) (b := 2*x j a/t)
        (by positivity) (by positivity) (congrArg Fin.val (congrFun he a))
      rw [← sub_div,abs_div,abs_of_pos ht,div_lt_iff₀ ht,abs_lt] at hh
      rw [abs_lt]; constructor <;> linarith
    have hf := (hsep i j h).trans (mass_ge _)
    simp only [mass,PiLp.sub_apply] at hf
    linarith [g 0,g 1]
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective cell hinj

lemma upper_scale (ht : 0 < t) (hx : ∀ i, Inside (x i))
    (hsep : ∀ i j, i ≠ j → t ≤ ‖x i-x j‖) :
    t * Real.sqrt (Fintype.card V) ≤ 2+t := by
  have h : Real.sqrt (Fintype.card V) ≤ (⌊2/t⌋₊:ℝ)+1 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,by exact_mod_cast capacity ht hx hsep⟩
  have hf := Nat.floor_le (by positivity : (0:ℝ) ≤ 2/t)
  linarith [mul_le_mul_of_nonneg_left h ht.le,(le_div_iff₀ ht).mp hf]

private lemma light (ht : 0 < t) (hs : t ≤ 1/6) (f : V → ℝ) :
    ∃ z : ℝ, 0 ≤ z ∧ z + 2*t ≤ 1 ∧
      ((univ.filter (fun i => z ≤ f i ∧ f i < z+2*t)).card : ℝ) ≤
        (8/3)*t*(Fintype.card V:ℝ) := by
  let k := ⌊1/(2*t)⌋₊
  have hlo : 3/8 ≤ t*(k:ℝ) := by
    have h : 1/(2*t) < (k:ℝ)+1 := Nat.lt_floor_add_one _
    have hk3 : 3 ≤ k := (Nat.le_floor (by
      rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*t)]; norm_num; linarith))
    have hk3' : (3:ℝ) ≤ k := by exact_mod_cast hk3
    linarith [(div_lt_iff₀ (by positivity : 0 < 2*t)).mp h,
      mul_le_mul_of_nonneg_right hk3' ht.le]
  have hhi : (k:ℝ)*(2*t) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < 2*t)).mp (Nat.floor_le (by positivity))
  have hk : 0 < k := Nat.pos_of_ne_zero fun he => by norm_num [he] at hlo
  let S (a : ℕ) := univ.filter (fun i => (a:ℝ)*(2*t) ≤ f i ∧ f i < (a:ℝ)*(2*t)+2*t)
  have hdis : (↑(range k) : Set ℕ).PairwiseDisjoint S := by
    intro a _ b _ hab
    apply disjoint_left.mpr
    intro i hi hj
    have ha := (mem_filter.mp hi).2
    have hb := (mem_filter.mp hj).2
    rcases lt_or_gt_of_ne hab with h|h
    · have h' : (a:ℝ)+1 ≤ b := by exact_mod_cast h
      linarith [mul_le_mul_of_nonneg_right h' ht.le]
    have h' : (b:ℝ)+1 ≤ a := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right h' ht.le]
  obtain ⟨a,ha,hmin⟩ := exists_min_image (range k) (fun j => (S j).card)
    (nonempty_range_iff.mpr hk.ne')
  have hcount : k * (S a).card ≤ Fintype.card V := calc
    _ = ∑ _j ∈ range k, (S a).card := by simp
    _ ≤ ∑ j ∈ range k, (S j).card := sum_le_sum hmin
    _ ≤ _ := by rw [← card_biUnion hdis]; exact card_le_univ _
  have hmul : (k:ℝ) * ((S a).card:ℝ) ≤ Fintype.card V := by exact_mod_cast hcount
  have ha' : (a:ℝ)+1 ≤ k := by exact_mod_cast mem_range.mp ha
  refine ⟨a*(2*t),by positivity,by linarith [mul_le_mul_of_nonneg_right ha' ht.le],?_⟩
  change ((S a).card:ℝ) ≤ _
  linarith [mul_le_mul_of_nonneg_left hmul ht.le,
    mul_le_mul_of_nonneg_right hlo (Nat.cast_nonneg (α := ℝ) (S a).card)]

/-- Outside at most (16/3)tn sites all points can simultaneously open their
contacts, moving at most t/4. This also works if every original site is locked. -/
theorem cut (ht : 0 < t) (hs : t ≤ 1/6) (hx : ∀ i, Inside (x i))
    (hsep : ∀ i j, i ≠ j → t ≤ ‖x i-x j‖) :
    ∃ (D : Finset V) (y : V → Plane), (D.card:ℝ) ≤ (16/3)*t*(Fintype.card V:ℝ) ∧
      (∀ i, i ∉ D → Inside (y i) ∧ ‖x i-y i‖ ≤ t/4) ∧
      (∀ i, i ∉ D → ∀ j, j ∉ D → i ≠ j → t < ‖y i-y j‖) := by
  choose z hz hw hc using fun a : Fin 2 => light ht hs (fun i => x i a)
  let S (a : Fin 2) := univ.filter (fun i => z a ≤ x i a ∧ x i a < z a + 2*t)
  let D := S 0 ∪ S 1
  let p (i : V) : Plane := WithLp.toLp 2 (fun a => if x i a < z a then (0:ℝ) else 1)
  let y (i : V) := x i + (t/8) • (x i-p i)
  have hp (i) : Corner (p i) := by
    intro a
    change (if x i a < z a then (0:ℝ) else 1) = 0 ∨ _
    by_cases h : x i a < z a
    · exact Or.inl (if_pos h)
    exact Or.inr (if_neg h)
  have hdist (i) : ‖x i-y i‖ ≤ t/4 := by
    simp only [y,sub_add_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,
      abs_of_pos (show 0 < t/8 by positivity)]
    linarith [mul_le_mul_of_nonneg_left (diameter (hx i) (hp i).inside) ht.le]
  have outside (i) (hi : i ∉ D) (a) (h : z a ≤ x i a) : z a + 2*t ≤ x i a := by
    by_contra! h'
    have hk : i ∈ S a := mem_filter.mpr ⟨mem_univ _,h,h'⟩
    apply hi
    fin_cases a
    · exact mem_union_left _ hk
    exact mem_union_right _ hk
  refine ⟨D,y,?_,?_,?_⟩
  · have h : (D.card:ℝ) ≤ ((S 0).card:ℝ) + ((S 1).card:ℝ) := by
      exact_mod_cast card_union_le (S 0) (S 1)
    exact h.trans ((add_le_add (hc 0) (hc 1)).trans (by apply le_of_eq; ring))
  · intro i hi
    refine ⟨fun a => ?_,hdist i⟩
    change 0 ≤ x i a + t/8*(x i a-(if x i a < z a then 0 else 1)) ∧
      x i a + t/8*(x i a-(if x i a < z a then 0 else 1)) ≤ 1
    have hb := hx i a
    split_ifs with h
    · constructor <;> nlinarith [hw a]
    constructor <;> nlinarith [outside i hi a (le_of_not_gt h),hz a]
  intro i hi j hj hij
  by_cases h : p i = p j
  · have he : y i - y j = (1+t/8) • (x i-x j) := by
      unfold y
      rw [h,add_smul,one_smul,smul_sub,smul_sub,smul_sub]
      abel
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < 1+t/8 by positivity)]
    nlinarith [hsep i j hij]
  have hfar : 2*t ≤ ‖x i-x j‖ := by
    by_contra! hn
    apply h
    ext a
    have hsmall := abs_lt.mp ((side_bound (x i) (x j) a).trans_lt hn)
    change (if x i a < z a then (0:ℝ) else 1) = if x j a < z a then 0 else 1
    split_ifs with u v v
    · rfl
    · linarith [outside j hj a (le_of_not_gt v)]
    · linarith [outside i hi a (le_of_not_gt u)]
    rfl
  have h1 := norm_sub_le_norm_sub_add_norm_sub (x i) (y i) (x j)
  have h2 := norm_sub_le_norm_sub_add_norm_sub (y i) (y j) (x j)
  rw [norm_sub_rev (y j)] at h2
  linarith [hdist i,hdist j]

end Separation.Square.Jump
