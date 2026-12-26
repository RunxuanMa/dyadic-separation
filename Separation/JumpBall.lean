import Separation.JumpCapacityBox

/-! # Local counts in the square

A covering of the square near a point forces a positive fraction of the
sites to lie nearby. Conversely, a packing puts a uniformly small fraction
of its sites in a sufficiently small disk at the natural separation scale.
-/
noncomputable section
namespace Separation.Square.Jump
open Finset Filter
open scoped Classical

variable {n : ℕ} {r t : ℝ} {z : Plane}

/-- Put a grid of pitch `3*t` in a square of side `r/2` containing `z`.
Sliding the square inward allows `z` to lie on an edge or at a corner. -/
private lemma local_grid (hr : 0 < r) (hr' : r < 1/4) (ht : 0 < t) (hz : Inside z) :
    let k := ⌊r/(8*t)⌋₊+1
    ∃ y : (Fin 2 → Fin k) → Plane, (∀ i, Inside (y i) ∧ ‖y i-z‖ ≤ r) ∧
      ∀ i j, i ≠ j → 2*t < ‖y i-y j‖ := by
  intro k
  let b (a : Fin 2) := min (z a) (1-r/2)
  let y (i : Fin 2 → Fin k) : Plane :=
    WithLp.toLp 2 (fun a => b a + (i a).val * (3*t))
  have ye (i : Fin 2 → Fin k) (a : Fin 2) :
      y i a = b a + ((i a).val:ℝ) * (3*t) := rfl
  have hy (i : Fin 2 → Fin k) (a : Fin 2) : b a ≤ y i a ∧ y i a ≤ b a + r/2 := by
    have hi : ((i a).val:ℝ) ≤ r/(8*t) :=
      le_trans (Nat.cast_le.mpr (Nat.le_of_lt_succ (i a).isLt)) (Nat.floor_le (by positivity))
    rw [ye]
    exact ⟨le_add_of_nonneg_right (by positivity),
      by linarith [(le_div_iff₀ (by positivity : 0 < 8*t)).mp hi]⟩
  have hz' (a : Fin 2) : b a ≤ z a ∧ z a ≤ b a + r/2 := by
    refine ⟨min_le_left _ _,?_⟩
    rw [← sub_le_iff_le_add]
    exact le_min (by linarith) (by linarith [(hz a).2])
  refine ⟨y,?_,?_⟩
  · intro i
    constructor
    · intro a
      have hb : 0 ≤ b a := le_min (hz a).1 (by linarith)
      have hb' : b a ≤ 1-r/2 := min_le_right _ _
      exact ⟨hb.trans (hy i a).1,by linarith [(hy i a).2]⟩
    have hd (a : Fin 2) : |y i a-z a| ≤ r/2 := by
      rw [abs_le]
      constructor <;> linarith [(hy i a).1,(hy i a).2,(hz' a).1,(hz' a).2]
    refine (mass_ge _).trans ?_
    simp only [mass,PiLp.sub_apply]
    linarith [hd 0,hd 1]
  have sep (i j : Fin 2 → Fin k) (a : Fin 2) (h : i a < j a) : 2*t < ‖y i-y j‖ := by
    have ha : ((i a).val:ℝ)+1 ≤ (j a).val := by
      exact_mod_cast (show (i a).val+1 ≤ (j a).val from h)
    apply lt_of_lt_of_le _ (side_bound _ _ a)
    apply lt_of_lt_of_le _ (neg_le_abs _)
    rw [ye,ye]
    linarith [mul_le_mul_of_nonneg_right ha ht.le]
  intro i j hij
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hij
  rcases lt_or_gt_of_ne ha with ha|ha
  · exact sep i j a ha
  rw [norm_sub_rev]
  exact sep j i a ha

/-- Distinct grid sites require distinct representatives in the tuple.
No separation or optimality assumption on that tuple is needed. -/
theorem covered_ball {x : Fin n → Plane}
    (hr : 0 < r) (hr' : r < 1/4) (ht : 0 < t) (ht' : t ≤ 4/Real.sqrt n)
    (htr : t ≤ r) (hz : Inside z)
    (hc : ∀ y : Plane, Inside y → ‖y-z‖ ≤ r → ∃ i, ‖y-x i‖ ≤ t) :
    (r/32)^2*(n:ℝ) ≤ ((univ.filter (fun i => ‖x i-z‖ ≤ 2*r)).card : ℝ) := by
  let k := ⌊r/(8*t)⌋₊+1
  let I := Fin 2 → Fin k
  let S := univ.filter (fun i => ‖x i-z‖ ≤ 2*r)
  obtain ⟨y,hy,hd⟩ := local_grid hr hr' ht hz
  choose f hf using fun i : I => hc (y i) (hy i).1 (hy i).2
  have hf' : Function.Injective f := by
    intro i j he
    by_contra h
    have h1 := norm_sub_le_norm_sub_add_norm_sub (y i) (x (f i)) (y j)
    rw [he,norm_sub_rev (x (f j))] at h1
    have h2 := hf i
    rw [he] at h2
    linarith [hd i j h,hf j]
  have hs : univ.image f ⊆ S := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have h := norm_sub_le_norm_sub_add_norm_sub (x (f i)) (y i) z
    rw [norm_sub_rev (x (f i)) (y i)] at h
    linarith [hf i,(hy i).2]
  have hcard : k^2 ≤ S.card := by
    simpa [I,Fintype.card_fun,card_image_of_injective _ hf'] using card_le_card hs
  have hn : 0 < Real.sqrt n := (Real.sqrt_nonneg _).lt_of_ne (by
    intro h
    rw [← h,div_zero] at ht'
    exact ht.not_ge ht')
  have hl : (r/32)*Real.sqrt n ≤ k := by
    have hk : r/(8*t) ≤ k := by
      simpa [k] using (Nat.lt_floor_add_one (r/(8*t))).le
    apply le_trans _ hk
    rw [le_div_iff₀ (by positivity : 0 < 8*t)]
    linarith [mul_le_mul_of_nonneg_left ((le_div_iff₀ hn).mp ht') hr.le]
  calc
    _ = ((r/32)*Real.sqrt n)^2 := by rw [mul_pow,Real.sq_sqrt (by positivity)]
    _ ≤ (k:ℝ)^2 := pow_le_pow_left₀ (by positivity) hl _
    _ ≤ (S.card:ℝ) := by exact_mod_cast hcard

private lemma eventually_sqrt_ge (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, a ≤ Real.sqrt n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (a^2))]
    with n hn
  exact Real.le_sqrt_of_sq_le hn

theorem eventually_covered_ball (hr : 0 < r) (hr' : r < 1/4) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 < t → t ≤ 4/Real.sqrt n →
    ∀ (z : Plane) (x : Fin n → Plane), Inside z →
    (∀ y : Plane, Inside y → ‖y-z‖ ≤ r → ∃ i, ‖y-x i‖ ≤ t) →
    (r/32)^2*(n:ℝ) ≤ ((univ.filter (fun i => ‖x i-z‖ ≤ 2*r)).card : ℝ) := by
  filter_upwards [eventually_sqrt_ge (4/r)] with n hn
  intro t ht ht' z x hz hc
  have hn' : 0 < Real.sqrt n := lt_of_lt_of_le (by positivity) hn
  exact covered_ball hr hr' ht ht' (ht'.trans ((div_le_iff₀ hn').mpr
    (by linarith [(div_le_iff₀ hr).mp hn]))) hz hc

/-- A disk of radius `r` fits in a box of side `2*r`. Cells of side
`t/2` can contain at most one member of the packing. -/
theorem ball_capacity {P : Finset Plane} (hr : 0 ≤ r) (ht : 0 < t)
    (hp : Pack t P) (z : Plane) :
    ((P.filter (fun p => ‖p-z‖ ≤ r)).card : ℝ) ≤ (4*r/t+1)^2 := by
  let S := P.filter (fun p => ‖p-z‖ ≤ r)
  let b : Plane := WithLp.toLp 2 (fun a => z a-r)
  let x (p : S) := p.val - b
  have hx (p : S) (a : Fin 2) : 0 ≤ x p a ∧ x p a ≤ 2*r := by
    have hp' := abs_le.mp ((side_bound p.val z a).trans (mem_filter.mp p.property).2)
    change 0 ≤ p.val a - (z a-r) ∧ p.val a - (z a-r) ≤ 2*r
    constructor <;> linarith [hp'.1,hp'.2]
  have hd (p q : S) (h : p ≠ q) : t < ‖x p-x q‖ := by
    unfold x
    rw [sub_sub_sub_cancel_right]
    exact hp.2 _ (mem_filter.mp p.property).1 _ (mem_filter.mp q.property).1
      (fun e => h (Subtype.ext e))
  have hm : ∀ Q, Pack 2 Q → Q.card ≤ ({0} : Finset Plane).card := by
    intro Q hQ
    rw [card_singleton]
    apply card_le_one.mpr
    intro p h q h'
    by_contra hne
    exact (hQ.2 p h q h' hne).not_ge (diameter (hQ.1 p h) (hQ.1 q h'))
  have h := box_capacity x ht (by norm_num : (0:ℝ) < 2)
    (by positivity : (0:ℝ) ≤ 2*r) hx hd hm
  rw [show (2:ℝ)/t*(2*r) = 4*r/t by ring] at h
  simpa [S] using h

/-- Uniformly in the packing and the center, disks of a fixed small
radius contain at most an `ε` fraction at scale `t*√n ≥ 1/100`. -/
theorem small_ball {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1/4 ∧ ∀ᶠ n : ℕ in atTop,
      ∀ t : ℝ, 1/100 ≤ t*Real.sqrt n → ∀ P : Finset Plane, Pack t P → ∀ z : Plane,
        ((P.filter (fun p => ‖p-z‖ ≤ r)).card : ℝ) ≤ ε*n := by
  let r := min (Real.sqrt ε/800) (1/8)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ Real.sqrt ε/800 := min_le_left _ _
  refine ⟨r,hr,lt_of_le_of_lt (min_le_right _ _) (by norm_num),?_⟩
  filter_upwards [eventually_sqrt_ge (2/Real.sqrt ε)] with n hn
  intro t ht P hp z
  have hs : 0 < Real.sqrt ε := by positivity
  have hn' : 0 < Real.sqrt n := lt_of_lt_of_le (by positivity) hn
  have ht' : 0 < t := pos_of_mul_pos_left ((by norm_num : (0:ℝ) < 1/100).trans_le ht) hn'.le
  have h1 : 4*r/t ≤ 400*r*Real.sqrt n := by
    rw [div_le_iff₀ ht']
    linarith [mul_le_mul_of_nonneg_left ht hr.le]
  have h2 : 4*r/t+1 ≤ Real.sqrt ε*Real.sqrt n := by
    linarith [mul_le_mul_of_nonneg_right hr' hn'.le,(div_le_iff₀ hs).mp hn]
  refine (ball_capacity hr.le ht' hp z).trans ?_
  simpa only [mul_pow,Real.sq_sqrt hε.le,Real.sq_sqrt (Nat.cast_nonneg n)] using
    (pow_le_pow_left₀ (by positivity) h2 2)

/-- A scale-invariant local count for a weakly separated tuple.
Using half the spacing makes its image a strict packing. -/
theorem separated_ball {A : ℝ} {x : Fin n → Plane}
    (ht : 0 < t) (hn : 1/100 ≤ t*Real.sqrt n) (hA : t ≤ A) (hx : ∀ i, Inside (x i))
    (hsep : ∀ i j, i ≠ j → t ≤ ‖x i-x j‖) (z : Plane) :
    ((univ.filter (fun i => ‖x i-z‖ ≤ A)).card : ℝ) ≤ 1000000*n*A^2 := by
  have hA' := ht.trans_le hA
  have hi : Function.Injective x := by
    intro i j he
    by_contra h
    simpa [he,ht.not_ge] using hsep i j h
  let P := univ.image x
  have hp : Pack (t/2) P := by
    constructor
    · intro p h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact hx i
    intro p h q h' e
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h'
    exact (half_lt_self ht).trans_le (hsep i j (fun he => e (congrArg x he)))
  have hm : (univ.filter (fun i => ‖x i-z‖ ≤ A)).image x ⊆
      P.filter (fun p => ‖p-z‖ ≤ A) := by
    intro p h
    obtain ⟨i,hi',rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i),(mem_filter.mp hi').2⟩
  have hc := card_le_card hm
  rw [card_image_of_injective _ hi] at hc
  refine (Nat.cast_le.mpr hc).trans ((ball_capacity hA'.le (half_pos ht) hp z).trans ?_)
  have h : 4*A/(t/2)+1 ≤ 1000*Real.sqrt n*A := by
    rw [← le_sub_iff_add_le,div_le_iff₀ (half_pos ht)]
    linarith [mul_le_mul_of_nonneg_left hn hA'.le]
  refine (pow_le_pow_left₀ (by positivity) h 2).trans_eq ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  ring

end Separation.Square.Jump
