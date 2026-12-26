import Separation.JumpGridRigid
import Separation.JumpGridRadius

/-! # Discrete comparison of the four reflected copies of each site -/
noncomputable section
namespace Separation.Square.JumpGrid
open Geometry Distance Cube Finset

variable {m : ℕ}

/-- Sum of distances to the four copies, expressed in normalized coordinates. -/
private def four (x y : ℝ) (q : Plane) :=
  radius (x-q 0) (y-q 1) + radius (1-x-q 0) (y-q 1) +
  radius (x-q 0) (1-y-q 1) + radius (1-x-q 0) (1-y-q 1)

private lemma rad_comm (x y : ℝ) : radius x y = radius y x := by
  rw [radius,radius,add_comm]

private lemma contract_four {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1/2)
    (hy : 0 ≤ y ∧ y ≤ 1/2) {q : Plane} (hq : Inside q) :
    four x y q + x^2/100000000 ≤ four (x-x/50) (y-y/50) q := by
  have hu := hq 0
  have hv := hq 1
  have a := reflected_gain hy.2 (d := y/50) (by linarith) (by linarith) hv
    (b := x-q 0) ⟨by linarith,by linarith⟩
  have b := reflected_gain hy.2 (d := y/50) (by linarith) (by linarith) hv
    (b := 1-x-q 0) ⟨by linarith,by linarith⟩
  have c := reflected_gain hx.2 (d := x/50) (by linarith) (by linarith) hu
    (b := y-y/50-q 1) ⟨by linarith,by linarith⟩
  have d := reflected_gain hx.2 (d := x/50) (by linarith) (by linarith) hu
    (b := 1-(y-y/50)-q 1) ⟨by linarith,by linarith⟩
  have e : 1/5000 ≤ (y-y/50-q 1)^2 + (1-(y-y/50)-q 1)^2 := by
    nlinarith [sq_nonneg (q 1-1/2),sq_nonneg (y-1/2)]
  simp only [rad_comm _ (x-q 0),rad_comm _ (1-x-q 0)] at a b
  unfold four
  linarith only [a,b,c,d,mul_le_mul_of_nonneg_left e (sq_nonneg x),
    mul_nonneg (sq_nonneg (y/50)) (sq_nonneg (x-q 0)),
    mul_nonneg (sq_nonneg (y/50)) (sq_nonneg (1-x-q 0))]

private def block (m : ℕ) (x y : ℝ) (q : Plane) :=
  ∑ b : Bool × Bool, ‖place m x y b.1 b.2 - q‖

private lemma rad_point (p q : Plane) :
    ‖p-q‖ = radius (p 0-q 0) (p 1-q 1) := by
  rw [radius_eq]
  simp only [gap,radius,sq_abs]

private lemma reflect_div (hm : 1 ≤ m) (x : ℝ) :
    reflect m true x / length m = 1 - x/length m := by
  change (length m - x) / length m = _
  rw [sub_div,div_self (len_pos hm).ne']

private lemma block_eq_four (hm : 1 ≤ m) (x y : ℝ) (q : Plane) :
    block m x y q = four (x/length m) (y/length m) q := by
  have hp (u v) : ‖place m x y u v - q‖ =
      radius (reflect m u x/length m-q 0) (reflect m v y/length m-q 1) :=
    rad_point _ _
  simp only [block,Fintype.sum_prod_type,Fintype.sum_bool,hp,reflect_div hm,
    show ∀ z : ℝ, reflect m false z = z from fun _ => rfl,four]
  ring

private lemma axis_norm (i : Fin m) (hm : 1 ≤ m) :
    0 ≤ (i.val:ℝ)/length m ∧ (i.val:ℝ)/length m ≤ 1/2 := by
  have hl := len_pos hm
  have h : (i.val:ℝ)+1 ≤ m := by exact_mod_cast i.isLt
  refine ⟨by positivity,(div_le_iff₀ hl).mpr ?_⟩
  unfold length
  linarith

private lemma block_gain (hm : 1 ≤ m) (i j : Fin m) {q : Plane} (hq : Inside q) :
    block m i.val j.val q + ((i.val:ℝ)/length m)^2/100000000 ≤
    block m (98/100*i.val) (98/100*j.val) q := by
  rw [block_eq_four hm,block_eq_four hm]
  have h (k : Fin m) : (98/100*k.val)/length m =
      (k.val:ℝ)/length m - (k.val:ℝ)/length m/50 := by ring
  rw [h i,h j]
  exact contract_four (axis_norm i hm) (axis_norm j hm) hq

private lemma perturb (hm : 1 ≤ m) (i j : Fin m) (u : Bool) :
    |reflect m u (98/100*i.val)/length m - reflect m u (shift i.val j.val)/length m| ≤
      (1/2)/length m := by
  have hl := len_pos hm
  have hp : ((j.val % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : j.val%2 ≤ 1)
  have h0 := Nat.cast_nonneg (α := ℝ) (j.val%2)
  rw [← sub_div,abs_div,abs_of_pos hl]
  apply div_le_div_of_nonneg_right _ hl.le
  cases u <;> simp only [abs_le,reflect,shift,if_true,Bool.false_eq_true,if_false] <;>
    constructor <;> linarith

private lemma block_perturb (hm : 1 ≤ m) (i j : Fin m) (q : Plane) :
    block m (98/100*i.val) (98/100*j.val) q ≤
    block m (shift i.val j.val) (shift j.val i.val) q + 4/length m := by
  have hp (b : Bool × Bool) :
      ‖place m (98/100*i.val) (98/100*j.val) b.1 b.2 - q‖ ≤
      ‖place m (shift i.val j.val) (shift j.val i.val) b.1 b.2 - q‖ + 1/length m := by
    let p := place m (98/100*i.val) (98/100*j.val) b.1 b.2
    let r := place m (shift i.val j.val) (shift j.val i.val) b.1 b.2
    have hx : |(p-r) 0| ≤ (1/2)/length m := perturb hm i j b.1
    have hy : |(p-r) 1| ≤ (1/2)/length m := perturb hm j i b.2
    have hn := mass_ge (p-r)
    unfold mass at hn
    change ‖p-q‖ ≤ ‖r-q‖ + 1/length m
    have hdiv : 1/length m = 1/2/length m + 1/2/length m := by ring
    linarith [norm_sub_le_norm_sub_add_norm_sub p r q]
  have hh := sum_le_sum (s := univ) (fun b _ => hp b)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hh
  simp only [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat] at hh
  unfold block
  rw [show 4/length m = (2:ℝ)*2*(1/length m) by ring]
  exact hh


private def revFirst (m : ℕ) : (Fin m × Fin m) ≃ (Fin m × Fin m) where
  toFun p := (p.1.rev,p.2)
  invFun p := (p.1.rev,p.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

private lemma square_pair (hm : 100000000000 ≤ m) (i : Fin m) :
    2/25 ≤ ((i.val:ℝ)/length m)^2 + ((i.rev.val:ℝ)/length m)^2 := by
  have hl := len_pos (m := m) (by omega)
  have he : (i.val:ℝ) + i.rev.val + 1 = m := by
    exact_mod_cast (by rw [Fin.val_rev];omega : i.val + i.rev.val + 1 = m)
  have hb : 2/5 ≤ (i.val:ℝ)/length m + (i.rev.val:ℝ)/length m := by
    rw [← add_div,le_div_iff₀ hl]
    have h : (100000000000:ℝ) ≤ m := by exact_mod_cast hm
    unfold length
    linarith
  nlinarith [sq_nonneg ((i.val:ℝ)/length m - (i.rev.val:ℝ)/length m)]

private lemma block_pair_gain (hm : 100000000000 ≤ m) (i j : Fin m)
    {q : Plane} (hq : Inside q) :
    block m i.val j.val q + block m i.rev.val j.val q + 8/100000000000 ≤
    block m (shift i.val j.val) (shift j.val i.val) q +
    block m (shift i.rev.val j.val) (shift j.val i.rev.val) q := by
  have hl := len_pos (m := m) (by omega)
  have h : (100000000000:ℝ) ≤ m := by exact_mod_cast hm
  have h' : 4/length m ≤ 1/10000000000 := by
    rw [div_le_iff₀ hl]
    unfold length
    linarith
  have h1 : 1 ≤ m := by omega
  linarith only [h',square_pair hm i,block_gain h1 i j hq,block_gain h1 i.rev j hq,
    block_perturb h1 i j q,block_perturb h1 i.rev j q]

/-- The competitor has uniformly larger total distance to each test point of the square. -/
theorem potential_gain (hm : 100000000000 ≤ m) {q : Plane} (hq : Inside q) :
    (∑ p : Site m, ‖grid p - q‖) + (Fintype.card (Site m) : ℝ)/100000000000 ≤
    ∑ p : Site m, ‖alt p - q‖ := by
  let f (p : Fin m × Fin m) := block m p.1.val p.2.val q
  let g (p : Fin m × Fin m) := block m (shift p.1.val p.2.val) (shift p.2.val p.1.val) q
  have h (p : Fin m × Fin m) :
      f p + f (revFirst m p) + 8/100000000000 ≤ g p + g (revFirst m p) :=
    block_pair_gain hm p.1 p.2 hq
  have hh := sum_le_sum (s := univ) (fun p _ => h p)
  simp only [sum_add_distrib,(revFirst m).sum_comp f,(revFirst m).sum_comp g,
    sum_const,card_univ,nsmul_eq_mul] at hh
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  change (∑ p, f p) + (Fintype.card (Site m) : ℝ)/100000000000 ≤ ∑ p, g p
  rw [show Fintype.card (Site m) = Fintype.card (Fin m × Fin m) * 4 by
    simp only [Site,Fintype.card_prod,Fintype.card_bool]]
  push_cast
  linarith only [hh]

end Separation.Square.JumpGrid
