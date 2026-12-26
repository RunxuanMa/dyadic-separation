import Separation.JumpSlice

/-! # Equal slopes at two well-separated cuts are impossible

Minimize the common signed intercept on the vertices between the two
cuts. A descending contact can neither stay between the cuts nor cross
one of them. This avoids any use of a planar embedding theorem.
-/
noncomputable section
namespace Separation.Square.Jump.Slice
open Cube Geometry Finset
open scoped Classical
variable {n : ℕ} {x : Fin n → Plane} {I : Finset (Fin n)} {z : Plane}
  {t u v p R : ℝ} {s : Bool}

theorem distinct (hb : Blocked x (t^2) I) (hz : Inside z)
    (ht : 0 < t) (h : ∀ i, R ≤ ‖x i-z‖)
    (hu : |u-z 0| + 2*t < R) (hv : |v-z 0| + 2*t < R)
    (huv : u + t ≤ v) (hl : Record x t I z u s p)
    (hr : Record x t I z v s p) : False := by
  obtain ⟨a,b,hab,_,hb',e₁,l⟩ := hl.witness
  obtain ⟨c,d,hcd,hc,_,_,r⟩ := hr.witness
  let A := I.filter fun i => u < x i 0 ∧ x i 0 < v ∧ side x z s i
  have h₁ : b ∈ A := by
    refine mem_filter.mpr ⟨hab.2.1,hab.2.2.2.2,?_,hb'⟩
    linarith only [hab.2.2.2.1,(abs_le.mp (diff ht hab.2.2.1 0)).1,huv]
  have h₂ : c ∈ A := by
    refine mem_filter.mpr ⟨hcd.1,?_,hcd.2.2.2.1,hc⟩
    linarith only [hcd.2.2.2.2,(abs_le.mp (diff ht hcd.2.2.1 0)).1,huv]
  obtain ⟨i,hi,hmin⟩ := exists_min_image A (cost x s p) ⟨_,h₁⟩
  obtain ⟨hi',hli,hri,hsi⟩ := mem_filter.mp hi
  obtain ⟨j,hj,he,hlt⟩ := descent hb hz hi' (hl.cut.1.trans hli) (hri.trans hr.cut.2.1) hsi p
  have hs : |x i 0-z 0| + t < R := by
    rw [← lt_sub_iff_add_lt,abs_lt]
    constructor
    · linarith only [hli,hu,ht,neg_le_abs (u-z 0)]
    · linarith only [hri,hv,ht,le_abs_self (v-z 0)]
  have hsj := side_move ht h he hsi hs
  rcases lt_or_gt_of_ne (hl.cut.2.2 j) with hju|huj
  · have cross : Across x t I u j i := ⟨hj,hi',he.symm,hju,hli⟩
    have he' := (hmin _ h₁).trans_eq e₁.symm
    exact (l j i cross hsj hsi).not_gt
      (mix_lt cross (hlt.le.trans he') he' (Or.inl (hlt.trans_le he')))
  rcases lt_or_gt_of_ne (hr.cut.2.2 j) with hjv|hvj
  · exact hlt.not_ge (hmin j (mem_filter.mpr ⟨hj,huj,hjv,hsj⟩))
  have cross : Across x t I v i j := ⟨hi',hj,he,hri,hvj⟩
  have he' := hmin _ h₂
  exact (r i j cross hsi hsj).not_gt
    (mix_lt cross he' (hlt.le.trans he') (Or.inr (hlt.trans_le he')))

private lemma avoid (x : Fin n → Plane) {a b : ℝ} (h : a < b) :
    ∃ u ∈ Set.Ioo a b, ∀ i, x i 0 ≠ u := by
  have h' := Set.Ioo_infinite h
  obtain ⟨u,hu,hout⟩ := Set.not_subset.mp
    (fun hsub => h' ((Set.finite_range fun i => x i 0).subset hsub))
  exact ⟨u,hu,fun i e => hout ⟨i,e⟩⟩

private lemma sample {m : ℕ} (hz : Inside z) (ht : 0 < t) (hR : R ≤ 1)
    (hm : 4*(m:ℝ)*t < R) (hm' : 4*t < R) (x : Fin n → Plane) :
    ∃ u : Fin m → ℝ, (∀ i, Cut x (u i) ∧ |u i-z 0| + 2*t < R) ∧
      ∀ i j, i < j → u i + t ≤ u j := by
  let a := if z 0 ≤ 1/2 then z 0 else z 0-R/2
  have ha : 0 ≤ a ∧ a + R/2 ≤ 1 ∧ a ≤ z 0 ∧ z 0 ≤ a+R/2 := by
    unfold a
    split <;> constructor
    all_goals (try refine ⟨?_,?_,?_⟩)
    all_goals linarith [hz 0]
  let b (i : Fin m) := a + 2*i.val*t
  choose u hu hne using fun i => avoid x (show b i < b i+t by linarith)
  refine ⟨u,fun i => ?_,?_⟩
  · have hi : (i.val:ℝ)+1 ≤ m := by exact_mod_cast i.isLt
    obtain ⟨hl,hr⟩ := hu i
    unfold b at hl hr
    have h₁ : a < u i := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) ht.le]
    have h₂ : u i < a+R/2 := by
      linarith [mul_le_mul_of_nonneg_right hi ht.le]
    refine ⟨⟨ha.1.trans_lt h₁,h₂.trans_le ha.2.1,hne i⟩,?_⟩
    rw [← lt_sub_iff_add_lt,abs_lt]
    constructor <;> linarith [ha.2.2.1,ha.2.2.2]
  intro i j hij
  have hi : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
  have hl := (hu i).2
  have hr := (hu j).1
  unfold b at hl hr
  linarith only [mul_le_mul_of_nonneg_right hi ht.le,hl,hr]

/-- A disk avoiding all the sites forces many contact directions in every
nonempty blocked subset, even when the disk meets the square boundary. -/
theorem hole_directions (hb : Blocked x (t^2) I) (hi : I.Nonempty) (hz : Inside z)
    (ht : 0 < t) (hR : R ≤ 1) (h : ∀ i, R ≤ ‖x i-z‖) :
    R ≤ 4*(2*((directions x t I).card:ℝ)+1)*t := by
  by_contra! hh
  let m := 2*(directions x t I).card+1
  have hm : 4*(m:ℝ)*t < R := by unfold m;push_cast;exact hh
  have hm' : 4*t < R := by
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (directions x t I).card) ht.le]
  obtain ⟨u,hu,hsep⟩ := sample hz ht hR hm hm' x
  choose s p hp using fun i => record_exists hb hi ht h (hu i).1 (hu i).2
  let f (i : Fin m) : Bool × ↥(directions x t I) := (s i,⟨some (p i),(hp i).mem⟩)
  have order (i j) (hij : i < j) (he : f i = f j) : False := by
    have hs : s i = s j := congrArg Prod.fst he
    have hq : some (p i) = some (p j) := congrArg (fun a => a.2.val) he
    have hr := hp j
    rw [←hs,← Option.some.inj hq] at hr
    exact distinct hb hz ht h (hu i).2 (hu j).2 (hsep i j hij) (hp i) hr
  have hin : Function.Injective f := by
    intro i j e
    exact le_antisymm (le_of_not_gt fun h => order j i h e.symm)
      (le_of_not_gt fun h => order i j h e)
  have H := Fintype.card_le_of_injective f hin
  simp [m,Fintype.card_prod] at H

end Separation.Square.Jump.Slice
