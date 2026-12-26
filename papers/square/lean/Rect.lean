import TaylorScore

/-! The two parity layers of the reflected rectangle. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset

def rect (j : ℕ) := Icc (0:ℤ) (W j) ×ˢ Icc (0:ℤ) (V j)

def layer (j : ℕ) (c : Bool) :=
  (rect j).filter (fun a => (a.1-a.2)%2 = if c then 1 else 0)

def flip (w : ℤ) (c : Bool) (x : ℤ) := if c then w-x else x

def place (j : ℕ) (b c : Bool) (i : Idx j) :=
  (flip (W j) b (ix i),flip (V j) c (iy i))

lemma w_odd (j : ℕ) : W j % 2 = 1 := by
  have h := parity j
  unfold W
  omega

lemma v_even (j : ℕ) : V j % 2 = 0 := by
  have h := parity j
  unfold V
  omega

lemma place_mem (j : ℕ) (b c : Bool) (i : Idx j) : place j b c i ∈ layer j b := by
  have h₁ : 0 ≤ ix i ∧ ix i ≤ W j := col_range (number j i)
  have h₂ : 0 ≤ iy i ∧ iy i ≤ V j := row_range (number j i)
  have h₃ : ix i % 2 = iy i % 2 := parity_site (number j i)
  have hw := w_odd j
  have hv := v_even j
  cases b <;> cases c <;>
    simp only [place,flip,layer,rect,mem_filter,mem_product,mem_Icc,
      Bool.false_eq_true, if_false,if_true] <;> omega

lemma undo (w : ℤ) (b : Bool) (x : ℤ) : flip w b (flip w b x) = x := by
  cases b <;> simp [flip]

lemma place_inj (j : ℕ) (b c : Bool) : Function.Injective (place j b c) := by
  intro i l h
  have h₁ := congrArg (fun a => flip (W j) b a.1) h
  have h₂ := congrArg (fun a => flip (V j) c a.2) h
  simp only [place,undo] at h₁ h₂
  exact index_ext h₁ h₂

theorem grid_index {j : ℕ} {x y : ℤ} (hx : 0 ≤ x ∧ x ≤ W j) (hy : 0 ≤ y ∧ y ≤ V j)
    (he : x%2 = y%2) : ∃ i : Idx j, ix i = x ∧ iy i = y := by
  have hw := w_odd j
  unfold W at hw hx
  unfold V at hy
  let s : Site j := (⟨x.toNat/2,by omega⟩,⟨y.toNat,by omega⟩)
  obtain ⟨i,hi⟩ := (number j).surjective s
  refine ⟨i,?_⟩
  simp only [ix,iy,hi,s,col,row]
  omega

lemma place_onto (j : ℕ) (b c : Bool) {a : ℤ × ℤ} (ha : a ∈ layer j b) :
    ∃ i : Idx j, place j b c i = a := by
  simp only [layer,rect,mem_filter,mem_product,mem_Icc] at ha
  have hw := w_odd j
  have hv := v_even j
  have hx : 0 ≤ flip (W j) b a.1 ∧ flip (W j) b a.1 ≤ W j := by
    unfold flip; split <;> omega
  have hy : 0 ≤ flip (V j) c a.2 ∧ flip (V j) c a.2 ≤ V j := by
    unfold flip; split <;> omega
  have h : flip (W j) b a.1 % 2 = flip (V j) c a.2 % 2 := by
    cases b <;> cases c <;> simp [flip] at ha ⊢ <;> omega
  obtain ⟨i,hi,hl⟩ := grid_index hx hy h
  exact ⟨i,by simp [place,hi,hl,undo]⟩

theorem sum_layer (j : ℕ) (b c : Bool) (f : ℤ × ℤ → ℝ) :
    ∑ i, f (place j b c i) = ∑ a ∈ layer j b, f a := by
  refine sum_bij (fun i _ => place j b c i) (fun i _ => place_mem j b c i)
    (fun _ _ _ _ h => place_inj j b c h) ?_ (fun _ _ => rfl)
  intro a ha
  obtain ⟨i,h⟩ := place_onto j b c ha
  exact ⟨i,mem_univ _,h⟩

def indices (j : ℕ) := Icc (0:ℤ) (W j)
def levels (j : ℕ) := Icc (0:ℤ) (V j)

def linePair (w : ℤ) (f : ℤ → ℤ → ℝ) :=
  ∑ x ∈ Icc 0 w, ∑ a ∈ Icc 0 w, f x a

def box (j : ℕ) (f : ℤ → ℤ → ℤ → ℤ → ℝ) :=
  linePair (W j) fun x a => linePair (V j) (f x a)

theorem box_eq (j : ℕ) (f : ℤ → ℤ → ℤ → ℤ → ℝ) :
    box j f = ∑ a ∈ rect j, ∑ b ∈ rect j, f a.1 b.1 a.2 b.2 := by
  simp only [box,linePair,rect,sum_product]
  exact sum_congr rfl (fun _ _ => sum_comm)

def inPair (f : ℤ → ℤ → ℤ → ℤ → ℝ) (x a y d : ℤ) :=
  if ((x-a)-(y-d))%2 = 0 then f x a y d else 0

def sitesSum (j : ℕ) (b c : Bool) (f : ℤ → ℤ → ℤ → ℤ → ℝ) :=
  ∑ i, ∑ l, f (place j b c i).1 (place j b c l).1 (place j b c i).2 (place j b c l).2

lemma pair_sum (j : ℕ) (b c : Bool) (f : ℤ → ℤ → ℤ → ℤ → ℝ) :
    sitesSum j b c f =
      ∑ a ∈ layer j b, ∑ u ∈ layer j b, f a.1 u.1 a.2 u.2 := by
  unfold sitesSum
  rw [← sum_layer j b c]
  apply sum_congr rfl
  intro i _
  rw [← sum_layer j b c]

theorem both_layers (j : ℕ) (c d : Bool) (f : ℤ → ℤ → ℤ → ℤ → ℝ) :
    sitesSum j false c f + sitesSum j true d f = box j (inPair f) := by
  rw [pair_sum,pair_sum,box_eq]
  simp only [layer,sum_filter,inPair,Bool.false_eq_true,if_false,if_true,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  split_ifs <;> try omega
  all_goals
    simp only [zero_add, add_zero]
    apply sum_congr rfl
    intro u _
    split_ifs <;> first | rfl | omega

end Separation.Square.InfiniteJumps.Grid
