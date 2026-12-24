import Mathlib.Data.Set.Finite.List
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Polynomial evaluation spaces, interpolation and repeated variables -/
noncomputable section
namespace Separation.Quadratic
open Set Filter Topology
variable {X I J : Type*} {u : I → X → ℝ} {m : ℕ}


def mono (u : I → X → ℝ) (l : List I) : X → ℝ := (l.map u).prod

def space (u : I → X → ℝ) (m : ℕ) : Submodule ℝ (X → ℝ) :=
  Submodule.span ℝ (mono u '' {l | l.length ≤ m})

lemma finite_space [Finite I] : FiniteDimensional ℝ (space u m) :=
  FiniteDimensional.span_of_finite ℝ ((List.finite_length_le I m).image _)

lemma monomial {l : List I} (hl : l.length ≤ m) : mono u l ∈ space u m :=
  Submodule.subset_span ⟨l,hl,rfl⟩

lemma constant_mem (a : ℝ) : (fun _ => a) ∈ space u m := by
  have h := (space u m).smul_mem a (monomial (u := u) (l := []) (Nat.zero_le m))
  simpa [mono,Pi.one_def,Pi.smul_def] using h

lemma increase {r : ℕ} (hr : m ≤ r) : space u m ≤ space u r :=
  Submodule.span_mono (Set.image_mono (fun _ h => le_trans h hr))

lemma mul_mem {f g : X → ℝ} {r : ℕ} (hf : f ∈ space u m) (hg : g ∈ space u r) :
    f*g ∈ space u (m+r) := by
  induction hf using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul];exact (space u _).add_mem ha hb
  | smul c a _ ha => rw [smul_mul_assoc];exact (space u _).smul_mem c ha
  | mem a ha =>
    obtain ⟨l,hl,rfl⟩ := ha
    induction hg using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add];exact (space u _).add_mem ha hb
    | smul c a _ ha => rw [mul_smul_comm];exact (space u _).smul_mem c ha
    | mem b hb =>
      obtain ⟨k,hk,rfl⟩ := hb
      have ht := monomial (u := u) (l := l++k) (m := m+r)
        (by rw [List.length_append]; exact Nat.add_le_add hl hk)
      simpa [mono] using ht

lemma coordinate (i : I) : u i ∈ space u 1 := by
  simpa [mono] using monomial (u := u) (l := [i]) (m := 1) le_rfl

lemma repeated (u : I → X → ℝ) {l : List I} (hn : ¬l.Nodup) :
    ∃ i r, r.length + 2 = l.length ∧ mono u l = (u i)^2 * mono u r := by
  classical
  induction l with
  | nil => simp at hn
  | cons a l ih =>
    by_cases h : a ∈ l
    · refine ⟨a,l.erase a,?_,?_⟩
      · have hh := List.length_pos_of_mem h
        rw [List.length_cons,List.length_erase_of_mem h]
        omega
      have he := ((List.perm_cons_erase h).map u).prod_eq
      simp only [List.map_cons,List.prod_cons] at he
      simp only [mono,List.map_cons,List.prod_cons,he,sq,mul_assoc]
    obtain ⟨i,r,hl,he⟩ := ih (fun h' => hn (List.nodup_cons.mpr ⟨h,h'⟩))
    refine ⟨i,a::r,by simp only [List.length_cons];omega,?_⟩
    change u a * mono u l = (u i)^2 * (u a * mono u r)
    rw [he,mul_left_comm]

lemma isolate (hu : ∀ x y : X, x ≠ y → ∃ i, u i x ≠ u i y) {z : J → X}
    (hz : Function.Injective z) (j : J) (S : Finset J) :
    ∃ f ∈ space u S.card, f (z j) = 1 ∧ ∀ k ∈ S, k ≠ j → f (z k) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨_,constant_mem 1,rfl,by simp⟩
  | @insert k S hk ih =>
    obtain ⟨g,hg,hg',he⟩ := ih
    rw [Finset.card_insert_of_notMem hk]
    by_cases h : k = j
    · subst k
      exact ⟨g,increase (Nat.le_succ _) hg,hg',by simpa using he⟩
    obtain ⟨i,hi⟩ := hu _ _ (hz.ne (Ne.symm h))
    let q := (u i (z j)-u i (z k))⁻¹ • (u i - (fun _ => u i (z k)))
    have hq : q ∈ space u 1 := (space _ _).smul_mem _
      ((space _ _).sub_mem (coordinate i) (constant_mem _))
    refine ⟨g*q,mul_mem hg hq,?_,?_⟩
    · simp [q,hg',inv_mul_cancel₀ (sub_ne_zero.mpr hi)]
    intro a ha hn
    rcases Finset.mem_insert.mp ha with rfl|ha
    · simp [q]
    simp [he a ha hn]

lemma interpolate [Fintype J] (hu : ∀ x y : X, x ≠ y → ∃ i, u i x ≠ u i y) {z : J → X}
    (hz : Function.Injective z) (f : J → ℝ) :
    ∃ g ∈ space u (Fintype.card J), g ∘ z = f := by
  classical
  choose g h1 h2 h3 using fun j => isolate hu hz j Finset.univ
  refine ⟨∑ j, f j • g j,(space _ _).sum_mem (fun j _ => (space _ _).smul_mem _
    (by simpa using h1 j)),?_⟩
  funext j
  rw [Function.comp_apply,Finset.sum_apply,Finset.sum_eq_single j]
  · simp [h2]
  · intro k _ h
    simp [h3 k j (Finset.mem_univ _) h.symm]
  simp

end Separation.Quadratic
