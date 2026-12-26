import Jammed.Fill
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card

/-! # A fixed dodecagonal cavity

All centers are arbitrary real pairs. The twelve outer centers are fixed.
We impose only the circumdisk bound on the added centers, which covers
the whole polygon. The squared diameter is eight.
-/

noncomputable section
namespace Jammed.Plane.Alphabet
open Finset

abbrev Index := Fin 12

def tipAt (i : Index) : Pt := A i.val
def rimAt (i : Index) : Pt := B i.val
def shell : Finset Pt := univ.image rimAt
def total (S : Finset Pt) : Finset Pt := S ∪ shell
def T : ℝ := 16 + 8*r
def J (p : Pt) : Pt := (-p.2, p.1)

/-- All free centers lie in the circumdisk and respect the fixed rim. -/
structure Feasible (S : Finset Pt) : Prop where
  bound : ∀ p ∈ S, dot p p ≤ T
  rim : ∀ p ∈ S, ∀ i, 8 ≤ dist2 p (rimAt i)
  sep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 8 ≤ dist2 p q

/-- The full fixed-rim velocity test. -/
def Fixed (S : Finset Pt) : Prop :=
  ∀ v : Velocity, Contact (total S) v → (∀ i, v (rimAt i) = 0) →
    ∀ p ∈ S, v p = 0

/-- Only one center is allowed to move in this weaker test. -/
def Local (S : Finset Pt) : Prop :=
  ∀ p ∈ S, ∀ u : Pt,
    (∀ q ∈ S, dist2 p q = 8 → 0 ≤ dot (p-q) u) →
    (∀ i, dist2 p (rimAt i) = 8 → 0 ≤ dot (p - rimAt i) u) → u = 0

theorem shell_mem (i : Index) : rimAt i ∈ shell := mem_image_of_mem _ (mem_univ i)

theorem fixed_local {S : Finset Pt} (hs : Feasible S) (hf : Fixed S) : Local S := by
  intro p hp u hint hext
  let v : Velocity := fun q => if q = p then u else 0
  have hv : v p = u := if_pos rfl
  have hzero (q : Pt) (h : q ≠ p) : v q = 0 := if_neg h
  have hfix (i : Index) : v (rimAt i) = 0 := by
    apply hzero
    intro h
    have h8 := hs.rim p hp i
    rw [h] at h8
    norm_num [dist2] at h8
  have hmain (q : Pt) (hq : q ∈ total S) (h : dist2 p q = 8) :
      0 ≤ dot (p-q) (v p-v q) := by
    have hne : q ≠ p := by
      rintro rfl
      norm_num [dist2] at h
    rw [hv,hzero _ hne,sub_zero]
    rcases mem_union.mp hq with hi | hi
    · exact hint _ hi h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hi
      exact hext i h
  have hc : Contact (total S) v := by
    intro a ha b hb h
    by_cases h₁ : a = p
    · subst a
      exact hmain b hb h
    by_cases h₂ : b = p
    · subst b
      have hg := hmain a ha ((dist_comm _ _).trans h)
      rw [show dot (a-p) (v a-v p) = dot (p-a) (v p-v a) by simp [dot]; ring]
      exact hg
    · simp [hzero a h₁,hzero b h₂,dot]
  exact hv.symm.trans (hf v hc hfix _ hp)

theorem dot_comm (p q : Pt) : dot p q = dot q p := by unfold dot; ring

theorem dist_zero (p : Pt) : dist2 p 0 = dot p p := by simp [dist2,dot,sq]

theorem dist_expand (p q : Pt) :
    dist2 p q = dot p p + dot q q - 2 * dot p q := by unfold dist2 dot; ring

theorem norm_nonneg (p : Pt) : 0 ≤ dot p p := by
  unfold dot
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem norm_pos {p : Pt} (hp : p ≠ 0) : 0 < dot p p := by
  by_contra! h
  unfold dot at h
  apply hp
  ext
  · change p.1 = 0
    nlinarith only [mul_self_nonneg p.2,h]
  · change p.2 = 0
    nlinarith only [mul_self_nonneg p.1,h]

theorem polar (p q : Pt) :
    (dot p q)^2 + (cross p q)^2 = dot p p * dot q q := by unfold dot cross; ring

theorem recover {p x y : Pt} (hp : 0 < dot p p)
    (hd : dot p x = dot p y) (hc : cross p x = cross p y) : x = y := by
  apply sub_eq_zero.mp
  apply pin (p := p) (q := J p)
  · rw [show cross p (J p) = dot p p by unfold J cross dot; dsimp; ring]
    exact hp.ne'
  · simp only [dot,Prod.fst_sub,Prod.snd_sub] at hd ⊢
    linear_combination hd
  · simp only [dot,J,cross,Prod.fst_sub,Prod.snd_sub] at hc ⊢
    linear_combination hc

theorem T_pos : 0 < T := by unfold T; linarith only [r_pos]
theorem T_sq : T^2 = 32*T - 64 := by unfold T; linear_combination 64*r_sq
theorem T_mul : T * (2-r) = 8 := by unfold T; linear_combination -8*r_sq
theorem r_lower : (17:ℝ)/10 < r := by nlinarith only [r_sq,r_pos]

end Jammed.Plane.Alphabet
