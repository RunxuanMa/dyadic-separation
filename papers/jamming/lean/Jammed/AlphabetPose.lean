import Jammed.AlphabetBase
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FunProp

/-! # Actual motions in a cavity

The initial points themselves serve as labels. A new position keeps the
rim points fixed and respects every pair distance. There are no artificial
walls along the edges of the polygon and no constraints on the new
positions other than the disk and rim constraints.
-/

noncomputable section
namespace Jammed.Plane.Alphabet
open Finset Filter Topology

abbrev Pose (S : Finset Pt) := ↥(total S) → Pt

def original (S : Finset Pt) : Pose S := fun p => p.val
def anchor (S : Finset Pt) (i : Index) : ↥(total S) :=
  ⟨rimAt i,mem_union_right _ (shell_mem i)⟩

structure Candidate (S : Finset Pt) (x : Pose S) : Prop where
  rim : ∀ i, x (anchor S i) = rimAt i
  sep : ∀ p q, p ≠ q → 8 ≤ dist2 (x p) (x q)

structure Cone (S : Finset Pt) (u : Pose S) : Prop where
  rim : ∀ i, u (anchor S i) = 0
  pair : ∀ p q : ↥(total S), dist2 p.val q.val = 8 → 0 ≤ dot (p.val-q.val) (u p-u q)

def Isolated (S : Finset Pt) : Prop :=
  ∀ᶠ x in 𝓝 (original S), Candidate S x → x = original S

def Still (S : Finset Pt) : Prop :=
  ∀ d : ℝ, 0 < d → ∀ x : ℝ → Pose S, ContinuousOn x (Set.Icc 0 d) →
    x 0 = original S → (∀ t ∈ Set.Icc 0 d, Candidate S (x t)) →
    ∀ t ∈ Set.Icc 0 d, x t = original S

private theorem shell_distance {i j : Index} (h : i ≠ j) : 8 ≤ dist2 (rimAt i) (rimAt j) := by
  have ht : ∀ a b : Index, a ≠ b → zle (8,0) (gap (rim a.val) (rim b.val)) = true := by
    decide +kernel
  have hle := zle_sound (ht i j h)
  rw [ev_eight,ev_gap] at hle
  exact hle

theorem initial {S : Finset Pt} (hs : Feasible S) : Candidate S (original S) := by
  refine ⟨fun _ => rfl,?_⟩
  rintro ⟨p,hp⟩ ⟨q,hq⟩ hn
  have h : p ≠ q := fun he => hn (Subtype.ext he)
  change 8 ≤ dist2 p q
  rcases mem_union.mp hp with hp | hp <;> rcases mem_union.mp hq with hq | hq
  · exact hs.sep _ hp _ hq h
  · obtain ⟨j,_,rfl⟩ := mem_image.mp hq
    exact hs.rim _ hp j
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    rw [dist_comm]
    exact hs.rim _ hq i
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hq
    exact shell_distance (fun he => h (congrArg rimAt he))

theorem cone_zero {S : Finset Pt} (hf : Fixed S) {u : Pose S} (hu : Cone S u) : u = 0 := by
  let v : Velocity := fun p => if h : p ∈ total S then u ⟨p,h⟩ else 0
  have he (p : Pt) (hp : p ∈ total S) : v p = u ⟨p,hp⟩ := dif_pos hp
  have hr (i : Index) : v (rimAt i) = 0 :=
    (he _ (anchor S i).property).trans (hu.rim i)
  have hc : Contact (total S) v := by
    intro p hp q hq hd
    rw [he p hp,he q hq]
    exact hu.pair ⟨p,hp⟩ ⟨q,hq⟩ hd
  funext p
  change u p = 0
  rw [← he p.val p.property]
  rcases mem_union.mp p.property with h | h
  · exact hf _ hc hr _ h
  · obtain ⟨i,_,hi⟩ := mem_image.mp h
    rw [← hi,hr]

theorem step_dist {S : Finset Pt} (u : Pose S) (t : ℝ) (p q : ↥(total S)) :
    dist2 ((original S + t • u) p) ((original S + t • u) q) =
      dist2 p.val q.val + t*(2*dot (p.val-q.val) (u p-u q) + t*dist2 (u p) (u q)) := by
  simp only [Pi.add_apply,Pi.smul_apply,original,dist2,dot,Prod.fst_add,Prod.snd_add,
    Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

end Jammed.Plane.Alphabet
