import Jammed.Fill
import Jammed.Layout
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union

/-! # Two sorts of sockets, with common local coordinates -/

namespace Jammed.Plane
open Finset

/-- A false flag singles out a tile centre, a true flag a grid vertex. -/
abbrev Socket := Bool × Node

def hub (w : Bool) := if w then 27 else 26

def marks : Bool → Fill → List ℕ
  | false, none => [26,20,22,24]
  | false, some false => [26,20,21,22,23,24,25]
  | false, some true => [26,40,41,42,43,44,45]
  | true, none => [27,29,33,37]
  | true, some false => [27,29,31,33,35,37,39]
  | true, some true => [27,28,30,32,34,36,38]

def letters (w : Bool) (f : Fill) : Finset ℕ := (marks w f).toFinset

def slot (k : ℕ) : Option Bool :=
  if k < 20 then none else if 27 ≤ k ∧ k < 40 then some true else some false

theorem letter_card (w : Bool) (f : Fill) :
    (letters w f).card = if f = none then 4 else 7 := by
  cases w <;> rcases f with _ | ⟨_ | _⟩ <;> decide +kernel

theorem letter_spec {w : Bool} {f : Fill} {k : ℕ} (hk : k ∈ letters w f) :
    k ∈ anchors ∧ slot k = some w ∧ (w = false → k < 27 ∨ 40 ≤ k) := by
  have h : (marks w f).all (fun a => decide
      (a ∈ anchors ∧ slot a = some w ∧ (w = false → a < 27 ∨ 40 ≤ a))) = true := by
    cases w <;> rcases f with _ | ⟨_ | _⟩ <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h k (List.mem_toFinset.mp hk))

theorem ring_slot {k : ℕ} {w a : Bool} (h : ringType k = some (w,a)) :
    slot k = some w := by
  unfold ringType at h
  unfold slot
  split_ifs at * <;> simp_all <;> omega

theorem ok_compatible {k l : ℕ} (h : ok k l = true) : compatible k l := by
  intro w a b e g
  simp [ok,e,g] at h
  exact h

theorem letter_compatible {w : Bool} {f : Fill} {k l : ℕ}
    (hk : k ∈ letters w f) (hl : l ∈ letters w f) : compatible k l := by
  have h : (marks w f).all (fun i => (marks w f).all (ok i)) = true := by
    cases w <;> rcases f with _ | ⟨_ | _⟩ <;> decide +kernel
  exact ok_compatible (List.all_eq_true.mp
    (List.all_eq_true.mp h k (List.mem_toFinset.mp hk)) l (List.mem_toFinset.mp hl))

theorem letter_inj (w : Bool) {f g : Fill} (he : letters w f = letters w g) : f = g := by
  cases w <;> rcases f with _ | ⟨_ | _⟩ <;> rcases g with _ | ⟨_ | _⟩ <;>
    revert he <;> decide +kernel

theorem hub_mem (w : Bool) (f : Fill) : hub w ∈ letters w f := by
  cases w <;> rcases f with _ | ⟨_ | _⟩ <;> decide +kernel

theorem letter_tip {w : Bool} {f : Fill} {i : ℕ} (hi : i ∈ tips f) :
    ∃ k ∈ letters w f, xy k = add (xy (hub w)) (tip i) := by
  have h : (tips f).all (fun j => (marks w f).any (fun k =>
      xy k == add (xy (hub w)) (tip j))) = true := by
    cases w <;> rcases f with _ | ⟨_ | _⟩ <;> decide +kernel
  obtain ⟨k,hk,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp h i hi)
  exact ⟨k,List.mem_toFinset.mpr hk,eq_of_beq he⟩

theorem tip_letter {w : Bool} {f : Fill} {k : ℕ} (hk : k ∈ letters w f) :
    k = hub w ∨ ∃ i ∈ tips f, xy k = add (xy (hub w)) (tip i) := by
  have h : (marks w f).all (fun j => j == hub w || (tips f).any
      (fun i => xy j == add (xy (hub w)) (tip i))) = true := by
    cases w <;> rcases f with _ | ⟨_ | _⟩ <;> decide +kernel
  simpa only [Bool.or_eq_true,beq_iff_eq,List.any_eq_true] using
    List.all_eq_true.mp h k (List.mem_toFinset.mp hk)

theorem full_letter {k : ℕ} (b : Bool) (hk : k < 27) :
    idx b k < 20 ∨ idx b k ∈ letters false (some b) := by
  have h : (List.range 27).all (fun i => decide
      (idx b i < 20 ∨ idx b i ∈ letters false (some b))) = true := by
    cases b <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h k (List.mem_range.mpr hk))

def block (s : Socket) (f : Fill) : Finset Key := {s.2} ×ˢ letters s.1 f

@[simp] theorem mem_block {s : Socket} {f : Fill} {k : Key} :
    k ∈ block s f ↔ k.1 = s.2 ∧ k.2 ∈ letters s.1 f := by
  simp only [block, mem_product,mem_singleton]

theorem block_card (s : Socket) (f : Fill) :
    (block s f).card = if f = none then 4 else 7 := by
  simp [block,letter_card]

theorem block_unique {s t : Socket} {f g : Fill} {k : Key}
    (h : k ∈ block s f) (e : k ∈ block t g) : s = t := by
  obtain ⟨hs,hs'⟩ := mem_block.mp h
  obtain ⟨ht,ht'⟩ := mem_block.mp e
  exact Prod.ext (Option.some.inj ((letter_spec hs').2.1.symm.trans (letter_spec ht').2.1))
    (hs.symm.trans ht)

noncomputable section

def origin (s : Socket) := loc (s.2,hub s.1)

theorem centre_shift {w : Bool} {k i : ℕ} (a : Node)
    (h : xy k = add (xy (hub w)) (tip i)) :
    loc (a,k) = origin (w,a) + A i := by
  simp only [origin,loc,atTile,P,h,point_add,A,add_assoc]

theorem block_inside {s : Socket} {f : Fill} {S : Finset Pt}
    (h : ∀ k ∈ block s f, loc k ∈ S) : Inside S (origin s) f := by
  refine ⟨h (s.2,hub s.1) (mem_block.mpr ⟨rfl,hub_mem _ _⟩),fun i hi => ?_⟩
  obtain ⟨k,hk,e⟩ := letter_tip (w := s.1) hi
  rw [← centre_shift s.2 e]
  exact h _ (mem_block.mpr ⟨rfl,hk⟩)

theorem block_lock {s : Socket} {f : Fill} {S : Finset Pt} {v : Velocity}
    (h : Contact S v) (hc : Cage S v (origin s)) (hf : Inside S (origin s) f)
    {k : Key} (hk : k ∈ block s f) : v (loc k) = 0 := by
  rcases k with ⟨p,k⟩
  obtain ⟨he,hk'⟩ := mem_block.mp hk
  change p = s.2 at he
  subst p
  rcases tip_letter hk' with he | ⟨i,hi,he⟩
  · change k = _ at he
    subst k
    exact lock_hub h hc hf
  · rw [centre_shift _ he]
    exact lock_tips h hc hf i hi

end
end Jammed.Plane
