import Jammed.GeneralCountingGrid
import Jammed.GeneralPhysical

/-! # Recovering a fully jammed packing from a finite word

Each letter records occupation and contact masks for the bounded offsets and
two wall masks. The integer keys can change when assembling disconnected
components. Their sole use here is to address the contact records.
-/

noncomputable section
namespace Jammed.Counting
open Finset Physical
open scoped Classical

abbrev Payload (A : Type*) [Fintype A] := (A → Prop) × (A → Prop) × (Offset A → Prop)
abbrev Letter (A : Type*) [Fintype A] := Label (Offset A) (Payload A)

variable {I J A : Type*} [Fintype A] {r s : ℝ} {x : I → A → ℝ} {y : J → A → ℝ}
  {n : ℕ} {f : Fin n → Letter A}

/-- Distinct masks record low and high walls. The last mask records true
contacts, as opposed to mere adjacency in the integer layout. -/
def marks (r : ℝ) (x : I → A → ℝ) (k : I → A → ℤ) (i : I) : Payload A :=
  (fun a => x i a = r, fun a => x i a = 1 - r,
    fun b => ∃ j, k i + move A b = k j ∧ Touch r x i j)

variable [Fintype I] [Fintype J]

def Represents (r : ℝ) (x : I → A → ℝ) (f : Fin n → Letter A) : Prop :=
  ∃ k : I → A → ℤ, Function.Injective k ∧ Covers (move A) k (Touch r x) ∧
    decode (move A) n f = univ.image (entry (move A) k (marks r x k))

theorem exists_word [Nonempty A] [Nonempty I] (hr : 0 < r) (hx : Packing r x) :
    ∃ g : Fin (Fintype.card I) → Letter A, Represents r x g := by
  obtain ⟨o⟩ := ‹Nonempty I›
  obtain ⟨k, ha, hc⟩ := exists_layout hr hx o
  obtain ⟨g, hg⟩ := ha.encode (marks r x k)
  refine ⟨g, k, ha.inj, hc, hg.trans ?_⟩
  ext w
  simp only [mem_image]

/-- A shared word carries every labelled wall and contact to the other packing. -/
theorem Represents.link (hx : Represents r x f) (hy : Represents s y f) :
    ∃ e : I → J, Included r x s (fun i => y (e i)) := by
  obtain ⟨k, _, hc, hk⟩ := hx
  obtain ⟨l, hl, _, hy'⟩ := hy
  have match_key (i : I) : ∃ j : J,
      entry (move A) k (marks r x k) i = entry (move A) l (marks s y l) j := by
    have hmem : entry (move A) k (marks r x k) i ∈
        univ.image (entry (move A) l (marks s y l)) := by
      rw [← hy', hk]
      exact mem_image_of_mem _ (mem_univ i)
    obtain ⟨j, _, hj⟩ := mem_image.mp hmem
    exact ⟨j, hj.symm⟩
  choose e he using match_key
  have keys (i : I) : k i = l (e i) := congrArg Prod.fst (he i)
  have info (i : I) : marks r x k i = marks s y l (e i) :=
    congrArg (fun w => w.2.2) (he i)
  refine ⟨e, ?_⟩
  constructor
  · intro i a ha
    have h : (marks r x k i).1 a := ha
    rw [info i] at h
    exact h
  · intro i a ha
    have h : (marks r x k i).2.1 a := ha
    rw [info i] at h
    exact h
  · intro i j hij heq
    obtain ⟨b, hb⟩ := hc i j ⟨hij, heq⟩
    have h : (marks r x k i).2.2 b := ⟨j, hb, hij, heq⟩
    rw [info i] at h
    obtain ⟨u, hu, ht⟩ := h
    rw [keys i, keys j] at hb
    obtain rfl : u = e j := hl (hu.symm.trans hb)
    exact ht.2

variable [Nonempty A] [Nonempty I]

/-- A comparison with the realization of smaller radius. A single touched
upper wall recovers the width, including the one-ball case of zero width. -/
theorem Represents.compare (hx : Represents r x f) (hy : Represents s y f)
    (hp : Packing r x) (hj : StrictMaximum r x) (hs : 0 ≤ s) (hle : s ≤ r) :
    r = s ∧ Set.range x ⊆ Set.range y := by
  obtain ⟨e, he⟩ := hx.link hy
  have hr := hj.isolated.rigid (packing_iff.mp hp)
  have hc := he.activeLE
  have heq := hr.eq_of_activeLE hc (by linarith only [hle])
    (pow_le_pow_left₀ (mul_nonneg zero_le_two hs)
      (mul_le_mul_of_nonneg_left hle zero_le_two) 2)
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨i, hi⟩ := hr.exists_upper a
  have hw := hi.symm.trans ((congrFun (congrFun heq i) a).trans (hc.hi i a hi))
  have h : r = s := by linarith only [hw]
  subst s
  have hxy : x = fun j => y (e j) := by
    simpa only [place_center] using congrArg (place r) heq
  refine ⟨rfl, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact ⟨e j, (congrFun hxy j).symm⟩

/-- A word identifies the radius and the entire unordered set of centres. -/
theorem Represents.unique [Nonempty J] (hx : Represents r x f) (hy : Represents s y f)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hp : Packing r x) (hq : Packing s y)
    (hj : StrictMaximum r x) (hk : StrictMaximum s y) :
    r = s ∧ Set.range x = Set.range y := by
  have h : r = s := by
    rcases le_total s r with h | h
    · exact (hx.compare hy hp hj hs h).1
    · exact (hy.compare hx hq hk hr h).1.symm
  exact ⟨h, Set.Subset.antisymm (hx.compare hy hp hj hs h.ge).2
    (hy.compare hx hq hk hr h.le).2⟩

end Jammed.Counting
