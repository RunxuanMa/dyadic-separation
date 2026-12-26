import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-! # Exploring a finite set by local data

The label of a key contains its outgoing offset mask and arbitrary additional
data. Beginning at key zero, the set of data already read determines the next
key to query. A table on n keys can therefore be encoded by n labels. The
choice of a next key is fixed once for the decoder.
-/

noncomputable section
namespace Jammed.Counting
open Finset
open scoped Classical

variable {I K B L : Type*} [Zero K] [Add K]

/-- Directed reachability by propagating arbitrary predicates. -/
def Reached (δ : B → K) (k : I → K) (o j : I) : Prop :=
  ∀ P : I → Prop, (∀ i l b, k i + δ b = k l → P i → P l) → P o → P j

omit [Zero K] in
theorem reached_start (δ : B → K) (k : I → K) (o : I) : Reached δ k o o :=
  fun _ _ h => h

omit [Zero K] in
theorem Reached.step {δ : B → K} {k : I → K} {o i j : I} (h : Reached δ k o i)
    {b : B} (he : k i + δ b = k j) : Reached δ k o j :=
  fun P hs ho => hs i j b he (h P hs ho)

/-- A layout that can be explored from key zero using the permitted offsets. -/
structure Accessible (δ : B → K) (k : I → K) (o : I) : Prop where
  inj : Function.Injective k
  start : k o = 0
  all : ∀ i, Reached δ k o i

abbrev Label (B L : Type*) := (B → Prop) × L

/-- A recorded entry contains a key, its occupied offsets and its payload. -/
def entry (δ : B → K) (k : I → K) (m : I → L) (i : I) : K × Label B L :=
  (k i, (fun b => ∃ j, k i + δ b = k j), m i)

/-- A queryable key is absent and is either the origin or a known neighbour. -/
def Ready (δ : B → K) (D : Finset (K × Label B L)) (z : K) : Prop :=
  (z = 0 ∨ ∃ w ∈ D, ∃ b, w.2.1 b ∧ w.1 + δ b = z) ∧ ∀ w ∈ D, w.1 ≠ z

def query (δ : B → K) (D : Finset (K × Label B L)) : K :=
  if h : ∃ z, Ready δ D z then Classical.choose h else 0

/-- Decode by reading the suffix first. -/
def decode (δ : B → K) : (n : ℕ) → (Fin n → Label B L) → Finset (K × Label B L) :=
  Nat.rec (motive := fun n => (Fin n → Label B L) → Finset (K × Label B L))
    (fun _ => ∅) (fun _ prev f =>
      let D := prev (fun i => f i.succ)
      insert (query δ D, f 0) D)

theorem decode_step (δ : B → K) (n : ℕ) (f : Fin (n+1) → Label B L) :
    decode δ (n+1) f =
      let D := decode δ n (fun i => f i.succ)
      insert (query δ D, f 0) D := rfl

variable {δ : B → K} {k : I → K} {o : I} [Fintype I]

theorem Accessible.entry_card (h : Accessible δ k o) (m : I → L) :
    (univ.image (entry δ k m)).card = Fintype.card I := by
  rw [card_image_of_injective _ (show Function.Injective (entry δ k m) from
    fun _ _ e => h.inj (congrArg Prod.fst e)), card_univ]

/-- Every proper partial table admits a new legal query. -/
theorem Accessible.next_entry (h : Accessible δ k o) (m : I → L)
    (D : Finset (K × Label B L)) (hd : D ⊆ univ.image (entry δ k m))
    (hc : D.card < Fintype.card I) :
    ∃ i, query δ D = k i ∧ entry δ k m i ∉ D := by
  have fresh (i : I) (hi : entry δ k m i ∉ D) : ∀ w ∈ D, w.1 ≠ k i := by
    intro w hw
    obtain ⟨j, _, rfl⟩ := mem_image.mp (hd hw)
    intro he
    exact hi ((h.inj he) ▸ hw)
  have hex : ∃ z, Ready δ D z := by
    by_contra hn
    have ho : entry δ k m o ∈ D := by
      by_contra he
      exact hn ⟨k o, Or.inl h.start, fresh o he⟩
    have hall (i : I) : entry δ k m i ∈ D := by
      refine h.all i (fun j => entry δ k m j ∈ D) ?_ ho
      intro j l b he hj
      by_contra hl
      exact hn ⟨k l, Or.inr ⟨entry δ k m j, hj, b, ⟨l, he⟩, he⟩, fresh l hl⟩
    have hsub : univ.image (entry δ k m) ⊆ D := by
      intro w hw
      obtain ⟨i, _, rfl⟩ := mem_image.mp hw
      exact hall i
    exact hc.not_ge ((h.entry_card m).symm.le.trans (card_le_card hsub))
  have hq : Ready δ D (query δ D) := by
    rw [query, dif_pos hex]
    exact Classical.choose_spec hex
  have hx : ∃ i, query δ D = k i := by
    rcases hq.1 with hz | ⟨w, hw, b, hb, he⟩
    · exact ⟨o, hz.trans h.start.symm⟩
    · obtain ⟨j, _, rfl⟩ := mem_image.mp (hd hw)
      obtain ⟨l, hl⟩ := hb
      exact ⟨l, he.symm.trans hl⟩
  obtain ⟨i, hi⟩ := hx
  exact ⟨i, hi, fun hw => hq.2 (entry δ k m i) hw hi.symm⟩

/-- Exactly one label per key suffices, even when arbitrary payloads are kept. -/
theorem Accessible.encode (h : Accessible δ k o) (m : I → L) :
    ∃ f : Fin (Fintype.card I) → Label B L,
      decode δ _ f = univ.image (entry δ k m) := by
  have build (t : ℕ) (ht : t ≤ Fintype.card I) :
      ∃ f : Fin t → Label B L, decode δ t f ⊆ univ.image (entry δ k m) ∧
        (decode δ t f).card = t := by
    induction t with
    | zero => exact ⟨Fin.elim0, empty_subset _, card_empty⟩
    | succ t ih =>
      obtain ⟨f, hf, hc⟩ := ih (Nat.le_of_succ_le ht)
      obtain ⟨i, hi, hn⟩ := h.next_entry m _ hf (hc.trans_lt ht)
      refine ⟨Fin.cons (α := fun _ => Label B L) (entry δ k m i).2 f, ?_⟩
      simp only [decode_step, Fin.cons_succ, Fin.cons_zero, hi]
      change insert (entry δ k m i) (decode δ t f) ⊆ _ ∧
        (insert (entry δ k m i) (decode δ t f)).card = _
      exact ⟨insert_subset (mem_image_of_mem _ (mem_univ i)) hf,
        (card_insert_of_notMem hn).trans (congrArg Nat.succ hc)⟩
  obtain ⟨f, hf, hc⟩ := build _ le_rfl
  exact ⟨f, eq_of_subset_of_card_le hf ((h.entry_card m).trans hc.symm).le⟩

end Jammed.Counting
