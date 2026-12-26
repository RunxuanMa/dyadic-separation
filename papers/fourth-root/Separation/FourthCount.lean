import Separation.FourthSquare
import Separation.FourthLocal

/-! Counting incidences without testing the rank of the stress space.
One scalar contact equation can be discarded per round, while retaining
all future contacts as well as every wall and preserving injectivity. -/
noncomputable section
namespace Separation.Geometry.Fourth
open Deletion Filter Topology Set Distance Contact
open scoped Classical
variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E]
  {T : Finset (V × V)} {n : F → E} {b : F → ℝ} {s : ℝ} {x : V → E}

def pins (x : V → E) (n : F → E) (U : Finset (Incidence V F)) :=
  ∀ v, (∀ i ∈ U, rows x n i v = 0) → v = 0

omit [FiniteDimensional ℝ E] in
lemma covers_cone (ht : PairList T) {S : State V F} {v : V → E}
    (hv : ∀ i ∈ pattern T S, 0 ≤ rows x n i v) :
    Cone (A x) (B n) (pairs S) (walls S) v := by
  refine ⟨fun e he => ?_,fun w hw => hv (.inr w) (Finset.inr_mem_disjSum.mpr hw)⟩
  obtain ⟨i,j⟩ := e
  have he' := (mem_pairs S _).mp he
  rcases ht.covers i j he'.ne with h1|h1
  · exact hv (.inl (i,j)) (Finset.inl_mem_disjSum.mpr (Finset.mem_inter.mpr ⟨h1,he⟩))
  rw [reverse_A]
  exact hv (.inl (j,i)) (Finset.inl_mem_disjSum.mpr (Finset.mem_inter.mpr
    ⟨h1,(mem_pairs S _).mpr he'.symm⟩))

omit [FiniteDimensional ℝ E] in
lemma pins_of_descent (ht : PairList T) (hd : Descent T n b s x) :
    pins x n (pattern T (active x n b s)) := by
  intro v hv
  by_contra hn
  have h := hd v (covers_cone ht fun i hi => (hv i hi).ge) hn
  have h' := hd (-v) (covers_cone ht fun i hi => by rw [map_neg,hv i hi,neg_zero])
    (neg_ne_zero.mpr hn)
  rw [map_neg] at h'
  linarith

omit [FiniteDimensional ℝ E] in
lemma erase {S : State V F} {U : Finset (Incidence V F)} {e : V × V}
    (ht : PairList T) (hU : pattern T S ⊆ U) (h : pins x n U)
    (hf : Forced (model x n) S e.1 e.2) :
    pins x n (U.erase (.inl e)) := by
  intro v hv
  have aux (w : V → E) (hw : ∀ i ∈ U.erase (.inl e), rows x n i w = 0)
      (hp : 0 ≤ A x e w) : A x e w = 0 := by
    apply (forced_iff x n S e).mpr hf
    apply covers_cone ht
    intro i hi
    by_cases he : i = .inl e
    · subst i; exact hp
    exact (hw _ (Finset.mem_erase.mpr ⟨he,hU hi⟩)).ge
  apply h
  intro i hi
  by_cases he : i = .inl e
  · subst i
    change A x e v = 0
    rcases le_total 0 (A x e v) with hp|hp
    · exact aux _ hv hp
    have hh := aux (-v) (fun j hj => by rw [map_neg,hv j hj,neg_zero])
      (by rw [map_neg]; exact neg_nonneg.mpr hp)
    rw [map_neg,neg_eq_zero] at hh
    exact hh
  exact hv _ (Finset.mem_erase.mpr ⟨he,hi⟩)

omit [FiniteDimensional ℝ E] in
lemma shrink {S : State V F} {U : Finset (Incidence V F)} {e : V × V}
    (hU : pattern T S ⊆ U) (hn : ¬ (step (model x n) S).graph.Adj e.1 e.2) :
    pattern T (step (model x n) S) ⊆ U.erase (.inl e) := by
  rintro (a|w) hi
  · obtain ⟨hT,hp⟩ := Finset.mem_inter.mp (Finset.inl_mem_disjSum.mp hi)
    have ha := (mem_pairs _ _).mp hp
    have hne : Sum.inl a ≠ (Sum.inl e : Incidence V F) :=
      fun h => hn (by rwa [← Sum.inl.inj h])
    exact Finset.mem_erase.mpr ⟨hne,hU (Finset.inl_mem_disjSum.mpr
      (Finset.mem_inter.mpr ⟨hT,(mem_pairs S _).mpr ha.1⟩))⟩
  have hw := (mem_walls _ _).mp (Finset.inr_mem_disjSum.mp hi)
  exact Finset.mem_erase.mpr ⟨by simp,hU (Finset.inr_mem_disjSum.mpr
    ((mem_walls S _).mpr hw.1))⟩

theorem thin (hx : x ∈ Trace n b s) (ht : PairList T) (hd : Descent T n b s x)
    (j : ℕ) (hj : j ≤ rounds n b s x) :
    ∃ U : Finset (Incidence V F), pattern T (residual x n b s j) ⊆ U ∧ pins x n U ∧
      U.card + j = (pattern T (active x n b s)).card := by
  induction j with
  | zero => exact ⟨_,Finset.Subset.refl _,pins_of_descent ht hd,rfl⟩
  | succ j ih =>
    obtain ⟨U,hU,hu,hc⟩ := ih (Nat.le_of_succ_le hj)
    obtain ⟨i,k,he,hf,hn⟩ := lost_edge hx (Nat.lt_of_succ_le hj)
    have key : ∃ e ∈ T, (residual x n b s j).graph.Adj e.1 e.2 ∧
        Forced (model x n) (residual x n b s j) e.1 e.2 ∧
        ¬ (residual x n b s (j+1)).graph.Adj e.1 e.2 := by
      rcases ht.covers _ _ he.ne with h|h
      · exact ⟨(i,k),h,he,hf,hn⟩
      exact ⟨(k,i),h,he.symm,fun v hv => (row_symm _ v k i).trans (hf v hv),
        fun h' => hn h'.symm⟩
    obtain ⟨e,he',ha,hf',hn'⟩ := key
    have hm : Sum.inl e ∈ U := hU (Finset.inl_mem_disjSum.mpr
      (Finset.mem_inter.mpr ⟨he',(mem_pairs _ _).mpr ha⟩))
    refine ⟨U.erase (.inl e),shrink hU hn',erase ht hU hu hf',?_⟩
    have hh := Finset.card_erase_add_one hm
    omega

lemma card_pins {U : Finset (Incidence V F)} (hu : pins x n U) :
    Fintype.card V * Module.finrank ℝ E ≤ U.card := by
  let L : (V → E) →ₗ[ℝ] (↥U → ℝ) :=
    LinearMap.pi fun i => (rows x n i.val).toLinearMap
  have h : Function.Injective L := by
    intro v w he
    apply sub_eq_zero.mp
    apply hu
    intro i hi
    have h0 : L (v-w) = 0 := by rw [map_sub,he,sub_self]
    exact congrFun h0 ⟨i,hi⟩
  have hle := LinearMap.finrank_le_finrank_of_injective h
  rw [Module.finrank_pi,Module.finrank_pi_fintype] at hle
  simpa using hle

theorem local_count (hx : x ∈ Trace n b s) (ht : PairList T) (hd : Descent T n b s x) :
    Fintype.card V * Module.finrank ℝ E + rounds n b s x ≤ (pattern T (active x n b s)).card := by
  obtain ⟨U,_,hu,hc⟩ := thin hx ht hd _ le_rfl
  exact (Nat.add_le_add_right (card_pins hu) _).trans hc.le

theorem winner_count (ht : PairList T) (hw : Wide n b) (hs : 0 < s)
    (hc : IsCompact (Level (V := V) n b s 0)) (hx : x ∈ Winners T n b s) :
    Fintype.card V * Module.finrank ℝ E + rounds n b s x ≤ (pattern T (active x n b s)).card :=
  local_count hx.1 ht (negative_of_max (trace_subset_level n b s hx.1) hw (separated ht hs hx)
    ht.existsPair ht.covers (trace_local_max T n b s hc hx))

end Separation.Geometry.Fourth

namespace Separation.Fourth.Unit
open Geometry Geometry.Fourth
variable {m : ℕ} {s : ℝ}

def count (x : Fin m → Plane) (s : ℝ) :=
  (pattern (edges m) (active x inward offset (s^2))).card

theorem contacts (hm : 2 ≤ m) (hs : 0 < s) (hr : room m s)
    {x : Fin m → Plane} (hx : x ∈ Winners (edges m) inward offset (s^2))
    (h : HasFourth m s) : 2*m+2 ≤ count x s := by
  have h1 := ((criterion hm hs hr).mp h).1 x hx
  have h2 : 2 ≤ rounds inward offset (s^2) x := by
    by_contra! hn
    have h3 := released_at_depth interior hx
    rcases (show rounds inward offset (s^2) x = 0 ∨ rounds inward offset (s^2) x = 1
      by omega) with he|he
    · rw [he] at h3
      exact h3 (carries_initial h1)
    rw [he] at h3
    exact h3 h1
  have h3 := winner_count (once hm).1 Example10.square_wide (sq_pos_of_pos hs)
    (Compare.compact _) hx
  rw [Fintype.card_fin,finrank_euclideanSpace_fin] at h3
  rw [Nat.mul_comm m 2] at h3
  exact (Nat.add_le_add_left h2 _).trans h3

end Separation.Fourth.Unit
