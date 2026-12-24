import Separation.Bezout
import Separation.IndependentRows
import Separation.StressCount
import Separation.EnvelopeFormula

/-! # Counting all weak local maximizers by undirected active subsystems -/
noncomputable section
namespace Separation.Geometry
open scoped RealInnerProductSpace
open Deletion Filter Topology Set Distance Contact
variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E]
  {T : Finset (V × V)} {n : F → E} {b : F → ℝ} {s : ℝ} {x : V → E}
  {K : Set (V → E)} {d : ℝ → ℝ} {k : ℕ}

open Quadratic
open scoped Classical

def equations (n : F → E) (b : F → ℝ) (s : ℝ) (U : Finset (Incidence V F)) (x : V → E) :
    U → ℝ := fun i => Sum.elim (fun e => ‖D e x‖^2 - s) (fun w => B n w x - b w.2) i.val

omit [FiniteDimensional ℝ E] [Fintype F] in
lemma eqn_derivative (U : Finset (Incidence V F)) :
    HasStrictFDerivAt (equations n b s U) (restricted (rows x n) U) x := by
  apply (hasStrictFDerivAt_pi (φ := fun i y => equations n b s U y i)
    (φ' := fun i => rows x n i.val)).mpr
  rintro ⟨e|w,_⟩
  · have hd := (D e (V := V) (E := E)).hasStrictFDerivAt (x := x)
    have hh := (hd.inner ℝ hd).sub_const s
    have hA : (fderivInnerCLM ℝ (D e x,D e x)).comp ((D e).prod (D e)) = A x e := by
      apply ContinuousLinearMap.ext
      intro v
      simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,fderivInnerCLM_apply]
      rw [real_inner_comm (D e x),← two_mul]
      rfl
    rw [hA] at hh
    simp only [real_inner_self_eq_norm_sq] at hh
    exact hh
  exact (B n w).hasStrictFDerivAt.sub_const _

omit [Fintype F] in
lemma subsystem_count (U : Finset (Incidence V F)) (hu : U.card = Module.finrank ℝ (V → E)) :
    (regular (equations n b s U)).Finite ∧
      (regular (equations n b s U)).ncard ≤ 2 ^ U.card := by
  let e := Fintype.equivOfCardEq (α := Fin (Module.finrank ℝ (V → E))) (β := U) (by simp [hu])
  let c := (Module.finBasis ℝ (V → E)).reindex e
  have hp (i : U) : (fun y => equations n b s U y i) ∈ space (chart c) 2 := by
    rcases i with ⟨p|w,h⟩
    · exact (space _ _).sub_mem (norm_sq_mem c (D p)) (constant_mem s)
    exact (space _ _).sub_mem (increase (show 1 ≤ 2 by decide) (linear_mem c (B n w)))
      (constant_mem (b w.2))
  simpa only [Fintype.card_coe] using real_bezout (equations n b s U) c hp

def localMaxima (T : Finset (V × V)) (n : F → E) (b : F → ℝ) (s : ℝ) :=
  {x | RealFeas n b s x 0 ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ z : V → E, ‖z‖ < δ →
      RealFeas n b s (x+z) 0 → score T (x+z) ≤ score T x}

omit [FiniteDimensional ℝ E] in
theorem regular_subsystem (ht : PairList T) (hw : Wide n b) (hs : 0 < s)
    (hx : x ∈ localMaxima T n b s) {P : Finset (V × V)}
    (hc : ∀ i j, i ≠ j → (i,j) ∈ P ∨ (j,i) ∈ P) :
    ∃ U ⊆ P.disjSum (Finset.univ : Finset (V × F)),
      U.card = Module.finrank ℝ (V → E) ∧ x ∈ regular (equations n b s U) := by
  let S := active x n b s
  have ha := active_rank ht hw hs hx.1 hx.2
  have h (v) (hv : ∀ i ∈ pattern P S, rows x n i v = 0) : v = 0 := by
    apply ha
    rw [map_zero]
    funext i
    rcases i with ⟨⟨i,j⟩,he⟩|⟨w,hw⟩
    · change A x (i,j) v = 0
      have hij := (mem_pairs S (i,j)).mp he
      rcases hc i j hij.1 with h|h
      · exact hv (.inl (i,j)) (Finset.inl_mem_disjSum.mpr (Finset.mem_inter.mpr ⟨h,he⟩))
      rw [reverse_A]
      exact hv (.inl (j,i)) (Finset.inl_mem_disjSum.mpr
        (Finset.mem_inter.mpr ⟨h,(mem_pairs _ _).mpr hij.symm⟩))
    exact hv (.inr w) (Finset.inr_mem_disjSum.mpr hw)
  obtain ⟨U,hU,hc,hr⟩ := square_subsystem _ _ h
  refine ⟨U,?_,hc,?_,_,eqn_derivative U,hr⟩
  · rintro (e|w) hm
    · exact Finset.inl_mem_disjSum.mpr (Finset.mem_inter.mp (Finset.inl_mem_disjSum.mp (hU hm))).1
    exact Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)
  funext i
  rcases i with ⟨e|w,hi⟩
  · exact sub_eq_zero.mpr (((mem_pairs _ _).mp
      (Finset.mem_inter.mp (Finset.inl_mem_disjSum.mp (hU hi))).2)).2
  exact sub_eq_zero.mpr ((mem_walls _ _).mp (Finset.inr_mem_disjSum.mp (hU hi)))

lemma counted_cover {X I : Type*} {U : Set X} (S : Finset I) (Y : I → Set X) (N : ℕ)
    (hc : ∀ x ∈ U, ∃ i ∈ S, x ∈ Y i)
    (hb : ∀ i ∈ S, (Y i).Finite ∧ (Y i).ncard ≤ N) :
    U.Finite ∧ U.ncard ≤ N * S.card := by
  classical
  let f (i : S) := (hb i i.property).1.toFinset
  let L := S.attach.biUnion f
  have hl : U ⊆ ↑L := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := hc x hx
    exact Finset.mem_biUnion.mpr ⟨⟨i,hi⟩,Finset.mem_attach ..,by simpa [f] using hx⟩
  refine ⟨L.finite_toSet.subset hl,(Set.ncard_le_ncard hl L.finite_toSet).trans ?_⟩
  rw [Set.ncard_coe_finset]
  calc
    L.card ≤ ∑ i ∈ S.attach, (f i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ S.attach, N := Finset.sum_le_sum (fun i _ => by
      have h := (hb i i.property).2
      rw [Set.ncard_eq_toFinset_card _ (hb i i.property).1] at h
      exact h)
    _ = N * S.card := by simp [mul_comm]

/-- The parameter s is the squared distance. The result counts labelled
local maximizers, including weak and nonglobal local maxima. -/
theorem local_maxima_count (ht : PairList T) (hw : Wide n b) (hs : 0 < s) :
    (localMaxima T n b s).Finite ∧ (localMaxima T n b s).ncard ≤
      2 ^ (Fintype.card V * Module.finrank ℝ E) *
        (Fintype.card V * Fintype.card F + (Fintype.card V).choose 2).choose
          (Fintype.card V * Module.finrank ℝ E) := by
  obtain ⟨P,hP,hcov,_⟩ := orientations V
  let R := P.disjSum (Finset.univ : Finset (V × F))
  let m := Module.finrank ℝ (V → E)
  have hc : ∀ x ∈ localMaxima T n b s, ∃ U ∈ Finset.powersetCard m R,
      x ∈ regular (equations n b s U) := by
    intro x hx
    obtain ⟨U,hU,he,hr⟩ := regular_subsystem ht hw hs hx hcov
    exact ⟨U,Finset.mem_powersetCard.mpr ⟨hU,he⟩,hr⟩
  have hh := counted_cover _ _ (2^m) hc (fun U h => by
    have he := (Finset.mem_powersetCard.mp h).2
    simpa only [he] using subsystem_count (n := n) (b := b) (s := s) U he)
  have hR : R.card = Fintype.card V * Fintype.card F + (Fintype.card V).choose 2 := by
    simp [R,hP,add_comm]
  rwa [Finset.card_powersetCard,hR,show m = Fintype.card V * Module.finrank ℝ E by
    simp [m,Module.finrank_pi_fintype]] at hh

end Separation.Geometry
