import Separation.Fourth16

/-! # Unfolding the actual contact jet at depth two -/
noncomputable section
namespace Separation.Fourth.Example16
open Deletion Geometry Contact
open scoped RealInnerProductSpace
abbrev Motion := Velocity 16
abbrev St := State V Face
abbrev S0 := start data
abbrev S1 := nextState data
abbrev S2 := step (M data) S1

def layer (S : St) (m : ℝ) (v w : Motion) : Prop :=
  ∀ i j, S.graph.Adj i j → ¬Retained (M data) S i j → Forced (M data) S i j →
    m ≤ A X (i,j) w + ‖v i - v j‖^2

structure Form (u v w : Motion) : Prop where
  h0 : Admissible (M data) S0 u
  h1 : Admissible (M data) S1 v
  h2 : Admissible (M data) S2 w
  first : layer S0 0 u v
  second : layer S1 1 v w

lemma peel (S : St) (k : ℕ) (v : Motion) :
    Jet (A X) D (B inward) (pairs S) (walls S) (k+1) v ↔
      Admissible (M data) S v ∧ ∃ w, layer S (rhs k) v w ∧
        Jet (A X) D (B inward) (pairs (step (M data) S)) (walls (step (M data) S)) k w := by
  constructor
  · intro h
    cases h with
    | @next _ _ P W _ _ w hp hw hv ht hj =>
      have ep : P = pairs (step (M data) S) := by
        ext e; exact (hp e).trans (pair_update X inward S e).symm
      have ew : W = walls (step (M data) S) := by
        ext e; exact (hw e).trans (wall_update X inward S e).symm
      subst P W
      refine ⟨(cone_iff X inward S v).mp hv,w,?_,hj⟩
      intro i j he hn hf
      exact ht (i,j) ((mem_pairs _ _).mpr he)
        (fun e => hn ((mem_pairs _ _).mp e).2) ((forced_iff X inward S _).mpr hf)
  rintro ⟨hv,w,ht,hj⟩
  refine Jet.next (pair_update X inward S) (wall_update X inward S)
    ((cone_iff X inward S v).mpr hv) ?_ hj
  intro e he hn hf
  have he' := (mem_pairs _ _).mp he
  exact ht e.1 e.2 he' (fun h => hn ((mem_pairs _ _).mpr ⟨he',h⟩))
    ((forced_iff X inward S e).mp hf)

lemma jet_form (u : Motion) :
    jetAt inward offset (level data) X u ↔ ∃ v w, Form u v w := by
  unfold jetAt
  rw [show rounds inward offset (level data) X = 2 from depth_eq]
  change Jet (A X) D (B inward) (pairs S0) (walls S0) (1+1) u ↔ _
  rw [peel]
  constructor
  · rintro ⟨hu,v,h1,hv⟩
    obtain ⟨hv,w,h2,hw⟩ := (peel S1 0 v).mp hv
    refine ⟨v,w,hu,hv,?_,h1,h2⟩
    cases hw with
    | last _ hwall =>
      exact ⟨fun i j he => (checked.empty_after_two i j he).elim,
        fun i f he => hwall (i,f) ((mem_walls _ _).mpr he)⟩
  rintro ⟨v,w,h⟩
  refine ⟨h.h0,v,h.first,(peel S1 0 v).mpr ⟨h.h1,w,h.second,?_⟩⟩
  apply Jet.last
  · intro e he
    exact (checked.empty_after_two _ _ ((mem_pairs _ _).mp he)).elim
  intro e he
  exact h.h2.2 e.1 e.2 ((mem_walls _ _).mp he)

lemma A_as_test (e : V × V) (v : Motion) :
    A X e v = (2/val data.L) * test data.P v (.edge e.1 e.2) := by
  rw [row_eq X inward,calc_edge_row checked]
  have h := checked.side_pos.ne'
  change 2 * row (M data) v e.1 e.2 = _
  field_simp

lemma retained_at_zero {i j : V} (h : S0.graph.Adj i j) :
    Retained (M data) S0 i j ↔ i ≠ 5 ∧ j ≠ 5 := by
  constructor
  · intro hr
    have he := hr _ checked.first_motion
    have h5 : move data.u 5 ≠ 0 := by
      intro eq
      have e : val (1,0) = 0 := congrArg (fun z : Plane => z 0) eq
      norm_num [val] at e
    constructor
    · rintro rfl
      exact h5 (he.trans (fixed checked.first_motion (Ne.symm h.1)))
    rintro rfl
    exact h5 (he.symm.trans (fixed checked.first_motion h.1))
  rintro ⟨hi,hj⟩ v hv
  exact (fixed hv hi).trans (fixed hv hj).symm

lemma head_eq {u : Motion} (h : Admissible (M data) S0 u) :
    ∃ t : ℝ, 0 ≤ t ∧ u = t • move data.u := by
  by_cases he : u = 0
  · exact ⟨0,le_rfl,by simp [he]⟩
  obtain ⟨eq,hp⟩ := ray h he
  refine ⟨u 5 0,hp.le,?_⟩
  funext i
  by_cases hi : i = 5
  · subst i
    ext j
    fin_cases j
    · change u 5 0 = u 5 0 * val (1,0)
      simp [val]
    change u 5 1 = u 5 0 * val (1,0)
    simp [eq,val]
  rw [Pi.smul_apply,fixed h hi,fixed checked.first_motion hi,smul_zero]

end Separation.Fourth.Example16
end
