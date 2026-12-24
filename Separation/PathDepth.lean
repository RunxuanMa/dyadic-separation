import Separation.Prefix

/-! # Exact depth of the same polytope used for global attainment -/
noncomputable section
namespace Separation.Path
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
variable {F : Type} {d i j k : ℕ} {n : F → Space d} {b : F → ℝ}
open Geometry Deletion
variable {S : State (Site d) F} {m : ℕ} {v : Tuple d}

lemma Prefix.last_free (h : Prefix n b m S) (H : Represents n b) (hd : 2 ≤ d)
    {i j : Site d} (hij : i.val+1 = j.val) (hj : j.val = m) :
    ¬ Retained (model (base d) n) S i j := by
  let w : Tuple d := fun a => if a = j then dir d j else 0
  have hw : w j = dir d j := if_pos rfl
  have hz (a : Site d) (ha : a.val < m) : w a = 0 :=
    if_neg (fun e => by subst a;omega)
  have he (a c : Site d) (hac : a < c) (hc : S.graph.Adj a c) :
      0 ≤ row (model (base d) n) w a c := by
    obtain ⟨ha,hl⟩ := (h.1 a c hac).mp hc
    rw [row_formula n w a c ha,hz a (by omega),inner_zero_right,sub_zero]
    rcases hl.eq_or_lt with e|e
    · have ec : c = j := Fin.ext (e.trans hj.symm)
      rw [ec,hw,← ec,← ha,orth hd (by omega)]
    rw [hz c e,inner_zero_right]
  have had : Deletion.Admissible (model (base d) n) S w := by
    constructor
    · intro a c hac
      rcases lt_or_gt_of_ne hac.ne with h'|h'
      · exact he a c h' hac
      rw [row_symm]
      exact he c a h' hac.symm
    intro a f hfa
    by_cases e : a = j
    · subst a
      rw [hw]
      exact edge_velocity H hd j f ((h.2 _ hj.le _).mp hfa)
    rw [show w a = 0 from if_neg e,(model (base d) n).wall_zero]
  intro hr
  have h1 := hr w had
  rw [hz _ (by omega),hw] at h1
  have h2 := dir_norm hd (Nat.le_of_lt_succ j.isLt)
  rw [← h1,norm_zero] at h2
  exact zero_ne_one h2

lemma Prefix.drop [Fintype F] (h : Prefix n b m S) (H : Represents n b) (hd : 2 ≤ d)
    (hm : m ≤ d) (hp : 0 < m) :
    Prefix n b (m-1) (step (model (base d) n) S) := by
  constructor
  · intro i j hij
    change S.graph.Adj i j ∧ Retained (model (base d) n) S i j ↔ _
    rw [h.1 _ _ hij]
    constructor
    · rintro ⟨⟨he,hl⟩,hr⟩
      exact ⟨he,by have hn : j.val ≠ m := fun e => h.last_free H hd he e hr;omega⟩
    rintro ⟨he,hl⟩
    exact ⟨⟨he,by omega⟩,fun v hv =>
      (h.fixed H hd hv i hm (by omega)).trans (h.fixed H hd hv j hm (by omega)).symm⟩
  intro i hi f
  constructor
  · exact fun hw => (h.2 i (by omega) f).mp hw.1
  intro he
  refine ⟨(h.2 i (by omega) f).mpr he,?_⟩
  intro v hv
  rw [h.fixed H hd hv i hm (by omega),(model (base d) n).wall_zero]

lemma Prefix.nonterminal [Fintype F] (h : Prefix n b m S) (H : Represents n b)
    (hd : 2 ≤ d) (hm : m ≤ d) (hp : 0 < m) : ¬ Terminal (model (base d) n) S := by
  let i : Site d := ⟨m-1,by omega⟩
  let j : Site d := ⟨m,by omega⟩
  have hij : i.val+1 = j.val := by change m-1+1 = m;omega
  have hlt : i < j := by change i.val < j.val;omega
  have he := (h.1 i j hlt).mpr ⟨hij,le_rfl⟩
  rintro (ho|hl)
  · apply ho _ _ he
    intro v hv
    obtain ⟨h1,h2⟩ := h.axial H hd hv i j hij le_rfl
    rw [row_formula n v i j hij,h1,h2,sub_zero]
  exact h.last_free H hd hij rfl (hl i j he)

theorem deletion_prefix [Fintype F] (H : Represents n b) (hd : 2 ≤ d) (hk : k ≤ d) :
    Prefix n b (d-k) (iterate (model (base d) n) (active (base d) n b 1) k) := by
  induction k with
  | zero => exact initial n b
  | succ k ih =>
    rw [iterate_succ,show d-(k+1) = d-k-1 by omega]
    exact (ih (by omega)).drop H hd (by omega) (by omega)

theorem exact_rounds [Fintype F] (H : Represents n b) (hd : 2 ≤ d) :
    Geometry.rounds n b 1 (base d) = d := by
  let P := model (base d) n
  let S := active (base d) n b 1
  change depth P S = d
  have h : depth P S ≤ d := by
    simpa [Site,Nat.card_eq_fintype_card] using depth_le_card_sub_one P S
  by_contra hn
  exact (deletion_prefix H hd h).nonterminal H hd (by omega) (by omega) (terminal_depth P S)

/-- Unconditional realization, with an exact finite ambient halfspace description. -/
theorem realized_depth (hd : 2 ≤ d) :
    ∃ (F : Type) (_ : Fintype F) (n : F → Space d) (b : F → ℝ),
      Represents n b ∧ Geometry.rounds n b 1 (base d) = d ∧
      ∀ k ≤ d, Prefix n b (d-k) (iterate (model (base d) n) (active (base d) n b 1) k) := by
  obtain ⟨F,hf,n,b,H⟩ := wall_exists d
  exact ⟨F,hf,n,b,H,exact_rounds H hd,fun _ h => deletion_prefix H hd h⟩

end Separation.Path
