import Separation.JumpCross

/-! # Size of a contact component which joins opposite walls -/
noncomputable section
namespace Separation.Square.Jump
open Cube Geometry Finset
open scoped Classical

private lemma exits {V : Type*} {r : V → V → Prop} {u v : V}
    (hp : Relation.ReflTransGen r u v) (S : Finset V) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ i ∈ S, ∃ j ∉ S, r i j := by
  induction hp with
  | refl => exact (hv hu).elim
  | @tail i j _ he ih =>
    by_cases hi : i ∈ S
    · exact ⟨i,hi,j,hv,he⟩
    exact ih hi

variable {n : ℕ} {t : ℝ} {x : Fin n → Plane}

def component (x : Fin n → Plane) (t : ℝ) (i : Fin n) : Finset (Fin n) :=
  univ.filter (Relation.ReflTransGen (edge x (t^2)) i)

lemma mem_component {i j : Fin n} :
    j ∈ component x t i ↔ Relation.ReflTransGen (edge x (t^2)) i j :=
  by simp [component]

lemma spanning_size (ht : 0 < t) {a : Fin 2} {i j : Fin n}
    (hi : x i a = 0) (hj : x j a = 1)
    (hc : Relation.ReflTransGen (edge x (t^2)) i j) :
    1 + 1/t ≤ ((component x t i).card : ℝ) := by
  let C := component x t i
  by_contra! h
  have bound : ((C.card:ℝ)-1)*t < 1 :=
    (lt_div_iff₀ ht).mp (by change (C.card:ℝ) < _ at h;linarith)
  have build (k : ℕ) (hk : k ≤ C.card) :
      ∃ S : Finset (Fin n), S ⊆ C ∧ i ∈ S ∧ S.card = k+1 ∧
        ∀ u ∈ S, x u a ≤ k*t := by
    induction k with
    | zero =>
      refine ⟨{i},singleton_subset_iff.mpr (mem_component.mpr .refl),
        mem_singleton_self _,card_singleton _,?_⟩
      simp [hi]
    | succ k ih =>
      obtain ⟨S,hs,hi',hk',hb⟩ := ih (by omega)
      have hj' : j ∉ S := by
        intro h'
        have hn : (k:ℝ)+1 ≤ C.card := by exact_mod_cast hk
        have hl := mul_le_mul_of_nonneg_right hn ht.le
        linarith only [bound,hl,hj,hb j h']
      obtain ⟨u,hu,v,hv,he⟩ := exits hc S hi' hj'
      have hv' : v ∈ C := mem_component.mpr ((mem_component.mp (hs hu)).tail he)
      refine ⟨insert v S,insert_subset hv' hs,mem_insert_of_mem hi',?_,?_⟩
      · rw [card_insert_of_notMem hv,hk']
      intro w hw
      rw [Nat.cast_succ]
      rcases mem_insert.mp hw with rfl|h'
      · have hxy := PiLp.norm_apply_le (x u-x w) a
        have hlen := (sq_eq_sq₀ (norm_nonneg _) ht.le).mp he.2
        rw [Real.norm_eq_abs,PiLp.sub_apply,hlen,abs_le] at hxy
        linarith only [hb u hu,hxy.1]
      linarith only [hb w h',ht]
  obtain ⟨S,hS,_,hs,_⟩ := build C.card le_rfl
  exact Nat.not_succ_le_self C.card (hs.symm.trans_le (card_le_card hS))

theorem crosses_size (ht : t ∈ breaks n) (hx : Old (allPairs (Fin n)) N B t x) :
    ∃ a : Fin 2, ∃ i j, x i a = 0 ∧ x j a = 1 ∧ j ∈ component x t i ∧
      1 + 1/t ≤ ((component x t i).card : ℝ) := by
  obtain ⟨a,i,j,hi,hj,hc⟩ := crosses ht hx
  exact ⟨a,i,j,hi,hj,mem_component.mpr hc,spanning_size (pos_of_break ht) hi hj hc⟩

theorem crosses_sqrt (ht : t ∈ breaks n) (hx : Old (allPairs (Fin n)) N B t x) :
    ∃ a : Fin 2, ∃ i j, x i a = 0 ∧ x j a = 1 ∧ j ∈ component x t i ∧
      (Real.sqrt n + 1)/2 ≤ ((component x t i).card : ℝ) := by
  obtain ⟨a,i,j,hi,hj,hc,hs⟩ := crosses_size ht hx
  have hp := pos_of_break ht
  have hbox (k) := inside_iff.mpr (hx.1.2 k)
  have hd (k l) (he : k ≠ l) : t ≤ ‖x k-x l‖ := by
    nlinarith [hx.1.1 _ _ he,norm_nonneg (x k-x l)]
  have h := upper_scale hp hbox hd
  rw [Fintype.card_fin] at h
  have h' : (Real.sqrt n-1)/2 ≤ 1/t := (le_div_iff₀ hp).mpr (by linarith)
  exact ⟨a,i,j,hi,hj,hc,by linarith⟩

end Separation.Square.Jump
