import Separation.PathWalls

/-! # Every contact in a surviving prefix is forced and all earlier sites are fixed -/
noncomputable section
namespace Separation.Path
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
variable {F : Type} {d i j k : ℕ} {n : F → Space d} {b : F → ℝ}
open Geometry Deletion
variable {S : State (Site d) F} {m : ℕ} {v : Tuple d}

def Prefix (n : F → Space d) (b : F → ℝ) (m : ℕ) (S : State (Site d) F) :=
  (∀ i j : Site d, i < j → (S.graph.Adj i j ↔ i.val+1 = j.val ∧ j.val ≤ m)) ∧
  (∀ i : Site d, i.val ≤ m → ∀ f, S.walls i f ↔ ⟪n f,base d i⟫ = b f)

lemma initial (n : F → Space d) (b : F → ℝ) :
    Prefix n b d (active (base d) n b 1) := by
  refine ⟨?_,fun _ _ _ => Iff.rfl⟩
  intro i j h
  change (i ≠ j ∧ ‖vertex d i - vertex d j‖^2 = 1) ↔ _
  rw [norm_sub_rev,interval_norm (show i.val < j.val from h) (Nat.le_of_lt_succ j.isLt)]
  split_ifs <;> simp [*,h.ne,Nat.le_of_lt_succ j.isLt]

lemma row_formula (n : F → Space d) (v : Tuple d) (i j : Site d) (h : i.val+1 = j.val) :
    row (model (base d) n) v i j =
      ⟪edge d i,v j⟫ - ⟪edge d i,v i⟫ := by
  rw [row_symm]
  simp only [edge,h,inner_sub_left,row,model,base]

lemma Prefix.ray [Fintype F] (h : Prefix n b m S) (H : Represents n b)
    (hv : Deletion.Admissible (model (base d) n) S v) {i : Site d} (hi : i.val ≤ m) :
    ∃ t : ℝ, 0 < t ∧ vertex d i + t • v i ∈ poly d :=
  short_ray H i fun f hf => hv.2 i f ((h.2 _ hi _).mpr hf)

lemma Prefix.axial [Fintype F] (h : Prefix n b m S) (H : Represents n b) (hd : 2 ≤ d)
    (hv : Deletion.Admissible (model (base d) n) S v)
    (i j : Site d) (hij : i.val+1 = j.val) (hj : j.val ≤ m) :
    ⟪edge d i,v i⟫ = 0 ∧ ⟪edge d i,v j⟫ = 0 := by
  have h₀ : i < j := by change i.val < j.val;omega
  have hr := hv.1 i j ((h.1 _ _ h₀).mpr ⟨hij,hj⟩)
  rw [row_formula n v i j hij] at hr
  obtain ⟨a,ha,hx⟩ := h.ray H hv (i := i) (by omega)
  obtain ⟨c,hc,hy⟩ := h.ray H hv hj
  obtain ⟨C,_,_,he⟩ := faces hd
  have h1 := (he i (by omega) _ hx).1
  have h2 := (he i (by omega) _ hy).2.1
  rw [add_sub_cancel_left,real_inner_smul_right] at h1
  rw [hij,add_sub_cancel_left,inner_neg_left,real_inner_smul_right] at h2
  have h3 := nonneg_of_mul_nonneg_right h1 ha
  have h4 := nonpos_of_mul_nonpos_right (neg_nonneg.mp h2) hc
  constructor <;> linarith

lemma Prefix.fixed [Fintype F] (h : Prefix n b m S) (H : Represents n b) (hd : 2 ≤ d)
    (hv : Deletion.Admissible (model (base d) n) S v) (i : Site d)
    (hm : m ≤ d) (hi : i.val < m) : v i = 0 := by
  let j : Site d := ⟨i.val+1,by omega⟩
  have h1 := (h.axial H hd hv i j rfl (by change i.val+1 ≤ m;omega)).1
  obtain ⟨t,ht,hy⟩ := h.ray H hv hi.le
  have hd' : ⟪edge d i,t • v i⟫ = 0 := by rw [real_inner_smul_right,h1,mul_zero]
  obtain ⟨C,_,h0,he⟩ := faces hd
  have hz : ‖t • v i‖ ≤ 0 := by
    by_cases hi0 : i.val = 0
    · have h2 := (h0 _ hy).2
      rw [hi0] at h2 hd'
      rw [add_sub_cancel_left,hd',mul_zero] at h2
      exact h2
    let k : Site d := ⟨i.val-1,by omega⟩
    have hk : k.val+1 = i.val := by change i.val-1+1 = i.val;omega
    have h2 := (h.axial H hd hv k i hk hi.le).2
    have h3 := (he k (by omega) _ hy).2.2
    have h4 : ⟪edge d k,t • v i⟫ = 0 := by rw [real_inner_smul_right,h2,mul_zero]
    rw [hk,add_sub_cancel_left,inner_neg_left,h4,neg_zero,mul_zero,dir,
      if_neg (show i.val ≠ d by omega),hd',zero_smul,sub_zero] at h3
    exact h3
  exact (smul_eq_zero.mp (norm_le_zero_iff.mp hz)).resolve_left ht.ne'

end Separation.Path
