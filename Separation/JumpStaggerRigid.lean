import Separation.JumpStaggerBase
import Mathlib.Order.Fin.Basic

/-! # Isolation of a staggered grid by horizontal and vertical chains -/
noncomputable section
namespace Separation.Square.Stagger
open Geometry Distance Cube Deletion Filter Topology
open scoped RealInnerProductSpace

variable {m k : ℕ} {d h : ℝ} {v : Site m k → Plane}

private abbrev Motion (d h : ℝ) (v : Site m k → Plane) :=
  Admissible (model (grid d h) N) (active (grid d h) N B ((1/((m:ℝ)+d))^2)) v

private lemma edge_dot (H : Shape m k d h) (hv : Motion d h v)
    (p q : Site m k) (hp : p ≠ q) (a b : ℝ) (hu : a^2 + b^2 = 1)
    (hx : (grid d h q - grid d h p) 0 = a / ((m:ℝ)+d))
    (hy : (grid d h q - grid d h p) 1 = b / ((m:ℝ)+d)) :
    0 ≤ (v q 0-v p 0)*a + (v q 1-v p 1)*b := by
  have he : (active (grid d h) N B ((1/((m:ℝ)+d))^2)).graph.Adj q p := by
    refine ⟨hp.symm,?_⟩
    rw [norm_eq,hx,hy,div_pow,div_pow,div_pow,← add_div,hu,one_pow]
  have hr := hv.1 q p he
  have hr' := row_eq (grid d h) N (q,p) v
  rw [A_apply] at hr'
  have hn : 0 ≤ ⟪grid d h q - grid d h p,v q - v p⟫ := by
    change 2 * ⟪grid d h q - grid d h p,v q - v p⟫ =
      2 * row (model (grid d h) N) v q p at hr'
    linarith only [hr,hr']
  rw [PiLp.inner_apply,Fin.sum_univ_two,hx,hy] at hn
  change 0 ≤ (v q 0-v p 0)*(a/((m:ℝ)+d)) + (v q 1-v p 1)*(b/((m:ℝ)+d)) at hn
  rw [← mul_div_assoc,← mul_div_assoc,← add_div] at hn
  rw [div_eq_mul_inv] at hn
  exact nonneg_of_mul_nonneg_left hn (inv_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) H.dpos))

private lemma wall_lo (hv : Motion d h v) (p : Site m k) (a : Fin 2)
    (he : grid d h p a = 0) : 0 ≤ v p a := by
  have hw := hv.2 p (.inl a) (by
    change ⟪N (.inl a),grid d h p⟫ = 0
    rw [lower,he])
  change 0 ≤ ⟪N (.inl a),v p⟫ at hw
  rwa [lower] at hw

private lemma wall_hi (hv : Motion d h v) (p : Site m k) (a : Fin 2)
    (he : grid d h p a = 1) : v p a ≤ 0 := by
  have hw := hv.2 p (.inr a) (by
    change ⟪N (.inr a),grid d h p⟫ = -1
    rw [upper,he])
  change 0 ≤ ⟪N (.inr a),v p⟫ at hw
  rwa [upper,neg_nonneg] at hw

private lemma row_mono (H : Shape m k d h) (hv : Motion d h v) (j : Fin (k+1)) :
    Monotone (fun i => v (i,j) 0) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  have hne : (i.castSucc,j) ≠ (i.succ,j) := by
    intro he
    have h' : i.val = i.val + 1 := congrArg (fun p : Site m k => p.1.val) he
    omega
  have h' := edge_dot H hv _ _ hne 1 0 (by norm_num) (by
    change (((i.val+1:ℕ):ℝ)+off j.val d)/((m:ℝ)+d) -
      ((i.val:ℝ)+off j.val d)/((m:ℝ)+d) = _
    push_cast
    ring) (by
    change (j.val:ℝ)*h/((m:ℝ)+d) - (j.val:ℝ)*h/((m:ℝ)+d) = _
    rw [sub_self,zero_div])
  simpa using h'

private lemma row_sign (H : Shape m k d h) (hv : Motion d h v) (i : Fin (m+1))
    (j : Fin (k+1)) :
    (j.val % 2 = 0 → 0 ≤ v (i,j) 0) ∧ (j.val % 2 ≠ 0 → v (i,j) 0 ≤ 0) := by
  have hm := row_mono H hv j
  constructor
  · intro he
    apply le_trans _ (hm (Fin.zero_le i))
    apply wall_lo hv
    change ((0:ℕ)+off j.val d)/((m:ℝ)+d) = (0:ℝ)
    simp [off,he]
  intro he
  apply le_trans (hm (Fin.le_last i)) _
  apply wall_hi hv
  change ((m:ℝ)+off j.val d)/((m:ℝ)+d) = 1
  simp [off,he,(add_pos_of_nonneg_of_pos (Nat.cast_nonneg (α := ℝ) m) H.dpos).ne']

private lemma col_edge (H : Shape m k d h) (hv : Motion d h v) (i : Fin (m+1))
    (j : Fin k) :
    v (i,j.castSucc) 1 ≤ v (i,j.succ) 1 ∧
    (v (i,j.castSucc) 1 = v (i,j.succ) 1 →
      v (i,j.castSucc) 0 = 0 ∧ v (i,j.succ) 0 = 0) := by
  have hne : (i,j.castSucc) ≠ (i,j.succ) := by
    intro he
    have h' : j.val = j.val + 1 := congrArg (fun p : Site m k => p.2.val) he
    omega
  have hs := row_sign H hv i j.castSucc
  have ht := row_sign H hv i j.succ
  have ha : (off (j.val+1) d - off j.val d)^2 + h^2 = 1 := by
    unfold off
    split <;> split <;> first | omega | simpa using H.unit
  have hh := edge_dot H hv _ _ hne _ h ha (by
    change ((i.val:ℝ)+off (j.val+1) d)/((m:ℝ)+d) -
      ((i.val:ℝ)+off j.val d)/((m:ℝ)+d) = _
    ring) (by
    change ((j.val+1:ℕ):ℝ)*h/((m:ℝ)+d) - (j.val:ℝ)*h/((m:ℝ)+d) = _
    push_cast
    ring)
  simp only [Fin.coe_castSucc,Fin.val_succ] at hs ht
  by_cases he : j.val % 2 = 0
  · have he' : (j.val+1) % 2 ≠ 0 := by omega
    simp only [off,if_pos he,if_neg he',sub_zero] at hh
    have hlo := hs.1 he
    have hhi := ht.2 he'
    constructor
    · exact sub_nonneg.mp (nonneg_of_mul_nonneg_left
        (by linarith only [hh,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
          (hhi.trans hlo)) H.dpos.le]) H.hpos)
    intro hy
    rw [hy,sub_self,zero_mul,add_zero] at hh
    have heq := sub_nonneg.mp (nonneg_of_mul_nonneg_left hh H.dpos)
    constructor <;> linarith only [hlo,hhi,heq]
  have he' : (j.val+1) % 2 = 0 := by omega
  simp only [off,if_neg he,if_pos he',zero_sub,mul_neg,← neg_mul,neg_sub] at hh
  have hlo := ht.1 he'
  have hhi := hs.2 he
  constructor
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_left
      (by linarith only [hh,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
        (hhi.trans hlo)) H.dpos.le]) H.hpos)
  intro hy
  rw [hy,sub_self,zero_mul,add_zero] at hh
  have heq := sub_nonneg.mp (nonneg_of_mul_nonneg_left hh H.dpos)
  constructor <;> linarith only [hlo,hhi,heq]

private lemma col_fixed (H : Shape m k d h) (hv : Motion d h v) (i : Fin (m+1))
    (j : Fin (k+1)) : v (i,j) = 0 := by
  have hm : Monotone (fun r => v (i,r) 1) :=
    Fin.monotone_iff_le_succ.mpr fun r => (col_edge H hv i r).1
  have hl : 0 ≤ v (i,0) 1 := wall_lo hv _ _ (by
    change ((0:ℕ):ℝ) * h / ((m:ℝ)+d) = 0
    simp)
  have hu : v (i,Fin.last k) 1 ≤ 0 := wall_hi hv _ _ (by
    change (k:ℝ) * h / ((m:ℝ)+d) = 1
    exact (div_eq_one_iff_eq (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) H.dpos).ne').mpr H.fit.symm)
  have hzero (r : Fin (k+1)) : v (i,r) 1 = 0 :=
    le_antisymm ((hm (Fin.le_last r)).trans hu) (hl.trans (hm (Fin.zero_le r)))
  have he (r : Fin k) : v (i,r.castSucc) 0 = 0 ∧ v (i,r.succ) 0 = 0 :=
    (col_edge H hv i r).2 ((hzero _).trans (hzero _).symm)
  ext a
  fin_cases a
  · change v (i,j) 0 = 0
    by_cases hj : j.val < k
    · exact (he ⟨j.val,hj⟩).1
    have hk := H.kpos
    let r : Fin k := ⟨k-1,by omega⟩
    have hr : r.succ = j := Fin.ext (by simp [r];omega)
    rw [← hr]
    exact (he r).2
  exact hzero j

private lemma inward_walls (x : Site m k → Plane) (s : ℝ) :
    Inward (model x N) (active x N B s) := by
  intro i
  let w : Plane := WithLp.toLp 2 (fun a => if x i a = 1 then -1 else 1)
  have hw (a : Fin 2) : w a = (if x i a = 1 then -1 else 1) := rfl
  refine ⟨w,?_,?_⟩
  · intro e
    have hh := hw 0
    rw [e] at hh
    split at hh <;> norm_num at hh
  rintro (a|a) he
  · change ⟪N (.inl a),x i⟫ = 0 at he
    change 0 ≤ ⟪N (.inl a),w⟫
    rw [lower] at he ⊢
    simp [hw,he]
  change ⟪N (.inr a),x i⟫ = -1 at he
  change 0 ≤ ⟪N (.inr a),w⟫
  rw [upper] at he ⊢
  simp [hw,neg_injective he]

/-- Each staggered grid satisfying the shape equations is fully rigid. -/
theorem grid_core (H : Shape m k d h) :
    core (model (grid (m := m) (k := k) d h) N)
      (active (grid d h) N B ((1/((m:ℝ)+d))^2)) = Set.univ := by
  apply Set.eq_univ_of_univ_subset
  apply core_greatest _ _ (inward_walls (grid d h) _)
  intro w hw p _
  have ha : Motion d h w :=
    ⟨fun i j => hw.1 i (Set.mem_univ _) j (Set.mem_univ _),
      fun i => hw.2 i (Set.mem_univ _)⟩
  exact col_fixed H ha p.1 p.2

/-- The staggered grid is isolated and cannot be approached by strictly separated tuples. -/
theorem grid_isolated (H : Shape m k d h) :
    (∀ᶠ y in 𝓝 (grid (m := m) (k := k) d h), y ∈ levelAt N B (1/((m:ℝ)+d)) → y = grid d h) ∧
    grid (m := m) (k := k) d h ∉ Trace N B ((1/((m:ℝ)+d))^2) := by
  constructor
  · filter_upwards [locally_constant_core (grid (m := m) (k := k) d h) N B
      ((1/((m:ℝ)+d))^2)] with y hy
    intro hf
    exact funext fun i => (hy hf).2 i (by rw [grid_core H];exact Set.mem_univ _)
  intro ht
  have hcore := ((mem_trace_iff ..).mp ht).2
  rw [grid_core H] at hcore
  have hp : ((0,0) : Site m k) ∈ (Set.univ : Set (Site m k)) := Set.mem_univ _
  rw [hcore] at hp
  exact hp

end Separation.Square.Stagger
