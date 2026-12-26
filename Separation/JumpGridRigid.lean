import Separation.JumpGridPacking

/-! # Isolation of every even square grid at its mesh spacing -/
noncomputable section
namespace Separation.Square.JumpGrid
open Geometry Distance Cube Deletion Filter Topology
open scoped RealInnerProductSpace

variable {m : ℕ}

def grid (p : Site m) : Plane := place m p.1.1.val p.1.2.val p.2.1 p.2.2

lemma len_pos (hm : 1 ≤ m) : 0 < length m := by
  have h : (1:ℝ) ≤ m := by exact_mod_cast hm
  unfold length
  linarith

private def number (i : Fin m) (u : Bool) := if u then 2*m-1-i.val else i.val

private lemma number_lt (i : Fin m) (u : Bool) : number i u < 2*m := by
  unfold number
  split <;> omega

private lemma number_inj (i j : Fin m) (u v : Bool) (h : number i u = number j v) :
    i = j ∧ u = v := by
  cases u <;> cases v <;> simp [number] at * <;> omega

private lemma number_full (k : ℕ) (hk : k < 2*m) : ∃ i : Fin m, ∃ u, number i u = k := by
  by_cases h : k < m
  · exact ⟨⟨k,h⟩,false,rfl⟩
  exact ⟨⟨2*m-1-k,by omega⟩,true,by simp [number]; omega⟩

private lemma number_real (i : Fin m) (u : Bool) :
    reflect m u i.val = (number i u : ℝ) := by
  cases u
  · rfl
  have hi := i.isLt
  simp only [number,reflect,if_true,length,Nat.cast_sub (by omega : i.val ≤ 2*m-1),
    Nat.cast_sub (by omega : 1 ≤ 2*m),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]

private def ix (p : Site m) : Fin 2 → ℕ :=
  ![number p.1.1 p.2.1,number p.1.2 p.2.2]

private lemma ix_bound (p : Site m) (a : Fin 2) : ix p a < 2*m := by
  fin_cases a
  · exact number_lt _ _
  exact number_lt _ _

private lemma ix_grid (p : Site m) (a : Fin 2) :
    grid p a = (ix p a : ℝ) / length m := by
  fin_cases a
  · exact congrArg (· / length m) (number_real p.1.1 p.2.1)
  exact congrArg (· / length m) (number_real p.1.2 p.2.2)

private lemma ix_inj {p q : Site m} (h : ∀ a, ix p a = ix q a) : p = q := by
  obtain ⟨ha,hb⟩ := number_inj p.1.1 q.1.1 p.2.1 q.2.1 (h 0)
  obtain ⟨hc,hd⟩ := number_inj p.1.2 q.1.2 p.2.2 q.2.2 (h 1)
  exact Prod.ext (Prod.ext ha hc) (Prod.ext hb hd)

private lemma ix_fill (p : Site m) (a : Fin 2) (k : ℕ) (hk : k < 2*m) :
    ∃ q : Site m, ix q a = k ∧ ∀ b, b ≠ a → ix q b = ix p b := by
  obtain ⟨i,u,he⟩ := number_full k hk
  fin_cases a
  · refine ⟨((i,p.1.2),u,p.2.2),he,?_⟩
    intro b hb
    fin_cases b
    · exact (hb rfl).elim
    rfl
  refine ⟨((p.1.1,i),p.2.1,u),he,?_⟩
  intro b hb
  fin_cases b
  · rfl
  exact (hb rfl).elim

lemma grid_ok (hm : 1 ≤ m) : grid (m := m) ∈ levelAt N B (1/length m) := by
  have hl := len_pos hm
  constructor
  · intro p q hpq
    obtain ⟨a,ha⟩ := not_forall.mp (mt ix_inj hpq)
    have h : 1 ≤ |(ix p a : ℝ) - ix q a| := by
      rcases lt_or_gt_of_ne ha with h|h
      · have h' : (ix p a : ℝ) + 1 ≤ ix q a := by exact_mod_cast h
        linarith [neg_le_abs ((ix p a : ℝ) - ix q a)]
      have h' : (ix q a : ℝ) + 1 ≤ ix p a := by exact_mod_cast h
      linarith [le_abs_self ((ix p a : ℝ) - ix q a)]
    rw [add_zero]
    apply pow_le_pow_left₀ (by positivity)
    apply le_trans _ (PiLp.norm_apply_le _ a)
    rw [Real.norm_eq_abs,PiLp.sub_apply,ix_grid,ix_grid,← sub_div,abs_div,abs_of_pos hl]
    exact div_le_div_of_nonneg_right h hl.le
  intro p
  apply inside_iff.mp
  intro a
  rw [ix_grid]
  refine ⟨by positivity,(div_le_one hl).mpr ?_⟩
  have h : (ix p a : ℝ) + 1 ≤ 2*m := by exact_mod_cast ix_bound p a
  unfold length
  linarith

private lemma wall_inward (x : Site m → Plane) (s : ℝ) :
    Inward (model x N) (active x N B s) := by
  intro i
  let v : Plane := WithLp.toLp 2 (fun a => if x i a = 1 then -1 else 1)
  have hv (a : Fin 2) : v a = (if x i a = 1 then -1 else 1) := rfl
  refine ⟨v,?_,?_⟩
  · intro h
    have hh := hv 0
    rw [h] at hh
    split at hh <;> norm_num at hh
  rintro (a|a) he
  · change ⟪N (.inl a),x i⟫ = 0 at he
    change 0 ≤ ⟪N (.inl a),v⟫
    rw [lower] at he ⊢
    simp [hv,he]
  change ⟪N (.inr a),x i⟫ = -1 at he
  change 0 ≤ ⟪N (.inr a),v⟫
  rw [upper] at he ⊢
  simp [hv,neg_injective he]

private lemma grid_edge {p q : Site m} {a : Fin 2} (ha : ix q a = ix p a + 1)
    (hb : ∀ b, b ≠ a → ix q b = ix p b) (b : Fin 2) :
    (grid q - grid p) b = if b = a then 1/length m else 0 := by
  rw [PiLp.sub_apply,ix_grid,ix_grid,← sub_div]
  by_cases h : b = a
  · rw [h,ha,if_pos rfl]
    push_cast
    ring
  rw [hb b h,sub_self,zero_div,if_neg h]

private lemma velocity_mono (hm : 1 ≤ m) {p q : Site m} {a : Fin 2}
    (ha : ix q a = ix p a + 1) (hb : ∀ b, b ≠ a → ix q b = ix p b)
    {v : Site m → Plane}
    (hv : Admissible (model grid N) (active grid N B ((1/length m)^2)) v) :
    v p a ≤ v q a := by
  have he : (active grid N B ((1/length m)^2)).graph.Adj q p := by
    refine ⟨fun e => by rw [e] at ha;omega,?_⟩
    rw [norm_eq,grid_edge ha hb,grid_edge ha hb]
    fin_cases a <;> simp
  have hr := hv.1 q p he
  have hr' := row_eq grid N (q,p) v
  rw [A_apply] at hr'
  have hn : 0 ≤ ⟪grid q - grid p,v q - v p⟫ := by
    change 2 * ⟪grid q - grid p,v q - v p⟫ = 2 * row (model grid N) v q p at hr'
    linarith
  have he' : grid q - grid p = EuclideanSpace.single a (1/length m) := by
    ext b
    rw [grid_edge ha hb,EuclideanSpace.single_apply]
  rw [he',EuclideanSpace.inner_single_left,PiLp.sub_apply] at hn
  change 0 ≤ (1/length m) * (v q a - v p a) at hn
  have hp : 0 < 1/length m := one_div_pos.mpr (len_pos hm)
  by_contra! h
  nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr h) hp]

private lemma velocity_zero (hm : 1 ≤ m) {v : Site m → Plane}
    (hv : Admissible (model grid N) (active grid N B ((1/length m)^2)) v)
    (p : Site m) (a : Fin 2) : v p a = 0 := by
  have hlower (k : ℕ) (q : Site m) (he : ix q a = k) : 0 ≤ v q a := by
    induction k generalizing q with
    | zero =>
      have hw := hv.2 q (.inl a) (by
        change ⟪N (.inl a),grid q⟫ = 0
        rw [lower,ix_grid,he,Nat.cast_zero,zero_div])
      change 0 ≤ ⟪N (.inl a),v q⟫ at hw
      rwa [lower] at hw
    | succ k ih =>
      obtain ⟨r,hr,heq⟩ := ix_fill q a k (by have := ix_bound q a;omega)
      exact (ih r hr).trans (velocity_mono hm (by omega : ix q a = ix r a + 1)
        (fun b hb => (heq b hb).symm) hv)
  have hupper (k : ℕ) (q : Site m) (he : ix q a + k + 1 = 2*m) : v q a ≤ 0 := by
    induction k generalizing q with
    | zero =>
      have hw := hv.2 q (.inr a) (by
        change ⟪N (.inr a),grid q⟫ = -1
        rw [upper,ix_grid,neg_inj,div_eq_iff (len_pos hm).ne']
        have h : (ix q a : ℝ) + 1 = 2*m := by exact_mod_cast (show ix q a + 1 = 2*m by omega)
        unfold length
        linarith)
      change 0 ≤ ⟪N (.inr a),v q⟫ at hw
      rwa [upper,neg_nonneg] at hw
    | succ k ih =>
      obtain ⟨r,hr,heq⟩ := ix_fill q a (ix q a + 1) (by omega)
      exact (velocity_mono hm hr heq hv).trans (ih r (by omega))
  exact le_antisymm (hupper (2*m-1-ix p a) p (by have := ix_bound p a;omega))
    (hlower _ p rfl)

/-- The entire grid is a rigid core. -/
theorem grid_core (hm : 1 ≤ m) :
    core (model (grid (m := m)) N) (active grid N B ((1/length m)^2)) = Set.univ := by
  apply Set.eq_univ_of_univ_subset
  apply core_greatest _ _ (wall_inward grid _)
  intro v hv p _
  have h : Admissible (model grid N) (active grid N B ((1/length m)^2)) v :=
    ⟨fun i j => hv.1 i (Set.mem_univ _) j (Set.mem_univ _),
      fun i => hv.2 i (Set.mem_univ _)⟩
  ext a
  exact velocity_zero hm h p a

/-- Isolated even among equally separated tuples, and missing from the right trace. -/
theorem grid_isolated (hm : 1 ≤ m) :
    (∀ᶠ y in 𝓝 (grid (m := m)), y ∈ levelAt N B (1/length m) → y = grid) ∧
    grid (m := m) ∉ Trace N B ((1/length m)^2) := by
  constructor
  · filter_upwards [locally_constant_core (grid (m := m)) N B ((1/length m)^2)] with y h
    intro hy
    exact funext fun i => (h hy).2 i (by rw [grid_core hm];exact Set.mem_univ _)
  intro h
  have he := (mem_trace_iff ..).mp h
  have hcore := he.2
  rw [grid_core hm] at hcore
  let z : Fin m := ⟨0,by omega⟩
  have hp : ((z,z),false,false) ∈ (Set.univ : Set (Site m)) := Set.mem_univ _
  rw [hcore] at hp
  exact hp

end Separation.Square.JumpGrid
