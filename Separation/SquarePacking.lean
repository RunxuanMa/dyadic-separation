import Separation.SquareExchange

/-! # Discrete packing estimates for the initial velocities -/
noncomputable section
namespace Separation.Square
open Geometry Distance Cube Filter Topology Finset
open scoped RealInnerProductSpace Classical
variable {V : Type*} [Fintype V] {x v : V → Plane} {p q w : Plane}


def cornerCode (p : Plane) : Fin 2 → Bool := fun a => decide (p a = 1)

lemma code_inj (hp : Corner p) (hq : Corner q) (he : cornerCode p = cornerCode q) :
    p = q := by
  ext i
  have hh := congrFun he i
  rcases hp i with h|h <;> rcases hq i with k|k <;> simp_all only [cornerCode,
    zero_ne_one,decide_false,decide_true,Bool.false_eq_true,Bool.true_eq_false]

lemma half_cell {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : ⌊a⌋₊ = ⌊b⌋₊) :
    |a-b| < 1 := by
  have he' : (⌊a⌋₊:ℝ) = ⌊b⌋₊ := by exact_mod_cast he
  rw [abs_lt]
  constructor <;> linarith [Nat.floor_le ha,Nat.floor_le hb,Nat.lt_floor_add_one a,Nat.lt_floor_add_one b]

lemma axis_le (p : Plane) (a : Fin 2) : |p a| ≤ mass p := by
  fin_cases a <;> simp [mass]

lemma small_count (hx : ∀ i, Corner (x i)) (hv : SeparateTies x v) (m : ℕ) :
    (univ.filter (fun i => mass (v i) < (m:ℝ)/4)).card ≤ 4 * m^2 := by
  let S := univ.filter (fun i => mass (v i) < (m:ℝ)/4)
  let f (i : S) (a : Fin 2) := 2 * (v i.val a + (m:ℝ)/4)
  have hr (i : S) (a) : 0 ≤ f i a ∧ f i a < m := by
    have h := abs_lt.mp ((axis_le (v i.val) a).trans_lt (mem_filter.mp i.property).2)
    unfold f
    constructor <;> linarith
  let cell (i : S) (a : Fin 2) : Fin m :=
    ⟨⌊f i a⌋₊,(Nat.floor_lt (hr i a).1).mpr (hr i a).2⟩
  let g (i : S) := (cornerCode (x i.val),cell i)
  have hg : Function.Injective g := by
    intro i j he
    have hp := code_inj (hx i.val) (hx j.val) (congrArg Prod.fst he)
    have he' : cell i = cell j := congrArg Prod.snd he
    have hh (a) : |(v i.val-v j.val) a| < 1/2 := by
      have h := abs_lt.mp (half_cell (hr i a).1 (hr j a).1 (congrArg Fin.val (congrFun he' a)))
      unfold f at h
      rw [PiLp.sub_apply,abs_lt]
      constructor <;> linarith
    apply Subtype.ext
    by_contra hn
    have hle := (hv i.val j.val hn hp).trans (mass_ge _)
    unfold mass at hle
    linarith [hh 0,hh 1]
  have hc := Fintype.card_le_of_injective g hg
  rw [Fintype.card_coe] at hc
  simpa [Fintype.card_fun] using hc

lemma mass_lower (hx : ∀ i, Corner (x i)) (hv : SeparateTies x v) (hn : 200 ≤ Fintype.card V) :
    (Fintype.card V:ℝ) * Real.sqrt (Fintype.card V) / 48 ≤ ∑ i, mass (v i) := by
  let n := Fintype.card V
  let m := n.sqrt / 3
  have hnn : 200 ≤ n := hn
  have h1 : 3*m ≤ n.sqrt := by unfold m;omega
  have h2 : n.sqrt+1 ≤ 3*m+3 := by unfold m;omega
  have h3 : (3*m)^2 ≤ n := (Nat.pow_le_pow_left h1 2).trans (Nat.sqrt_le' _)
  have h4 : n < (3*m+3)^2 := (Nat.lt_succ_sqrt' n).trans_le (Nat.pow_le_pow_left h2 2)
  have h5 : 1 ≤ m := by
    by_contra! h
    rw [show m = 0 by omega] at h4
    norm_num at h4
    omega
  have h6 : Real.sqrt n ≤ 6 * m := Real.sqrt_le_iff.mpr
    ⟨by positivity,by exact_mod_cast (h4.le.trans (Nat.pow_le_pow_left (by omega : 3*m+3 ≤ 6*m) 2))⟩
  have hc := small_count hx hv m
  let S := univ.filter (fun i => ¬ mass (v i) < (m:ℝ)/4)
  have ht : (univ.filter (fun i => mass (v i) < (m:ℝ)/4)).card + S.card = n :=
    filter_card_add_filter_neg_card_eq_card (s := univ) (p := fun i => mass (v i) < (m:ℝ)/4)
      |>.trans (card_univ)
  have hl : n ≤ 2 * S.card := by nlinarith
  have hl' : (n:ℝ) ≤ 2 * S.card := by exact_mod_cast hl
  have hp : ∑ _i ∈ S, (m:ℝ)/4 ≤ ∑ i, mass (v i) := by
    apply le_trans (b := ∑ i ∈ S, mass (v i))
    · exact sum_le_sum fun _ hi => le_of_not_gt (mem_filter.mp hi).2
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (norm_nonneg _).trans (mass_ge _))
  rw [sum_const,nsmul_eq_mul] at hp
  change (n:ℝ) * Real.sqrt n / 48 ≤ _
  linarith [mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg (α := ℝ) m)]

def sign (t : ℝ) := if t = 0 then (1:ℝ) else -1

lemma grid_launch (x : V → Plane) :
    ∃ v, Launch N B x v ∧ ∑ i, mass (v i) ≤ 2*Fintype.card V*Real.sqrt (Fintype.card V) := by
  let n := Fintype.card V
  let m := n.sqrt+1
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := V) (β := Fin 2 → Fin m)
    (by simpa only [Fintype.card_fun,Fintype.card_fin] using (Nat.lt_succ_sqrt' n).le)
  let v (i : V) : Plane := WithLp.toLp 2 (fun a => sign (x i a) * ((g i a).val:ℝ))
  have h (i a) : v i a = sign (x i a) * ((g i a).val:ℝ) := rfl
  refine ⟨v,⟨?_,?_⟩,?_⟩
  · rintro i (a|a) he
    · rw [lower] at he ⊢
      change x i a = 0 at he
      rw [h,he]
      simp [sign]
    rw [upper] at he ⊢
    have h1 : x i a = 1 := neg_injective he
    rw [h,h1]
    simp [sign]
  · intro i j hij he
    obtain ⟨a,ha⟩ := Function.ne_iff.mp (g.injective.ne hij)
    have ht : |((g i a).val:ℝ)-(g j a).val| ≥ 1 := by
      rcases lt_or_gt_of_ne (show (g i a).val ≠ (g j a).val from fun e => ha (Fin.ext e)) with h'|h'
      · apply le_trans _ (neg_le_abs _)
        have hh : ((g i a).val:ℝ) + 1 ≤ (g j a).val := by exact_mod_cast h'
        linarith
      apply le_trans _ (le_abs_self _)
      have hh : ((g j a).val:ℝ) + 1 ≤ (g i a).val := by exact_mod_cast h'
      linarith
    apply le_trans _ (PiLp.norm_apply_le _ a)
    rw [Real.norm_eq_abs,PiLp.sub_apply,h,h,he,← mul_sub,abs_mul]
    have hs : |sign (x j a)| = 1 := by unfold sign;split <;> simp
    rwa [hs,one_mul]
  have ht (i a) : |v i a| ≤ Real.sqrt n := by
    rw [h,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (g i a).val)]
    have hs : |sign (x i a)| = 1 := by unfold sign;split <;> simp
    rw [hs,one_mul]
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (Nat.pow_le_pow_left (Nat.le_of_lt_succ (g i a).isLt) 2).trans (Nat.sqrt_le' n)
  calc
    _ ≤ ∑ _i : V, (Real.sqrt n+Real.sqrt n) := sum_le_sum fun i _ => add_le_add (ht i 0) (ht i 1)
    _ = _ := by simp [n];ring

end Separation.Square
