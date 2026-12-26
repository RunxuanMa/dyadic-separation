import Separation.JumpCornerGap

/-! # Corner vacancies and separation of optimal points from the midlines -/
noncomputable section
namespace Separation.Square.JumpCorner
open Geometry Distance Cube Filter Topology Finset
open scoped RealInnerProductSpace Classical

variable {n : ℕ} {t : ℝ} {p : Plane}
abbrev Cell (n : ℕ) := Fin 2 → Fin (n.sqrt+1)
def grid (p : Plane) (t : ℝ) (w : Cell n) : Plane :=
  WithLp.toLp 2 (fun a => p a + sign (p a) * (2*t * (w a).val))

lemma many (n : ℕ) : n < Fintype.card (Cell n) := by
  simpa only [Cell,Fintype.card_fun,Fintype.card_fin] using Nat.lt_succ_sqrt' n

lemma grid_close (hp : Corner p) (ht : 0 < t) (hs : t * Real.sqrt n ≤ 1/100) (w : Cell n) :
    Inside (grid p t w) ∧ ‖p-grid p t w‖ ≤ 17/6 * t * Real.sqrt n := by
  have h (a) : grid p t w a = p a + sign (p a) * (2*t * (w a).val) := rfl
  have hw (a) : ((w a).val:ℝ) ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (Nat.pow_le_pow_left (Nat.le_of_lt_succ (w a).isLt) 2).trans (Nat.sqrt_le' n)
  have hd (a) : 0 ≤ 2*t * (w a).val ∧ 2*t * (w a).val ≤ 2*t * Real.sqrt n :=
    ⟨by positivity,mul_le_mul_of_nonneg_left (hw a) (by positivity)⟩
  constructor
  · intro a
    rw [h]
    constructor <;> rcases hp a with e|e <;> norm_num [sign,e] <;> linarith [(hd a).1,(hd a).2]
  have hh (a) : ((p-grid p t w) a)^2 ≤ (2*t * Real.sqrt n)^2 := by
    rw [PiLp.sub_apply,h]
    have he := pow_le_pow_left₀ (hd a).1 (hd a).2 2
    rcases hp a with e|e <;> norm_num [sign,e] <;> linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_eq]
  linarith only [hh 0,hh 1,sq_nonneg (t * Real.sqrt n)]

lemma grid_apart (p : Plane) (ht : 0 < t) {v w : Cell n} (hvw : v ≠ w) :
    2*t ≤ ‖grid p t v - grid p t w‖ := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hvw
  have hg (u : Cell n) : grid p t u a = p a + sign (p a) * (2*t*(u a).val) := rfl
  have hu : 1 ≤ |((v a).val:ℝ)-(w a).val| := by
    rcases lt_or_gt_of_ne (show (v a).val ≠ (w a).val from fun e => ha (Fin.ext e)) with h|h
    · apply le_trans _ (neg_le_abs _)
      have hh : ((v a).val:ℝ) + 1 ≤ (w a).val := by exact_mod_cast h
      linarith
    apply le_trans _ (le_abs_self _)
    have hh : ((w a).val:ℝ) + 1 ≤ (v a).val := by exact_mod_cast h
    linarith
  apply le_trans _ (PiLp.norm_apply_le _ a)
  have hs : |sign (p a)| = 1 := by unfold sign;split <;> simp
  rw [Real.norm_eq_abs,PiLp.sub_apply,hg,hg,add_sub_add_left_eq_sub,← mul_sub,← mul_sub,
    abs_mul,hs,one_mul,abs_mul,abs_of_pos (show 0 < 2*t by positivity)]
  exact le_mul_of_one_le_right (by positivity) hu

lemma room (ht : 0 < t) (hs : t * Real.sqrt n ≤ 1/100) :
    (levelAt (V := Fin n) N B (2*t)).Nonempty := by
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n) (β := Cell n)
    (by rw [Fintype.card_fin];exact (many n).le)
  refine ⟨fun i => grid 0 t (g i),fun i j hij => ?_,fun i => ?_⟩
  · rw [add_zero]
    exact pow_le_pow_left₀ (by positivity) (grid_apart 0 ht (g.injective.ne hij)) 2
  exact inside_iff.mp (grid_close (p := 0) (fun _ => .inl rfl) ht hs (g i)).1

lemma vacancy (x : Fin n → Plane) (hp : Corner p) (ht : 0 < t) (hs : t * Real.sqrt n ≤ 1/100) :
    ∃ q, Inside q ∧ ‖p-q‖ ≤ 17/6 * t * Real.sqrt n ∧ ∀ j, t ≤ ‖q-x j‖ := by
  suffices hh : ∃ w : Cell n, ∀ j, t ≤ ‖grid p t w - x j‖ by
    obtain ⟨w,hw⟩ := hh
    exact ⟨_,(grid_close hp ht hs w).1,(grid_close hp ht hs w).2,hw⟩
  by_contra! h
  choose f hf using h
  have hfi : Function.Injective f := by
    intro v w e
    by_contra hne
    have hv := hf v
    have hw := hf w
    rw [e] at hv
    rw [norm_sub_rev] at hw
    linarith only [hv,hw,grid_apart p ht hne,
      norm_sub_le_norm_sub_add_norm_sub (grid p t v) (x (f w)) (grid p t w)]
  have hc := Fintype.card_le_of_injective f hfi
  rw [Fintype.card_fin] at hc
  exact (many n).not_ge hc


variable {x : Fin n → Plane}

lemma best_pay (hn : 2 ≤ n) (ht : 0 < t) (hx : Old (allPairs (Fin n)) N B t x)
    (i : Fin n) {q : Plane} (hq : Inside q) (hr : ∀ j, t ≤ ‖q-x j‖) :
    pay x i q ≤ pay x i (x i) := by
  have H := zero_eligible (Fin n) (by simpa using hn)
  let y := Function.update x i q
  have hy : y ∈ levelAt N B t := by
    constructor
    · intro j k hjk
      by_cases hj : j = i
      · subst j
        rw [show y i = q from Function.update_self ..,
          show y k = x k from Function.update_of_ne hjk.symm ..,add_zero]
        exact pow_le_pow_left₀ ht.le (hr k) 2
      rw [show y j = x j from Function.update_of_ne hj ..]
      by_cases hk : k = i
      · subst k
        rw [show y i = q from Function.update_self ..,norm_sub_rev,add_zero]
        exact pow_le_pow_left₀ ht.le (hr j) 2
      rw [show y k = x k from Function.update_of_ne hk ..]
      exact hx.1.1 j k hjk
    intro j
    by_cases h : j = i
    · subst j
      rw [show y i = q from Function.update_self ..]
      exact inside_iff.mp hq
    rw [show y j = x j from Function.update_of_ne h ..]
    exact hx.1.2 j
  let f j := if j = i then 0 else ‖x i-x j‖ - ‖q-x j‖
  have hf : f i = 0 := by simp [f]
  have he (j k) : ‖x j-x k‖ - ‖y j-y k‖ =
      (if j = i then f k else 0) + (if k = i then f j else 0) := by
    by_cases hj : j = i
    · subst j
      by_cases hk : k = i
      · subst k;simp [hf]
      simp [y,f,hk]
    by_cases hk : k = i
    · subst k
      rw [norm_sub_rev,norm_sub_rev (y j)]
      simp [y,f,hj]
    simp [y,hj,hk]
  have hb : 0 ≤ score (allPairs (Fin n)) x - score (allPairs (Fin n)) y := sub_nonneg.mpr
    ((ZeroData.max H hy).trans hx.2.ge)
  rw [score_all,score_all,← sum_sub_distrib] at hb
  simp only [← sum_sub_distrib,he,sum_add_distrib] at hb
  have hf' : 0 ≤ ∑ j, f j := by
    have ht : (∑ j, ∑ k, if j = i then f k else 0) = ∑ k, f k := by
      rw [sum_comm]
      simp
    rw [ht] at hb
    simp only [sum_ite_eq',mem_univ,if_true] at hb
    linarith
  rw [← sum_erase_add _ f (mem_univ i),hf,add_zero] at hf'
  apply sub_nonneg.mp
  unfold pay
  rw [← sum_sub_distrib]
  apply hf'.trans
  apply sum_le_sum
  intro j hj
  simp [f,(mem_erase.mp hj).1]

theorem avoid (hn : 2 ≤ n) (ht : 0 < t) (hs : t * Real.sqrt n ≤ 1/100)
    (hx : Old (allPairs (Fin n)) N B t x) (i : Fin n) (a : Fin 2) :
    t/2 < |x i a - 1/2| := by
  let m : ℝ := (univ.erase i).card
  have hm : 0 < m := by
    unfold m
    rw [Nat.cast_pos,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  have hc (p) (hp : Corner p) : pay x i p ≤ pay x i (x i) + m * (17/6 * t * Real.sqrt n) := by
    obtain ⟨q,hq,hd,hr⟩ := vacancy x hp ht hs
    exact (pay_bound x i p q).trans (add_le_add (best_pay hn ht hx i hq hr)
      (mul_le_mul_of_nonneg_left hd hm.le))
  have h1 := midline_bound x (fun j => inside_iff.mpr (hx.1.2 j)) i a hc
  have h2 : 1 < Real.sqrt n := Real.lt_sqrt_of_sq_lt (by norm_num;exact_mod_cast (by omega : 1 < n))
  have h3 : t/2 + 17/6 * t * Real.sqrt n < 1/30 := by
    linarith only [hs,mul_lt_mul_of_pos_left h2 ht]
  apply lt_of_mul_lt_mul_left _ hm.le
  unfold m at *
  linarith only [h1,mul_lt_mul_of_pos_left h3 hm]

end Separation.Square.JumpCorner
