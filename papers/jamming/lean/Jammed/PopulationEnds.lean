import Jammed.PopulationRate

/-! # The two extreme weights

Positive coefficients are required along the input sequence at an end.
Any given word has at least n-k zero-weight positions. Changing the
letter at those positions gives an elementary lower bound. Reversing
weights handles the opposite end.
-/

noncomputable section
namespace Jammed.Population.Entropy
open Filter Topology Slots Finset

variable {α : Type*} [Fintype α] (w : α → ℕ)

def zeros : ℕ := (univ.filter (fun a => w a = 0)).card

theorem count_zeros : Fintype.card {a // w a = 0} = zeros w :=
  Fintype.card_subtype _

theorem zero_choices {n k : ℕ} (hk : 0 < ((inventory w)^n).coeff k) :
    ∃ j : ℕ, n ≤ j+k ∧ zeros w ^ j ≤ ((inventory w)^n).coeff k := by
  rw [← card_word] at hk ⊢
  obtain ⟨⟨f,hf⟩⟩ := Fintype.card_pos_iff.mp hk
  let J := (univ : Finset (Fin n)).filter (fun i => w (f i) = 0)
  have hj : n ≤ J.card + k := by
    have hh (i : Fin n) : 1 ≤ (if w (f i) = 0 then 1 else 0) + w (f i) := by
      split <;> omega
    have h := sum_le_sum (s := univ) fun i _ => hh i
    rw [sum_add_distrib,← sum_filter,← hf] at h
    simpa only [sum_const,smul_eq_mul,mul_one,card_fin] using h
  let g (u : ↥J → {a // w a = 0}) (i : Fin n) := if hi : i ∈ J then (u ⟨i,hi⟩).val else f i
  have hg (u : ↥J → {a // w a = 0}) : k = ∑ i, w (g u i) := by
    refine hf.trans (sum_congr rfl fun i _ => ?_)
    unfold g
    split
    · rename_i hi
      exact (mem_filter.mp hi).2.trans (u ⟨i,hi⟩).property.symm
    · rfl
  let build (u : ↥J → {a // w a = 0}) : Word w n k := ⟨g u,hg u⟩
  have hi : Function.Injective build := by
    intro u v he
    funext i
    apply Subtype.ext
    have hh := congrFun (congrArg Subtype.val he) i.val
    simpa only [build,g,dif_pos i.property] using hh
  refine ⟨J.card,hj,?_⟩
  simpa only [Fintype.card_fun,Fintype.card_coe,count_zeros] using
    Fintype.card_le_of_injective build hi

def reverseWeight (Q : ℕ) (i : α) : ℕ := Q-w i

theorem reverse_coefficient {Q n k : ℕ} (hw : ∀ i, w i ≤ Q) (hk : k ≤ Q*n) :
    ((inventory w)^n).coeff k =
      ((inventory (reverseWeight w Q))^n).coeff (Q*n-k) := by
  have hsum (f : Fin n → α) : score w f + score (reverseWeight w Q) f = Q*n := by
    unfold score reverseWeight
    rw [← sum_add_distrib,sum_congr rfl (g := fun _ => Q)
      (fun i _ => Nat.add_sub_of_le (hw (f i)))]
    simp [Nat.mul_comm]
  rw [← card_word,← card_word]
  unfold Word
  rw [Fintype.card_subtype,Fintype.card_subtype]
  have hp (f : Fin n → α) : k = score w f ↔ Q*n-k = score (reverseWeight w Q) f := by
    have := hsum f
    omega
  exact congrArg card (filter_congr (fun i _ => hp i))

theorem pressure_bot (hw : 0 < zeros w) :
    Tendsto (pressure w) atBot (𝓝 (Real.log (zeros w))) := by
  have h (i : α) : Tendsto (fun θ : ℝ => Real.exp ((w i:ℝ)*θ)) atBot
      (𝓝 (if w i = 0 then (1:ℝ) else 0)) := by
    by_cases hi : w i = 0
    · simp [hi]
    · rw [if_neg hi]
      have hp : 0 < (w i:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hi
      exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hp)
  have hs := tendsto_finset_sum univ (fun i _ => h i)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at hs
  exact hs.log (by exact_mod_cast hw.ne')

variable {ι : Type*} {l : Filter ι} {n k : ι → ℕ}

theorem zero_end (hw : 0 < zeros w) (hn : Tendsto n l atTop)
    (hk : Tendsto (fun i => (k i:ℝ) / n i) l (𝓝 0))
    (hp : ∀ᶠ i in l, 0 < ((inventory w)^(n i)).coeff (k i)) :
    Tendsto (fun i => Real.log (((inventory w)^(n i)).coeff (k i)) / n i)
      l (𝓝 (Real.log (zeros w))) := by
  have hN : ∀ᶠ i in l, 0 < (n i:ℝ) := (tendsto_natCast_atTop_atTop.comp hn).eventually
    (eventually_gt_atTop (0:ℝ))
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hl := (hk.const_sub 1).mul_const (Real.log (zeros w))
    rw [sub_zero,one_mul] at hl
    filter_upwards [hp,hN,tendsto_const_nhds.eventually_lt hl ha] with i hi hni hi'
    obtain ⟨j,hj,hc⟩ := zero_choices w hi
    have hcast : (n i:ℝ) - k i ≤ j := sub_le_iff_le_add.mpr (by exact_mod_cast hj)
    have hlog := Real.log_le_log
      (show 0 < (zeros w:ℝ)^j by positivity) (by exact_mod_cast hc :
        (zeros w:ℝ)^j ≤ (((inventory w)^(n i)).coeff (k i) : ℝ))
    rw [Real.log_pow] at hlog
    refine hi'.trans_le ?_
    rw [le_div_iff₀ hni]
    apply le_trans _ ((mul_le_mul_of_nonneg_right hcast (Real.log_natCast_nonneg _)).trans hlog)
    exact le_of_eq (by field_simp)
  · intro a ha
    obtain ⟨θ,hθ⟩ := ((pressure_bot w hw).eventually_lt tendsto_const_nhds ha).exists
    have hu := (hk.mul_const θ).const_sub (pressure w θ)
    rw [zero_mul,sub_zero] at hu
    haveI : Nonempty α := by
      obtain ⟨i,_⟩ := card_pos.mp hw
      exact ⟨i⟩
    filter_upwards [hp,hN,hu.eventually_lt tendsto_const_nhds hθ] with i hi hni hi'
    have hlog := (Real.log_le_iff_le_exp (by exact_mod_cast hi :
      0 < (((inventory w)^(n i)).coeff (k i) : ℝ))).mpr (coefficient_upper w θ (n i) (k i))
    refine lt_of_le_of_lt ?_ hi'
    rw [div_le_iff₀ hni]
    exact hlog.trans_eq (by field_simp)

theorem high_end {Q : ℕ} (hb : ∀ i, w i ≤ Q) (hw : 0 < zeros (reverseWeight w Q))
    (hn : Tendsto n l atTop) (hk : Tendsto (fun i => (k i:ℝ) / n i) l (𝓝 (Q:ℝ)))
    (hp : ∀ᶠ i in l, k i ≤ Q*n i ∧ 0 < ((inventory w)^(n i)).coeff (k i)) :
    Tendsto (fun i => Real.log (((inventory w)^(n i)).coeff (k i)) / n i)
      l (𝓝 (Real.log (zeros (reverseWeight w Q)))) := by
  let j (i : ι) := Q*n i-k i
  have hj : Tendsto (fun i => (j i:ℝ) / n i) l (𝓝 0) := by
    have he := hk.const_sub (Q:ℝ)
    rw [sub_self] at he
    apply he.congr'
    filter_upwards [hp,hn.eventually (eventually_gt_atTop 0)] with i hi hi'
    unfold j
    rw [Nat.cast_sub hi.1,Nat.cast_mul]
    field_simp
  have hc : ∀ᶠ i in l, 0 < ((inventory (reverseWeight w Q))^(n i)).coeff (j i) := by
    filter_upwards [hp] with i hi
    rw [show j i = Q*n i-k i from rfl,← reverse_coefficient w hb hi.1]
    exact hi.2
  apply (zero_end _ hw hn hj hc).congr'
  filter_upwards [hp] with i hi
  rw [show j i = Q*n i-k i from rfl,← reverse_coefficient w hb hi.1]

end Jammed.Population.Entropy
