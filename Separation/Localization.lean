import Separation.EnvelopeFormula

/-! # Every converging choice of right-hand optimizers has the winning depth and scale -/
noncomputable section
namespace Separation.Geometry
open Deletion Filter Topology Set Distance Contact
open scoped RealInnerProductSpace Classical
variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E]
  {T : Finset (V × V)} {n : F → E} {b : F → ℝ} {s : ℝ} {x : V → E}

lemma same_power {α : Type*} {l : Filter α} [l.NeBot] {t : α → ℝ}
    (hl : Tendsto t l (𝓝[>] 0))
    {k m : ℕ} {a b : ℝ} (ha : 0 < a) (hm : k ≤ m)
    (h : ∀ᶠ i in l, a * (t i) ^ exponent m ≤ b * (t i) ^ exponent k) : m = k := by
  by_contra hn
  have lt : exponent m < exponent k := by
    unfold exponent
    apply one_div_lt_one_div_of_lt (by positivity)
    exact_mod_cast pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (lt_of_le_of_ne hm (Ne.symm hn))
  have he := ((pow_tends_zero (sub_pos.mpr lt)).comp hl).const_mul b
  rw [mul_zero] at he
  apply ha.not_ge
  apply ge_of_tendsto he
  have hp : ∀ᶠ i in l, 0 < t i := hl.eventually self_mem_nhdsWithin
  filter_upwards [h,hp] with t ht hp'
  simp only [Function.comp_apply]
  rw [Real.rpow_sub hp',← mul_div_assoc,le_div_iff₀ (Real.rpow_pos_of_pos hp' _)]
  exact ht

theorem optimizer_scale (ht : PairList T) (hw : Wide n b) (hs : 0 < s)
    (hc : IsCompact (Level (V := V) n b s 0))
    (hroom : ∃ x : V → E, ∃ u, 0 < u ∧ RealFeas n b s x u)
    (hact : ∀ x ∈ Winners T n b s, (pairs (active x n b s)).Nonempty)
    {α : Type*} {l : Filter α} [l.NeBot] {t : α → ℝ} {y : α → V → E}
    (hl : Tendsto t l (𝓝[>] 0)) (hy : Tendsto y l (𝓝 x))
    (hopt : ∀ᶠ i in l, y i ∈ Level n b s (t i) ∧
      score T (y i) = maximumScore T (Level n b s (t i))) :
    x ∈ Winners T n b s ∧ rounds n b s x = bestDepth T n b s ∧
      ∃ a b' : ℝ, 0 < a ∧ 0 < b' ∧ ∀ᶠ i in l,
        a * t i ^ exponent (bestDepth T n b s) ≤ dist (y i) x ∧
        dist (y i) x ≤ b' * t i ^ exponent (bestDepth T n b s) := by
  have hp : ∀ᶠ i in l, 0 < t i := hl.eventually self_mem_nhdsWithin
  have htr : x ∈ Trace n b s := (isClosed_trace n b s).mem_of_tendsto hy
    ((hp.and hopt).mono fun i h => mem_trace_of_positive _ n b s h.1 h.2.1)
  have hr := (squared_dyadic ht hw hs hc hroom hact).2
  have hx : x ∈ Winners T n b s := by
    have hz := (hr.vanishes (exp_pos _)).comp hl
    have he := (tendsto_const_nhds (x := maximumScore T (Trace n b s))).sub
      ((score_continuous T).continuousAt.tendsto.comp hy)
    exact ⟨htr,(sub_eq_zero.mp (tendsto_nhds_unique
      (he.congr' (hopt.mono fun _ h => congrArg (_ - ·) h.2)) hz)).symm⟩
  have hk : bestDepth T n b s ≤ rounds n b s x :=
    Nat.sInf_le (mem_image_of_mem _ hx)
  obtain ⟨c,hc',δ,hδ,hsharp⟩ := sharpWinner ht hw hs hc hx
  obtain ⟨a,ha,η,hη,hlow⟩ := (winner_rate ht hw hs hc hx (hact x hx)).1
  obtain ⟨A',M,hA,hM,bounds⟩ := hr
  have hd : Tendsto (fun i => dist (y i) x) l (𝓝 0) := by simpa using hy.dist (tendsto_const_nhds (x := x))
  have he : rounds n b s x = bestDepth T n b s := by
    apply same_power (b := M) hl ha hk
    filter_upwards [hd.eventually_lt_const hη,hp,
      (hl.mono_right nhdsWithin_le_nhds).eventually_lt_const hη,hopt,
      hl.eventually bounds] with i h1 h2 h3 h4 h5
    have h6 := hlow (y i) h1 _ h2 h3 h4.1
    simp only [h4.2] at h6
    exact h6.trans h5.2
  obtain ⟨L,hL,ε,hε,hLip⟩ := Contact.score_lipschitz (Distance.derivative (separated ht hs hx))
  refine ⟨hx,he,A'/L,M/c,by positivity,by positivity,?_⟩
  filter_upwards [hd.eventually_lt_const hδ,hd.eventually_lt_const hε,hp,hopt,
    hl.eventually bounds] with i h1 h2 h3 h4 h5
  rw [dist_eq_norm] at h1 h2 ⊢
  have h6 := hLip (y i-x) h2
  rw [shift_zero,shift,add_sub_cancel,hx.2,h4.2] at h6
  have h7 := active_of_real x n b s (z := y i-x) (h := t i) (by rw [add_sub_cancel]; exact h4.1)
  have h8 := hsharp _ h1 ⟨fun e h => h3.le.trans (h7.1 e h),h7.2⟩
  rw [cost,add_sub_cancel,h4.2] at h8
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ hL,mul_comm _ L]
    exact h5.1.trans ((le_abs_self _).trans h6)
  rw [div_mul_eq_mul_div,le_div_iff₀ hc',mul_comm _ c]
  exact h8.trans h5.2

end Separation.Geometry
