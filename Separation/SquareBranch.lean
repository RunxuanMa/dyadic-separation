import Separation.Localization
import Separation.SquareRates

/-! # A right-hand maximizing chart determines the actual deletion count
The proof includes the case of a slack winner. No regularity of any
other branch, and no information on the value at the old level, is used. -/
noncomputable section
namespace Separation.Square
open Geometry Distance Filter Topology Set

variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E]
  {T : Finset (V × V)} {n : F → E} {b : F → ℝ} {s : ℝ}
  {P : ℝ → V → E}

private lemma power_index {f : ℝ → ℝ} {i j : ℕ}
    (h : TwoSided f (exponent i)) (g : TwoSided f (exponent j)) : i = j := by
  have e := h.unique g
  unfold exponent at e
  rw [one_div,one_div,inv_inj] at e
  have h' : (2:ℕ)^i = 2^j := by exact_mod_cast e
  exact (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective h'

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma product_order {s a b : ℝ} {k : ℕ} (hs : 0 < s) (ha : 0 < a) (hb : 0 < b)
    (hg : ∀ᶠ h : ℝ in 𝓝[>] 0,
        a * (2*s*h+h^2) ^ exponent k ≤ dist (P (s+h)) (P s) ∧
        dist (P (s+h)) (P s) ≤ b * (2*s*h+h^2) ^ exponent k) :
    TwoSided (motion s P) (exponent k) := by
  let q := exponent k
  have hq : 0 < q := exp_pos k
  have hq' : q ≤ 1 := (exp_anti (Nat.zero_le k)).trans_eq (by norm_num [exponent])
  refine ⟨a*(2*s)^q,max 1 (b*(2*s+1)^q),by positivity,lt_max_of_lt_left one_pos,?_⟩
  have hid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [hg,hid.eventually_lt_const one_pos,self_mem_nhdsWithin] with h hh h1 hp
  have pos : 0 < h := hp
  have he : dist (s+h) s = h := by rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos pos]
  have ee : (2*s*h+h^2)^q = (2*s+h)^q*h^q := by
    rw [show 2*s*h+h^2 = (2*s+h)*h by ring,Real.mul_rpow (by positivity) pos.le]
  have ho : h ≤ h^q := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge pos h1.le hq'
  have ht := (Real.rpow_pos_of_pos pos q).le
  rw [motion,Prod.dist_eq]
  simp only [he]
  obtain ⟨hl,hu⟩ := hh
  rw [ee,← mul_assoc] at hl hu
  constructor
  · apply le_max_of_le_right
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_right pos.le) hq.le) ha.le) ht) hl
  refine max_le (ho.trans (le_mul_of_one_le_left ht (le_max_left _ _))) (hu.trans ?_)
  exact mul_le_mul_of_nonneg_right (le_max_of_le_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (add_le_add_left h1.le _) hq.le) hb.le)) ht

/-- A branch is optimal at strictly larger parameters. Its base point
may fail to maximize at the old spacing. -/
theorem branch_analysis (H : ZeroData T n b) (hs : 0 < s)
    (opt : ∀ᶠ h : ℝ in 𝓝[>] 0, Old T n b (s+h) (P (s+h)))
    {k : ℕ} (rate : TwoSided (motion s P) (exponent k)) :
    P s ∈ Winners T n b (s^2) ∧ rounds n b (s^2) (P s) = k ∧
      bestDepth T n b (s^2) = k ∧
      ((k = 0 ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, P (s+h) = P s) ∨
        ∃ a : ℝ, 0 < a ∧ Tendsto (fun h => rightLoss T n b s h / h ^ exponent k)
          (𝓝[>] 0) (𝓝 a)) := by
  have hy : Tendsto (fun h => P (s+h)) (𝓝[>] (0:ℝ)) (𝓝 (P s)) :=
    continuous_snd.continuousAt.tendsto.comp (show Tendsto (fun h => (s+h,P (s+h))) (𝓝[>] (0:ℝ)) (𝓝 (s,P s)) from
      tendsto_iff_dist_tendsto_zero.mpr (rate.vanishes (exp_pos _)))
  have hc := H.compact.of_isClosed_subset (isClosed_level n b (s^2) 0) (level_subset_zero s)
  have hi := squared_increment_tendsto hs
  have pos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < 2*s*h+h^2 := hi.eventually self_mem_nhdsWithin
  have hopt : ∀ᶠ h : ℝ in 𝓝[>] 0, P (s+h) ∈ Level n b (s^2) (2*s*h+h^2) ∧
      score T (P (s+h)) = maximumScore T (Level n b (s^2) (2*s*h+h^2)) := by
    filter_upwards [opt] with h hh
    have e : Level (V := V) n b (s^2) (2*s*h+h^2) = levelAt n b (s+h) := by
      ext y
      simp only [levelAt,Level,Set.mem_setOf_eq,RealFeas,add_zero,
        show s^2+(2*s*h+h^2) = (s+h)^2 by ring]
    rw [e]
    exact hh
  obtain ⟨h,hp,hf⟩ := (pos.and hopt).exists
  have room : ∃ x : V → E, ∃ u, 0 < u ∧ RealFeas n b (s^2) x u :=
    ⟨_,_,hp,hf.1⟩
  by_cases act : ∀ x ∈ Winners T n b (s^2), (pairs (active x n b (s^2))).Nonempty
  · obtain ⟨hx,hk,a,b',ha,hb,hg⟩ :=
      optimizer_scale H.list H.wide (sq_pos_of_pos hs) hc room act hi hy hopt
    have e := power_index (product_order hs ha hb hg) rate
    obtain ⟨c,hc',_,hl⟩ := finiteCoefficient H.list H.wide hs hc room act
    rw [e] at hl
    exact ⟨hx,hk.trans e,e,.inr ⟨c * (2*s) ^ exponent k,by positivity,hl⟩⟩
  push_neg at act
  obtain ⟨w,hw,hsl⟩ := act
  have zero := hi.eventually (slack_plateau T n b _ hc hw hsl)
  have members : ∀ᶠ h : ℝ in 𝓝[>] 0, P (s+h) ∈ Winners T n b (s^2) := by
    filter_upwards [pos,hopt,zero] with u hu hm he
    exact ⟨mem_trace_of_positive _ n b _ hu hm.1,hm.2.trans (sub_eq_zero.mp he).symm⟩
  have fin := (trace_sharpness H.list H.wide (sq_pos_of_pos hs) hc ⟨w,hw.1⟩).1
  have outside : (Winners T n b (s^2) \ {P s})ᶜ ∈ 𝓝 (P s) :=
    (fin.diff (t := {P s})).isClosed.isOpen_compl.mem_nhds (by simp)
  have fixed : ∀ᶠ u : ℝ in 𝓝[>] 0, P (s+u) = P s := by
    filter_upwards [members,hy.eventually outside] with u hu he
    exact by_contra fun hne => he ⟨hu,hne⟩
  obtain ⟨u,hu,hu',hm,he⟩ := (pos.and (hopt.and (members.and fixed))).exists
  rw [he] at hu' hm
  have op : Deletion.OpenStop (model (P s) n) (active (P s) n b (s^2)) := by
    intro i j hij _
    have hx := hu'.1.1 i j hij.1
    linarith [hij.2]
  have hr : rounds n b (s^2) (P s) = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro hpos
    exact Deletion.before_depth _ _ hpos (Or.inl op)
  have hb : bestDepth T n b (s^2) = 0 :=
    Nat.eq_zero_of_le_zero ((Nat.sInf_le (mem_image_of_mem (rounds n b (s^2)) hm)).trans_eq hr)
  have linear : TwoSided (motion s P) (exponent 0) := by
    refine ⟨1,1,one_pos,one_pos,?_⟩
    filter_upwards [fixed,self_mem_nhdsWithin] with t ht ht'
    have hpos : 0 < t := ht'
    simp [motion,ht,Prod.dist_eq,abs_of_pos hpos,exponent,hpos.le]
  have h0 := power_index linear rate
  exact ⟨hm,hr.trans h0,hb.trans h0,.inl ⟨h0.symm,fixed⟩⟩

theorem branch_depth (H : ZeroData T n b) (hs : 0 < s)
    (opt : ∀ᶠ h : ℝ in 𝓝[>] 0, Old T n b (s+h) (P (s+h)))
    {k : ℕ} (rate : TwoSided (motion s P) (exponent k)) :
    P s ∈ Winners T n b (s^2) ∧ rounds n b (s^2) (P s) = k ∧
      bestDepth T n b (s^2) = k := by
  obtain ⟨hw,hr,hb,_⟩ := branch_analysis H hs opt rate
  exact ⟨hw,hr,hb⟩

end Separation.Square
