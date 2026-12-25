import Separation.TwelveAtlas

/-!
# The seven finite slope changes of the twelve-site value

The inputs from interval arithmetic bound the two *coordinate* gradients.
Here the closed atlas identifies the left value, while Solved supplies the
right limit. Five exchanges raise the signed slope and two common joins
lower it. Floor vectors use units of 10⁻⁷ and zero-based indices.
-/

noncomputable section
namespace Separation.Square.Twelve.Kinks
open Geometry Filter Topology Real Distance Event

def leftCoeff (d : Data) (i : Fin 11) : ℝ :=
  coeff (d.outgoing i (d.atCut i)) (deriv (d.outgoing i) (d.atCut i))

def leftFloor : Fin 11 → ℕ :=
  ![0,0,963977627,619971631,0,176292760832,0,1228043557,1084538930,751989292,748746811]

def rightFloor : Fin 11 → ℕ :=
  ![0,0,680628078,1704111674,0,908375435,0,1147249513,1064208951,749618494,1413230019]

def band (n : ℕ) (a : ℝ) : Prop :=
  (n:ℝ)/10000000 < a ∧ a < ((n:ℝ)+1)/10000000

/-- No one-sided differentiability or slope estimate of the optimal
value is assumed here. The incoming velocity is taken from the atlas. -/
structure Bounds (d : Data) : Prop where
  smooth : ∀ i, event i ≠ root → DifferentiableAt ℝ (d.outgoing i) (d.atCut i)
  left : ∀ i, event i ≠ root → band (leftFloor i) (leftCoeff d i)
  right : ∀ i, event i ≠ root → band (rightFloor i) (d.a i)

variable {d : Data} {i : Fin 11}

theorem regular_speed (d : Data) (he : event i ≠ root) :
    d.speed i = deriv (d.incoming i) (d.atCut i) := by
  fin_cases i <;> first | rfl | exact (he rfl).elim

theorem incoming_coeff (d : Data) (he : event i ≠ root) :
    d.a i = coeff (d.incoming i (d.atCut i)) (deriv (d.incoming i) (d.atCut i)) := by
  rw [Data.a,regular_speed d he]

private lemma band_order {m n : ℕ} {a b : ℝ} (ha : band m a) (hb : band n b)
    (h : m < n) : a < b := by
  have h' : (m:ℝ)+1 ≤ n := by exact_mod_cast h
  exact ha.2.trans ((div_le_div_of_nonneg_right h' (by norm_num : (0:ℝ) ≤ 10000000)).trans_lt hb.1)

private lemma floors :
    (∀ k, event k = tie → rightFloor k < leftFloor k) ∧
    (∀ k, event k = kink → leftFloor k < rightFloor k) := by
  decide

theorem exchange (hb : Bounds d) (ht : event i = tie) : -leftCoeff d i < -d.a i := by
  have he : event i ≠ root := by rw [ht]; decide
  exact neg_lt_neg (band_order (hb.right i he) (hb.left i he) (floors.1 i ht))

theorem common_join (hb : Bounds d) (hk : event i = kink) : -d.a i < -leftCoeff d i := by
  have he : event i ≠ root := by rw [hk]; decide
  exact neg_lt_neg (band_order (hb.left i he) (hb.right i he) (floors.2 i hk))

/-- A single continuously labelled tuple, differentiated independently
of whether it maximizes the distance sum. -/
theorem branch_derivative {P : ℝ → Sites} {s : ℝ}
    (hd : DifferentiableAt ℝ P s) (hs : 0 < s) (h : P s ∈ levelAt N B s) :
    HasDerivAt (fun t => score edges (P t)/2) (-coeff (P s) (deriv P s)) s := by
  have sep : ∀ e ∈ edges, P s e.1 ≠ P s e.2 := by
    intro e he eq
    have q := h.1 e.1 e.2 ((zero_eligible (Fin 12) (by simp)).list.proper e he)
    rw [eq,sub_self,norm_zero] at q
    nlinarith
  have h₁ := (Distance.derivative sep).comp_hasDerivAt_of_eq s
    (hd.hasDerivAt.sub_const (P s)) (by simp)
  have h₂ : HasDerivAt (fun t => score edges (P t)) (gradient edges (P s) (deriv P s)) s := by
    simpa only [Function.comp_def,shift,add_comm (P s),sub_add_cancel] using h₁
  simpa only [coeff,neg_div,neg_neg] using h₂.div_const 2

/-- Both sides use signed increments h and the usual difference quotient. -/
def quotient (s h : ℝ) : ℝ := (value 12 (s+h) - value 12 s) / h

theorem left_limit (H : Atlas d) (hm : StrictMono d.cut)
    (hd : DifferentiableAt ℝ (d.outgoing i) (d.atCut i)) :
    Tendsto (quotient (d.atCut i)) (𝓝[<] 0) (𝓝 (-leftCoeff d i)) := by
  obtain ⟨hs,ht⟩ := cut_interior hm i
  have lower : d.lo i.castSucc < d.atCut i :=
    hm (show i.castSucc.castSucc < i.succ.castSucc by change i.val < i.val+1; omega)
  have upper : d.hi i.castSucc = d.atCut i := rfl
  have win : Old edges N B (d.atCut i) (d.outgoing i (d.atCut i)) :=
    (H.complete _ hs ht _).mpr ⟨i.castSucc,⟨lower.le,upper.ge⟩,rfl⟩
  have lim := (branch_derivative hd hs win.1).tendsto_slope_zero_left
  have hid : Tendsto (fun h : ℝ => h) (𝓝[<] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin,hid.eventually_const_lt (neg_lt_zero.mpr hs),
    hid.eventually_const_lt (sub_neg.mpr lower)] with h hn h₁ h₂
  have hneg : h < 0 := hn
  have next : Old edges N B (d.atCut i+h) (d.outgoing i (d.atCut i+h)) :=
    (H.complete _ (by linarith) (by linarith) _).mpr
      ⟨i.castSucc,⟨by linarith,by linarith⟩,rfl⟩
  rw [quotient,value,value,smul_eq_mul,win.2,next.2,div_eq_inv_mul _ h]

theorem right_limit (he : event i ≠ root)
    (hr : Solved (d.atCut i) (d.incoming i) (index i) (d.speed i)) :
    Tendsto (quotient (d.atCut i)) (𝓝[>] 0) (𝓝 (-d.a i)) := by
  have lim := hr.limit.neg
  have eq : exponent (index i) = 1 := by simp [index,he,exponent]
  refine lim.congr' ?_
  filter_upwards with h
  rw [quotient,eq,Real.rpow_one,← neg_div,neg_sub]

structure Result (d : Data) (i : Fin 11) : Prop where
  left : Tendsto (quotient (d.atCut i)) (𝓝[<] 0) (𝓝 (-leftCoeff d i))
  right : Tendsto (quotient (d.atCut i)) (𝓝[>] 0) (𝓝 (-d.a i))
  positive : 0 < leftCoeff d i ∧ 0 < d.a i
  upward : event i = tie → -leftCoeff d i < -d.a i
  downward : event i = kink → -d.a i < -leftCoeff d i
  nondiff : ¬ DifferentiableAt ℝ (value 12) (d.atCut i)

theorem at_cut (H : Atlas d) (hm : StrictMono d.cut) (hb : Bounds d)
    (he : event i ≠ root) (hr : Solved (d.atCut i) (d.incoming i) (index i) (d.speed i)) :
    Result d i := by
  have hl := left_limit H hm (hb.smooth i he)
  have hr' := right_limit he hr
  refine ⟨hl,hr',⟨lt_of_le_of_lt (by positivity) (hb.left i he).1,hr.positive⟩,
    exchange hb,common_join hb,?_⟩
  intro hd
  have eqL : Tendsto (quotient (d.atCut i)) (𝓝[<] 0)
      (𝓝 (deriv (value 12) (d.atCut i))) := by
    unfold quotient
    simpa only [div_eq_inv_mul,smul_eq_mul] using hd.hasDerivAt.tendsto_slope_zero_left
  have eqR : Tendsto (quotient (d.atCut i)) (𝓝[>] 0)
      (𝓝 (deriv (value 12) (d.atCut i))) := by
    unfold quotient
    simpa only [div_eq_inv_mul,smul_eq_mul] using hd.hasDerivAt.tendsto_slope_zero_right
  have eq := (tendsto_nhds_unique hl eqL).trans (tendsto_nhds_unique eqR hr')
  cases e : event i with
  | root => exact he e
  | tie => exact (exchange hb e).ne eq
  | kink => exact (common_join hb e).ne eq.symm

end Separation.Square.Twelve.Kinks
