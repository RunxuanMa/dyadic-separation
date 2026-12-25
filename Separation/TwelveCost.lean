import Separation.TwelveLift
import Separation.Curvature

/-!
# Computing the minimum over the full jet program for a twelve-site chart

The velocity is in ordinary separation and the paper counts each pair once.
The contact program uses squared separation and ordered pairs. We relate
these two normalizations and identify its minimum by uniqueness of limits.
-/
noncomputable section
namespace Separation.Square.Twelve
open Geometry Filter Topology Real Distance
open scoped RealInnerProductSpace

abbrev edges := allPairs (Fin 12)
def coeff (X v : Sites) := -gradient edges X v / 2

/-- The finite sum evaluated in the numerical appendix. -/
theorem coeff_eq (X v : Sites) :
    coeff X v = -(∑ e ∈ edges, ⟪X e.1 - X e.2, v e.1 - v e.2⟫ /
      ‖X e.1 - X e.2‖) / 2 := by
  rw [coeff,gradient_apply]

def Scale (s : ℝ) (P : ℝ → Sites) (j : ℕ) (v : Sites) : Prop :=
  Tendsto (fun h : ℝ => (h ^ exponent j)⁻¹ • (P (s+h) - P s)) (𝓝[>] 0) (𝓝 v)

variable {s c : ℝ} {P : ℝ → Sites} {f : ℝ → ℝ} {Y : ℝ × ℝ → Sites} {V : ℝ → Sites}
  {v : Sites} {j : ℕ}

theorem smooth_scale (H : DifferentiableAt ℝ P s) : Scale s P 0 (deriv P s) := by
  simpa only [Scale,show exponent 0 = 1 by norm_num [exponent],Real.rpow_one]
    using H.hasDerivAt.tendsto_slope_zero_right

/-- The smooth part has zero velocity in the square-root variable.
The coefficient of the new coordinate is scaled by the root of f'. -/
theorem root_scale (H : RootData s f c Y V) :
    Scale s (lifted f Y) 1 (√c • V s) := by
  obtain ⟨hz,_,hd,hy,he,hv,_⟩ := H
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hr : Tendsto (fun h : ℝ => f (s+h) / h) (𝓝[>] 0) (𝓝 c) := by
    simpa only [hz,sub_zero,smul_eq_mul,div_eq_inv_mul] using hd.tendsto_slope_zero_right
  have hb : DifferentiableAt ℝ (fun t => Y (t,0)) s :=
    hy.comp s (differentiableAt_id.prodMk (differentiableAt_const _))
  have ht' := ht.sqrt.smul hb.hasDerivAt.tendsto_slope_zero_right
  have hl := ht'.add (hr.sqrt.smul (hv.tendsto.comp (shifted s)))
  rw [Real.sqrt_zero,zero_smul,zero_add] at hl
  unfold Scale
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hp
  have pos : 0 < h := hp
  have eq : √h * h⁻¹ = (√h)⁻¹ := by
    have lt := Real.sqrt_pos_of_pos pos
    field_simp
    exact Real.sq_sqrt pos.le
  simp only [Function.comp_apply, lifted,hz,Real.sqrt_zero,show exponent 1 = 1/2 by
    norm_num [exponent],← Real.sqrt_eq_rpow,Real.sqrt_div' _ pos.le,he (s+h) (√(f (s+h)))]
  rw [add_sub_right_comm,smul_add,smul_smul,smul_smul,eq,div_eq_inv_mul]

theorem root_order (H : RootData s f c Y V) :
    TwoSided (motion s (lifted f Y)) (exponent 1) := by
  have ht := (root_scale H).norm
  have hn : 0 < ‖√c • V s‖ :=
    norm_pos_iff.mpr (smul_ne_zero (Real.sqrt_pos_of_pos H.2.1).ne' H.2.2.2.2.2.2)
  refine ⟨_,max 1 (‖√c • V s‖+1),half_pos hn,lt_max_of_lt_left one_pos,?_⟩
  have hid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually_const_lt (half_lt_self hn),ht.eventually_lt_const (lt_add_one _),
    self_mem_nhdsWithin,hid.eventually_lt_const one_pos] with h lo hi hp hu
  have pos : 0 < h := hp
  have pos' := Real.rpow_pos_of_pos pos (exponent 1)
  rw [norm_smul (h ^ exponent 1)⁻¹,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos'),← div_eq_inv_mul] at lo hi
  rw [motion,Prod.dist_eq,Real.dist_eq,add_sub_cancel_left,abs_of_pos pos,dist_eq_norm]
  have hle : h ≤ h ^ exponent 1 := by
    rw [show exponent 1 = 1/2 by norm_num [exponent],← Real.sqrt_eq_rpow]
    nlinarith [Real.sq_sqrt pos.le,Real.sqrt_nonneg h]
  exact ⟨le_max_of_le_right ((lt_div_iff₀ pos').mp lo).le,
    max_le (hle.trans (le_mul_of_one_le_left pos'.le (le_max_left _ _)))
      (((div_lt_iff₀ pos').mp hi).le.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) pos'.le))⟩

private lemma eligible : ZeroData edges N B := zero_eligible _ (by simp)

private lemma compactLevel (s : ℝ) : IsCompact (levelAt (V := Fin 12) N B s) :=
  eligible.compact.of_isClosed_subset (isClosed_level N B (s^2) 0) (level_subset_zero s)

/-- A contact is unavoidable even for a maximum restricted to the right trace.
Without any pair contacts, both signs of every tangential motion are allowed.
All sites would have to be corners. -/
theorem trace_contact (hs : 0 < s) {X : Sites} (hw : X ∈ Winners edges N B (s^2)) :
    (pairs (active X N B (s^2))).Nonempty := by
  classical
  have hsep := separated eligible.list (sq_pos_of_pos hs) hw
  have hneg := negative_of_max ((mem_trace_iff _ _ _ _).mp hw.1).1 wide_square
    hsep eligible.list.existsPair eligible.list.covers
    (trace_local_max _ _ _ _ (compactLevel s) hw)
  by_contra he
  have hcorner (i : Fin 12) : Corner (X i) := by
    intro a
    by_contra! hn
    let v : Sites := fun k => if k = i then EuclideanSpace.single a (1:ℝ) else 0
    have nv : v ≠ 0 := by
      intro hv
      have h := congrArg (fun z : Sites => z i a) hv
      simp [v,EuclideanSpace.single_apply] at h
    have zero (w) (h : w ∈ walls (active X N B (s^2))) : Geometry.B N w v = 0 := by
      obtain ⟨k,b⟩ := w
      rw [B_apply]
      by_cases hk : k = i
      · subst k
        have eq : ⟪N b,X i⟫ = B b := (mem_walls _ _).mp h
        cases b with
        | inl j =>
          rw [Cube.lower] at eq ⊢
          have hj : a ≠ j := fun e => hn.1 (e.symm ▸ eq)
          simp [v,EuclideanSpace.single_apply,hj.symm]
        | inr j =>
          rw [Cube.upper] at eq ⊢
          have hj : a ≠ j := fun e => hn.2 (e.symm ▸ neg_injective eq)
          simp [v,EuclideanSpace.single_apply,hj.symm]
      · simp [v,hk]
    have h₁ := hneg v ⟨fun e h => (he ⟨e,h⟩).elim,fun w h => (zero w h).ge⟩ nv
    have h₂ := hneg (-v) ⟨fun e h => (he ⟨e,h⟩).elim,fun w h => by
      rw [map_neg,zero w h,neg_zero]⟩ (neg_ne_zero.mpr nv)
    rw [map_neg] at h₂
    linarith
  let code (i : Fin 12) (a : Fin 2) := decide (X i a = 0)
  obtain ⟨i,j,hij,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt code (by simp)
  apply hsep (i,j) (by simp [edges,allPairs,Finset.mem_offDiag,hij])
  change X i = X j
  ext a
  have h := congrFun eq a
  rcases hcorner i a with hi|hi <;> rcases hcorner j a with hj|hj <;>
    simp [code,hi,hj] at h ⊢

/-- The actual leading velocity, rescaled for squared increments, belongs
to the jet program at the limiting tuple. No optimality is needed along the
approximating curve for this step. -/
theorem velocity_jet (hs : 0 < s) (hw : P s ∈ Winners edges N B (s^2))
    (hk : rounds N B (s^2) (P s) = j) (h : Scale s P j v)
    (feas : ∀ᶠ h : ℝ in 𝓝[>] 0, P (s+h) ∈ levelAt N B (s+h)) :
    jetAt N B (s^2) (P s) (((2*s) ^ exponent j)⁻¹ • v) := by
  subst j
  let k := rounds N B (s^2) (P s)
  let a := (2*s) ^ exponent k
  have ap : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  let u := Ultrafilter.of (𝓝[>] (0:ℝ))
  have hl : (u : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  have hch := chain_of_openStop (P s) N (active (P s) N B (s^2))
    ((Deletion.openStop_iff_core_empty _ _).mpr ((mem_trace_iff _ _ _ _).mp hw.1).2)
  have ht : Tendsto (fun h : ℝ => a * h ^ exponent k) (u : Filter ℝ) (𝓝 0) := by
    simpa using ((pow_tends_zero (exp_pos k)).mono_left hl).const_mul a
  have hp : ∀ᶠ h : ℝ in (u : Filter ℝ), 0 < h := hl self_mem_nhdsWithin
  have hv := (tendsto_const_nhds (x := a⁻¹)).smul (h.mono_left hl)
  apply hch.extract (compatible (P s)) ht
    (hp.mono fun _ h0 => mul_pos ap (Real.rpow_pos_of_pos h0 _)) hv
  filter_upwards [hp,feas.filter_mono hl] with r hr hf
  apply active_of_real _ _ _ _
  have hq : 0 < r ^ exponent k := Real.rpow_pos_of_pos hr _
  have fact : (a * r ^ exponent k) ^ (2^k : ℕ) = 2*s*r := by
    rw [mul_pow,root_pow hr.le]
    exact congrArg (· * r) (root_pow (show 0 ≤ 2*s by positivity) k)
  change RealFeas N B (s^2) (P s + (a * r ^ exponent k) •
    (a⁻¹ • ((r ^ exponent k)⁻¹ • (P (s+r)-P s)))) ((a * r ^ exponent k) ^ (2^k : ℕ))
  rw [fact,smul_smul,show a * r ^ exponent k * a⁻¹ = r ^ exponent k by field_simp,
    smul_inv_smul₀ hq.ne',add_comm,sub_add_cancel]
  exact ⟨fun i l hi => by nlinarith [hf.1 i l hi],hf.2⟩

/-- Attainment in ordinary-spacing units, with the manuscript's pair convention. -/
def costs (s : ℝ) (j : ℕ) : Set ℝ :=
  (fun a : ℝ => a * (2*s) ^ exponent j / 2) '' jetCosts edges N B (s^2) Set.univ j

structure Solved (s : ℝ) (P : ℝ → Sites) (j : ℕ) (v : Sites) : Prop where
  winner : P s ∈ Winners edges N B (s^2)
  noJump : jump edges N B s = 0
  localDepth : rounds N B (s^2) (P s) = j
  depth : bestDepth edges N B (s^2) = j
  velocity : Scale s P j v
  witness : jetAt N B (s^2) (P s) (((2*s) ^ exponent j)⁻¹ • v)
  positive : 0 < coeff (P s) v
  minimum : IsLeast (costs s j) (coeff (P s) v)
  limit : Tendsto (fun h => (value 12 s - value 12 (s+h)) / h ^ exponent j)
    (𝓝[>] 0) (𝓝 (coeff (P s) v))

/-- Taylor evaluation on a branch, also valid for a losing candidate. -/
theorem score_limit (h : Scale s P j v) (sep : ∀ e ∈ edges, P s e.1 ≠ P s e.2) :
    Tendsto (fun u => (score edges (P s) - score edges (P (s+u))) / u ^ exponent j)
      (𝓝[>] 0) (𝓝 (-gradient edges (P s) v)) := by
  have hp : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u ^ exponent j :=
    (positive_root j).eventually self_mem_nhdsWithin
  refine (loss_limit (Distance.derivative sep) (pow_tends_zero (exp_pos j)) hp h).congr' ?_
  filter_upwards [hp] with u hu
  rw [smul_inv_smul₀ hu.ne',shift_zero,shift,add_comm,sub_add_cancel]

/-- Paper I supplies optimality at the endpoint and immediately to the right. -/
def Wins (s : ℝ) (P : ℝ → Sites) := Old edges N B s (P s) ∧ RightOptimal s P

private theorem solve (hs : 0 < s) (ho : Wins s P)
    (rate : TwoSided (motion s P) (exponent j)) (h : Scale s P j v) : Solved s P j v := by
  obtain ⟨hw,hk,hb⟩ := branch_depth eligible hs ho.2 rate
  have noJump : jump edges N B s = 0 := sub_eq_zero.mpr (ho.1.2.symm.trans hw.2)
  have sc := score_limit h (separated eligible.list (sq_pos_of_pos hs) hw)
  have opt := ho.2
  have hr : Tendsto (fun u => rightLoss edges N B s u / u ^ exponent j)
      (𝓝[>] 0) (𝓝 (-gradient edges (P s) v)) := by
    refine sc.congr' ?_
    filter_upwards [opt] with u hu
    rw [← right_identity,noJump,sub_zero,ho.1.2,hu.2]
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  obtain ⟨r,hrp,hrw⟩ := (hp.and opt).exists
  have room : ∃ x : Sites, ∃ t, 0 < t ∧ RealFeas N B (s^2) x t :=
    ⟨P (s+r), 2*s*r, by positivity, fun i l hi => by nlinarith [hrw.1.1 i l hi],hrw.1.2⟩
  obtain ⟨a,ha,hmin,lim⟩ := finiteCoefficient eligible.list wide_square hs
    (compactLevel s) room (fun _ hw => trace_contact hs hw)
  rw [hb] at hmin lim
  have eq := tendsto_nhds_unique hr lim
  have pos : 0 < (2*s) ^ exponent j := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨hw,noJump,hk,hb,h,velocity_jet hs hw hk h (opt.mono fun _ hl => hl.1),?_,?_,?_⟩
  · rw [coeff,eq]
    exact half_pos (mul_pos ha pos)
  · rw [coeff,eq]
    refine ⟨⟨a,hmin.1,rfl⟩,?_⟩
    rintro _ ⟨b,hb',rfl⟩
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hmin.2 hb') pos.le)
      (by norm_num)
  · refine (hr.div_const 2).congr' ?_
    filter_upwards with u
    rw [← right_identity,noJump,sub_zero,value,value]
    ring

theorem solve_root (hs : 0 < s) (H : RootData s f c Y V) (ho : Wins s (lifted f Y)) :
    Solved s (lifted f Y) 1 (√c • V s) :=
  solve hs ho (root_order H) (root_scale H)

theorem solve_regular (hs : 0 < s) (H : DifferentiableAt ℝ P s) (ho : Wins s P) :
    Solved s P 0 (deriv P s) :=
  solve hs ho (regular_motion H) (smooth_scale H)

/-- At a tie, the outgoing curve need only remain feasible. Opening each
active contact to first order makes deletion stop immediately. -/
theorem continuing_depth (hs : 0 < s) (hd : DifferentiableAt ℝ P s)
    (feas : ∀ᶠ h : ℝ in 𝓝[>] 0, P (s+h) ∈ levelAt N B (s+h)) :
    rounds N B (s^2) (P s) = 0 := by
  have ha : Advance N B s (P s) (deriv P s) := by
    apply advance_limit le_rfl hd.hasDerivAt.tendsto_slope_zero_right
    filter_upwards [feas,self_mem_nhdsWithin] with h hh hp
    rwa [smul_inv_smul₀ (ne_of_gt (show 0 < h from hp)),add_comm (P s),sub_add_cancel]
  have hv := (cone_iff (P s) N (active (P s) N B (s^2)) (deriv P s)).mp
    ⟨fun i hi => (by linarith : 0 ≤ 2*s).trans (ha.1 i hi),ha.2⟩
  have hopen : Deletion.OpenStop (model (P s) N) (active (P s) N B (s^2)) := by
    intro i l hi hforce
    have he := ha.1 (i,l) ((mem_pairs _ _).mpr hi)
    rw [row_eq,hforce _ hv] at he
    linarith
  exact Nat.eq_zero_of_not_pos fun hp => Deletion.before_depth _ _ hp (.inl hopen)

end Separation.Square.Twelve
