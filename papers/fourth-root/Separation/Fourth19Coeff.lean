import Separation.Fourth19Limit
import Separation.FourthMin

/-!
# The leading coefficient from the actual nineteen-point jet

Velocities here are in the unit square with a squared-spacing increment.
For the second transition a common scaling 6s of the third velocity
clears every row denominator in the dual certificate.
-/
noncomputable section
namespace Separation.Fourth19
open Separation.Fourth Separation.Deletion Separation.Contact Filter Topology
open scoped RealInnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

abbrev A := Geometry.A X
abbrev B := Geometry.B (E := Plane) (V := Site) inward
abbrev D := Geometry.D (E := Plane) (V := Site)
abbrev J (S : State Site Face) := Jet A D B (Geometry.pairs S) (Geometry.walls S)
abbrev C (S : State Site Face) := Cone A B (Geometry.pairs S) (Geometry.walls S)

lemma jet_head {S : State Site Face} {k : ℕ} {v : Physical} (h : J S k v) :
    (∀ i ∈ Geometry.pairs S, rhs k ≤ A i v) ∧ (∀ i ∈ Geometry.walls S, 0 ≤ B i v) := by
  cases h with
  | last hp hw => exact ⟨hp,hw⟩
  | next _ _ hh _ _ => exact hh

lemma jet_split {S : State Site Face} {k : ℕ} {v : Physical} (h : J S (k+1) v) :
    Admissible model S v ∧ ∃ w, J (step model S) k w ∧
      (∀ i j, S.graph.Adj i j → Forced model S i j → rhs k ≤ A (i,j) w + ‖D (i,j) v‖^2) := by
  cases h with
  | @next _ _ T U _ _ w hp hw hh ht tail =>
    have eqT : T = Geometry.pairs (step model S) :=
      Finset.ext (fun e => (hp e).trans (Geometry.pair_update X inward S e).symm)
    have eqU : U = Geometry.walls (step model S) :=
      Finset.ext (fun e => (hw e).trans (Geometry.wall_update X inward S e).symm)
    subst T U
    refine ⟨(Geometry.cone_iff X inward S v).mp hh,w,tail,?_⟩
    intro i j hij hf
    by_cases he : (i,j) ∈ Geometry.pairs (step model S)
    · exact le_add_of_le_of_nonneg ((jet_head tail).1 _ he) (sq_nonneg _)
    exact ht _ ((Geometry.mem_pairs S _).mpr hij) he ((Geometry.forced_iff X inward S _).mpr hf)

lemma jet_join {S : State Site Face} {k : ℕ} {v w : Physical}
    (hv : Admissible model S v) (hw : J (step model S) k w)
    (hp : ∀ i j, S.graph.Adj i j → rhs k ≤ A (i,j) w + ‖D (i,j) v‖^2) :
    J S (k+1) v := by
  refine Jet.next (Geometry.pair_update X inward S) (Geometry.wall_update X inward S)
    ((Geometry.cone_iff X inward S v).mpr hv) ?_ hw
  rintro ⟨i,j⟩ hij _ _
  exact hp i j ((Geometry.mem_pairs S _).mp hij)

def quad (i j : Site) (v : Vel ℝ) : ℝ :=
  ((v i).1 - (v j).1)^2 + 3*((v i).2 - (v j).2)^2

def testRow (r : ℝ) (v w : Vel ℝ) (e : Row) : Prop :=
  if e.i = e.j then 0 ≤ e.eval w else
    r ≤ spacing * factor e.kind * e.eval w + quad e.i e.j v

def forcedRow (F : Row → Prop) (e : Row) : Prop :=
  ∀ v : Vel ℝ, admissible F v → e.eval v = 0

lemma q_eval {i j : Site} {e : Row} (hl : linked e i j) (v : Vel ℝ) :
    ‖D (i,j) (physical v)‖^2 = quad e.i e.j v := by
  rcases hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals
    simp only [D,Geometry.D_apply,← real_inner_self_eq_norm_sq,inner_plane,PiLp.sub_apply,
      physical_x,physical_y,quad]
    ring_nf
    rw [c_sq]
    ring

lemma pair_test {i j : Site} {e : Row} (he : initial e) (hne : i ≠ j)
    (hl : linked e i j) (r : ℝ) (v w : Vel ℝ) :
    testRow r v w e ↔ r ≤ A (i,j) (physical w) + ‖D (i,j) (physical v)‖^2 := by
  unfold A
  rw [testRow, if_neg (linked_ne hl hne),Geometry.row_eq X inward,
    q_eval hl,linked_value he hne hl,spacing_eq]
  ring_nf

lemma lift_forced {F : Row → Prop} (hF : subrows F) {e : Row} (he : F e)
    (hf : forcedRow F e) (hn : e.i ≠ e.j) : Forced model (state F) e.i e.j := by
  intro y hy
  obtain ⟨v,rfl⟩ := physical_onto y
  rw [pair_value (hF e he) hn,hf v ((cone_iff hF v).mp hy),mul_zero]

lemma test_lower {F : Row → Prop} (hF : subrows F)
    {v w : Vel ℝ} {k : ℕ} (ht : J (step model (state F)) k (physical w))
    (hp : ∀ i j, (state F).graph.Adj i j → Forced model (state F) i j →
      rhs k ≤ A (i,j) (physical w) + ‖D (i,j) (physical v)‖^2)
    (e : Row) (he : F e) (hf : forcedRow F e) :
    testRow (rhs k) v w e := by
  by_cases hn : e.i = e.j
  · have hm : (step model (state F)).walls e.i (face e.kind) := by
      rw [state_step hF]
      refine ⟨e,⟨he,?_⟩,rfl,hn.symm,rfl⟩
      intro u hu
      simpa [Row.retain,hn] using hf u hu
    have ha := (jet_head ht).2 (e.i,face e.kind) ((Geometry.mem_walls _ _).mpr hm)
    change 0 ≤ model.wall (face e.kind) (physical w e.i) at ha
    rw [wall_value (hF _ he) hn] at ha
    rw [testRow,if_pos hn]
    exact nonneg_of_mul_nonneg_right ha (factor_pos _)
  exact (pair_test (hF _ he) hn (.inl ⟨rfl,rfl⟩) _ _ _).mpr
    (hp _ _ ⟨hn,e,he,.inl ⟨rfl,rfl⟩⟩ (lift_forced hF he hf hn))

lemma test_upper {F : Row → Prop} (hF : subrows F) {v w : Vel ℝ} {r : ℝ}
    (ht : ∀ e, F e → testRow r v w e) :
    ∀ i j, (state F).graph.Adj i j →
    r ≤ A (i,j) (physical w) + ‖D (i,j) (physical v)‖^2 := by
  rintro i j ⟨hn,e,he,hl⟩
  exact (pair_test (hF _ he) hn hl _ _ _).mp (ht e he)

lemma jet_finish {F : Row → Prop} (hF : subrows F) {v w : Vel ℝ}
    (hv : admissible F v) (ht : ∀ e, F e → testRow 1 v w e) : J (state F) 1 (physical v) := by
  refine jet_join ((cone_iff hF v).mpr hv) (w := physical w) ?_ (test_upper hF ht)
  apply Jet.last
  · rintro ⟨i,j⟩ he
    have hm := (Geometry.mem_pairs _ _).mp he
    have hx := test_upper hF ht i j hm.1
    have hy := hm.2 _ ((cone_iff hF v).mpr hv)
    simpa [D,hy] using hx
  · rintro ⟨i,f⟩ he
    obtain ⟨⟨e,hr,rfl,hj,rfl⟩,_⟩ := (Geometry.mem_walls _ _).mp he
    change 0 ≤ model.wall (face e.kind) (physical w e.i)
    rw [wall_value (hF _ hr) hj.symm]
    have hh := ht e hr
    rw [testRow,if_pos hj.symm] at hh
    exact mul_nonneg (factor_pos _).le hh

def price : Kind → ℝ
  | .x => 3
  | .y => Real.sqrt 3
  | .up | .down => 2*Real.sqrt 3
  | _ => 6

def finalRow (v z : Vel ℝ) (e : Row) : Prop :=
  if e.i = e.j then 0 ≤ e.eval z else
    0 ≤ e.eval z + price e.kind * (quad e.i e.j v - 1)

lemma eval_scale (e : Row) (t : ℝ) (w : Vel ℝ) :
    e.eval (t • w) = t * e.eval w := by
  cases h : e.kind <;> simp [Row.eval,h] <;> ring

lemma clear {e : Row} (he : initial e) (v w : Vel ℝ) :
    testRow 1 v w e ↔ finalRow v ((6*spacing) • w) e := by
  unfold testRow finalRow
  rw [eval_scale]
  split
  · exact (mul_nonneg_iff_of_pos_left (mul_pos (by norm_num) spacing_pos)).symm
  next hn =>
    have hk := (pair_facts he hn).1
    have hprice : 0 < price e.kind := by cases e.kind <;> simp [price]
    have hp : price e.kind * factor e.kind = 6 := by
      cases h : e.kind <;> simp [h,pairKind] at hk
      all_goals norm_num [price,factor]
      all_goals nlinarith [c_sq]
    rw [← mul_le_mul_iff_right₀ hprice]
    rw [show price e.kind * (spacing * factor e.kind * e.eval w + quad e.i e.j v)
      = 6 * spacing * e.eval w + price e.kind * quad e.i e.j v by
        linear_combination spacing * e.eval w * hp]
    constructor <;> intro hh <;> linarith only [hh]

def pattern (b M N p q x y r z : ℝ) : Vel ℝ := fun i =>
  match i.val with
  | 0 | 1 | 6 => (0,-b)
  | 2 => (x,y)
  | 3 | 7 | 10 | 13 => (b,0)
  | 4 | 8 | 11 | 14 => (-b,0)
  | 5 => (M,0)
  | 9 => (p,q)
  | 15 => (-N,0)
  | 18 => (r,z)
  | _ => (0,b)

def slide (a : ℝ) : Vel ℝ := fun i =>
  if i = 9 then (0,-a/Real.sqrt 3) else (0,0)

lemma slide_form {v : Vel ℝ} (h : admissible initial v) :
    ∃ a, 0 ≤ a ∧ v = slide a := by
  obtain ⟨hx,hy,ht⟩ := kernel_components (frozen0 _ h)
  refine ⟨-((v 9).2 * Real.sqrt 3),neg_nonneg.mpr
    (mul_nonpos_of_nonpos_of_nonneg ht c_pos.le),?_⟩
  funext i
  apply Prod.ext
  · simp [slide,hx,apply_ite Prod.fst]
  · by_cases hi : i = 9
    · subst i
      simp [slide,c_pos.ne']
    simp [slide,hi,hy i hi]

lemma pattern_form {v : Vel ℝ} (h : admissible residual v) :
    ∃ b M N p q x y r z, v = pattern b M N p q x y r z := by
  have hk := frozen1 v h
  unfold Kernel1 at hk
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28⟩ := hk
  refine ⟨(v 3).1,(v 5).1,-(v 15).1,(v 9).1,(v 9).2,
    (v 2).1,(v 2).2,(v 18).1,(v 18).2,?_⟩
  funext i
  fin_cases i <;> apply Prod.ext <;> simp [pattern, *]

lemma pattern_iff (b M N p q x y r z : ℝ) :
    admissible residual (pattern b M N p q x y r z) ↔
      FourthMin.rows b M N x y r z := by
  simp [admissible,residual,keptRows,Row.eval,pattern,FourthMin.rows]
  grind (splits := 30)

lemma forced_initial (e : Row) (he : initial e) (hn : e.i ≠ e.j) :
    forcedRow initial e := by
  intro v hv
  obtain ⟨a,_,rfl⟩ := slide_form hv
  have hx : ∀ f ∈ allRows, f.i ≠ f.j → f.eval (slide a) = 0 := by
    simp [allRows,Row.eval,slide]
  exact hx e he hn

def heavy : List Row := [
  ⟨0, 3, .up⟩, ⟨0, 6, .fall⟩, ⟨1, 4, .down⟩, ⟨1, 6, .rise⟩,
  ⟨3, 7, .fall⟩, ⟨4, 5, .y⟩, ⟨4, 8, .rise⟩, ⟨6, 7, .up⟩,
  ⟨6, 8, .down⟩, ⟨7, 8, .y⟩, ⟨7, 10, .x⟩, ⟨8, 11, .x⟩,
  ⟨10, 11, .y⟩, ⟨10, 12, .down⟩, ⟨10, 13, .rise⟩, ⟨11, 12, .up⟩,
  ⟨11, 14, .fall⟩, ⟨12, 16, .rise⟩, ⟨12, 17, .fall⟩, ⟨13, 16, .down⟩,
  ⟨14, 15, .y⟩, ⟨14, 17, .up⟩, ⟨0, 0, .left⟩, ⟨1, 1, .left⟩,
  ⟨3, 3, .bottom⟩, ⟨5, 5, .top⟩, ⟨13, 13, .bottom⟩, ⟨15, 15, .top⟩,
  ⟨16, 16, .right⟩, ⟨17, 17, .right⟩]

lemma heavy_sub (e : Row) (he : e ∈ heavy) : residual e := by
  have h : heavy.all (fun f => decide (f ∈ keptRows)) := by decide +kernel
  unfold residual
  exact of_decide_eq_true (List.all_eq_true.mp h e he)

lemma heavy_forced (e : Row) (he : e ∈ heavy) : forcedRow residual e := by
  intro v hv
  obtain ⟨b,M,N,p,q,x,y,r,z,rfl⟩ := pattern_form hv
  have hk : ∀ f ∈ heavy, f.eval (pattern b M N p q x y r z) = 0 := by
    simp [heavy,Row.eval,pattern]
  exact hk _ he

lemma slide_quad (a : ℝ) (i : Site) (hi : i ≠ 9) :
    quad i 9 (slide a) = a^2 ∧ quad 9 i (slide a) = a^2 := by
  simp [quad,slide,hi,div_pow]
  ring

lemma transfer (a b M N p q x y r z : ℝ) :
    testRow 0 (slide a) (pattern b M N p q x y r z) ⟨5,9,.x⟩ ∧
    testRow 0 (slide a) (pattern b M N p q x y r z) ⟨9,15,.x⟩ ↔
      0 ≤ p-M+(a / Real.sqrt spacing)^2/2 ∧
      0 ≤ -N-p+(a / Real.sqrt spacing)^2/2 := by
  rw [div_pow,Real.sq_sqrt spacing_pos.le]
  have h₁ := (slide_quad a 5 (by decide)).1
  have h₂ := (slide_quad a 15 (by decide)).2
  simp [testRow,h₁,h₂,factor,Row.eval,pattern]
  have conv (t : ℝ) : 0 ≤ spacing * 2 * t + a^2 ↔ 0 ≤ t + a^2 / spacing / 2 := by
    conv_rhs => rw [← mul_nonneg_iff_of_pos_left (mul_pos spacing_pos (show (0:ℝ) < 2 by norm_num))]
    rw [mul_add,show spacing * 2 * (a^2 / spacing / 2) = a^2 by
      field_simp [spacing_pos.ne']]
  exact and_congr (conv _) (conv _)

lemma dual_bound (b M N p q x y r z : ℝ) (w : Vel ℝ)
    (ht : ∀ e ∈ heavy, finalRow (pattern b M N p q x y r z) w e) :
    40 + 24*Real.sqrt 3 ≤ 4 * Real.sqrt 3 * FourthMin.shape b M N := by
  simp [heavy,finalRow,price,quad,Row.eval,pattern] at ht
  unfold FourthMin.shape
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11,k12,k13,k14,k15,k16,k17,k18,k19,k20,k21,k22,k23,k24,k25,k26,k27,k28,k29⟩ := ht
  linear_combination
    (3/3) * k0 +
    (1/3) * k1 +
    (3/3) * k2 +
    (1/3) * k3 +
    (3/3) * k4 +
    (12/3) * k5 +
    (3/3) * k6 +
    (1/3) * k7 +
    (1/3) * k8 +
    (8/3) * k9 +
    (4/3) * k10 +
    (4/3) * k11 +
    (8/3) * k12 +
    (1/3) * k13 +
    (3/3) * k14 +
    (1/3) * k15 +
    (3/3) * k16 +
    (1/3) * k17 +
    (1/3) * k18 +
    (3/3) * k19 +
    (12/3) * k20 +
    (3/3) * k21 +
    (4/3) * k22 +
    (4/3) * k23 +
    (12/3) * k24 +
    (12/3) * k25 +
    (12/3) * k26 +
    (12/3) * k27 +
    (4/3) * k28 +
    (4/3) * k29

def beta : ℝ := Real.sqrt (Real.sqrt 3/6+3/10)
def alpha : ℝ := Real.sqrt (2*spacing*beta)
lemma beta_pos : 0 < beta := by unfold beta; positivity
lemma beta_sq : beta^2 = Real.sqrt 3/6+3/10 := Real.sq_sqrt (by positivity)
lemma alpha_pos : 0 < alpha := Real.sqrt_pos.mpr
  (mul_pos (mul_pos (by norm_num) spacing_pos) beta_pos)
lemma alpha_sq : alpha^2 = 2*spacing*beta := Real.sq_sqrt
  (mul_pos (mul_pos (by norm_num) spacing_pos) beta_pos).le

lemma scalar_opt (a b M N p x y r z : ℝ) (ha : 0 ≤ a)
    (h0 : FourthMin.rows b M N x y r z)
    (h1 : 0 ≤ p-M+(a/Real.sqrt spacing)^2/2)
    (h2 : 0 ≤ -N-p+(a/Real.sqrt spacing)^2/2)
    (h3 : 40+24*Real.sqrt 3 ≤ 4*Real.sqrt 3*FourthMin.shape b M N) :
    alpha ≤ a := by
  obtain ⟨hm,hn⟩ := (FourthMin.eliminate b M N).mp ⟨x,y,r,z,h0⟩
  have hp := mul_le_mul_of_nonneg_left (FourthMin.curvature hm hn h1 h2)
    (show 0 ≤ 4*Real.sqrt 3 by positivity)
  have he : 4*Real.sqrt 3*(5*(alpha/Real.sqrt spacing)^4) = 40+24*Real.sqrt 3 := by
    rw [show (alpha/Real.sqrt spacing)^4 = ((alpha/Real.sqrt spacing)^2)^2 by ring,
      div_pow,alpha_sq,Real.sq_sqrt spacing_pos.le,
      show 2*spacing*beta/spacing = 2*beta by rw [div_eq_iff spacing_pos.ne']; ring,mul_pow,beta_sq]
    nlinarith [c_sq]
  by_contra! hh
  have hs := Real.sqrt_pos.mpr spacing_pos
  have hd := pow_lt_pow_left₀ ((div_lt_div_iff_of_pos_right hs).mpr hh)
    (div_nonneg ha hs.le) (by decide : (4:ℕ) ≠ 0)
  have hd' := mul_lt_mul_of_pos_left hd (show 0 < 4*Real.sqrt 3*5 by positivity)
  linarith only [hp,he,h3,hd']

lemma remove_one : step model (state initial) = state residual := by
  rw [state_step (fun _ h => h),first_step]

lemma jet_equiv (v : Physical) :
    Geometry.jetAt inward offset (spacing^2) X v ↔ J (state initial) 2 v := by
  unfold Geometry.jetAt
  rw [exact_rounds]
  change J start 2 v ↔ _
  rw [start_eq]

theorem lower_jet {v : Physical} (h : Geometry.jetAt inward offset (spacing^2) X v) :
    ∃ a, alpha ≤ a ∧ v = physical (slide a) := by
  obtain ⟨v,rfl⟩ := physical_onto v
  obtain ⟨hv,u,hu,tr⟩ := jet_split ((jet_equiv _).mp h)
  obtain ⟨a,ha,rfl⟩ := slide_form ((cone_iff (fun _ h => h) _).mp hv)
  obtain ⟨u,rfl⟩ := physical_onto u
  have ht := test_lower (fun _ h => h) hu tr
  rw [remove_one] at hu
  obtain ⟨hv1,w,hw,tr1⟩ := jet_split hu
  have hu' := (cone_iff residual_sub _).mp hv1
  obtain ⟨b,M,N,p,q,x,y,r,z,rfl⟩ := pattern_form hu'
  have h0 := (pattern_iff _ _ _ _ _ _ _ _ _).mp hu'
  have hp : initial ⟨5,9,.x⟩ := by unfold initial; decide
  have hq : initial ⟨9,15,.x⟩ := by unfold initial; decide
  obtain ⟨h1,h2⟩ := (transfer a b M N p q x y r z).mp
    ⟨ht _ hp (forced_initial _ hp (by decide)),ht _ hq (forced_initial _ hq (by decide))⟩
  obtain ⟨w,rfl⟩ := physical_onto w
  have h3 := dual_bound b M N p q x y r z ((6*spacing) • w) (fun e he =>
    (clear (residual_sub _ (heavy_sub _ he)) _ _).mp
      (test_lower residual_sub hw tr1 e (heavy_sub _ he) (heavy_forced _ he)))
  exact ⟨a,scalar_opt _ _ _ _ _ _ _ _ _ ha h0 h1 h2 h3,rfl⟩

def slope : ℝ := -Distance.gradient objective X (physical (slide 1))

lemma cost_slide (a : ℝ) :
    -Distance.gradient objective X (physical (slide a)) = a*slope := by
  have hh : physical (slide a) = a • physical (slide 1) := by
    funext i
    ext k
    fin_cases k <;> by_cases hi : i = 9 <;>
      simp [physical,slide,hi,PiLp.smul_apply,smul_eq_mul]
    ring
  rw [hh,map_smul,smul_eq_mul,slope,mul_neg]

lemma slide_ok (a : ℝ) (h : 0 ≤ a) : admissible initial (slide a) := by
  simp [admissible,initial,allRows,Row.eval,slide]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) c_pos.le

theorem slope_pos : 0 < slope := by
  apply neg_pos.mpr
  apply strict_descent
  · apply (Geometry.cone_iff _ _ _ _).mpr
    change Admissible model start _
    rw [start_eq]
    exact (cone_iff (fun _ h => h) _).mpr (slide_ok 1 zero_le_one)
  · intro hh
    have hz := congrArg (fun x : Physical => x 9 1) hh
    simp [slide,c_pos.ne'] at hz

theorem lower_bound {v : Physical} (h : Geometry.jetAt inward offset (spacing^2) X v) :
    0 < alpha*slope ∧ alpha*slope ≤ -Distance.gradient objective X v := by
  obtain ⟨a,ha,rfl⟩ := lower_jet h
  rw [cost_slide]
  exact ⟨mul_pos alpha_pos slope_pos,mul_le_mul_of_nonneg_right ha slope_pos.le⟩

lemma coefficient_scale :
    alpha * (2*spacing)^(1/4:ℝ) = FourthMin.t19 * spacing^(3/4:ℝ) := by
  have hs := spacing_pos
  have ha := alpha_pos
  have ht : 0 < FourthMin.t19 := by unfold FourthMin.t19; positivity
  have hp : ((2*spacing)^(1/4:ℝ))^4 = 2*spacing := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hq : (spacing^(3/4:ℝ))^4 = spacing^3 := by
    rw [← Real.rpow_mul_natCast hs.le]
    norm_num
  apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
  rw [mul_pow,mul_pow,hp,hq,FourthMin.t19_power,
    show alpha^4 = (alpha^2)^2 by ring,alpha_sq,mul_pow,beta_sq]
  have hc := c_pos
  field_simp
  linear_combination 400*c_sq

/-- Attaining second-order motion, and a third-order correction in
coordinates scaled by 6 times the separation. -/
def lift₁ := pattern beta beta beta 0 0 0 beta 0 beta
def lift₂ : Vel ℝ := fun i =>
  let c := Real.sqrt 3
  match i.val with
  | 0 => (0,-c)
  | 1 => (0,-3*c/5+4)
  | 2 => (0,20)
  | 3 => (-4+3*c/5,0)
  | 4 => (-6*c/5-2,c/5+2)
  | 5 => (50,0)
  | 6 => (-3*c/5,-4*c/5+2)
  | 7 => (-4,c/5+2)
  | 8 => (-9*c/5-2,0)
  | 9 => (0,0)
  | 10 => (-1,1-2*c/5)
  | 11 => (-9*c/5+1,-3*c/5-1)
  | 12 => (-3-6*c/5,-1+2*c/5)
  | 13 => (2+6*c/5,0)
  | 14 => (-3*c/5+4,-c)
  | 15 => (-50,0)
  | 16 => (0,-2+4*c/5)
  | 17 => (0,0)
  | _ => (0,20)

lemma upper_fin : ∀ e, residual e → finalRow lift₁ lift₂ e := by
  have hc : Real.sqrt 3 < 2 := by nlinarith [c_sq]
  simp only [residual, keptRows, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals simp [finalRow,quad,price,Row.eval,lift₁,lift₂,pattern]
  all_goals try ring_nf
  all_goals try rw [beta_sq]
  all_goals try ring_nf
  all_goals try simp only [c_sq]
  all_goals try norm_num
  all_goals linarith [hc,c_sq,c_pos]

lemma mid_ok : admissible residual lift₁ := by
  rw [lift₁,pattern_iff,FourthMin.rows]
  have h := beta_pos
  constructor <;> grind

lemma first_ok_alpha : admissible initial (slide alpha) := slide_ok _ alpha_pos.le

lemma transfer_upper : ∀ e, initial e → testRow 0 (slide alpha) lift₁ e := by
  have ht : ∀ e, residual e → testRow 0 (slide alpha) lift₁ e := by
    intro e he
    have hv := mid_ok e he
    rw [testRow]
    split
    · exact hv
    exact add_nonneg (mul_nonneg (mul_pos spacing_pos (factor_pos _)).le hv)
      (by unfold quad; positivity)
  have hn : ∀ e ∈ allRows, e ∈ keptRows ∨ e = ⟨5,9,.x⟩ ∨
    e = ⟨9,15,.x⟩ ∨ e = ⟨9,9,.top⟩ := by
    have h : allRows.all (fun e => decide (e ∈ keptRows ∨ e = ⟨5,9,.x⟩ ∨
      e = ⟨9,15,.x⟩ ∨ e = ⟨9,9,.top⟩)) := by decide +kernel
    exact fun e he => of_decide_eq_true (List.all_eq_true.mp h e he)
  have hu := (transfer alpha beta beta beta 0 0 0 beta 0 beta).mpr (by
    rw [div_pow,alpha_sq,Real.sq_sqrt spacing_pos.le,
      show 2*spacing*beta/spacing = 2*beta by rw [div_eq_iff spacing_pos.ne']; ring]
    constructor <;> linarith)
  intro e he
  rcases hn _ he with h|rfl|rfl|rfl
  · exact ht e h
  · exact hu.1
  · exact hu.2
  simp [testRow,lift₁,pattern,Row.eval]

theorem attained_jet : Geometry.jetAt inward offset (spacing^2) X (physical (slide alpha)) := by
  rw [jet_equiv]
  refine jet_join ((cone_iff (fun _ h => h) _).mpr first_ok_alpha)
    (w := physical lift₁) ?_ (test_upper (fun _ h => h) transfer_upper)
  rw [remove_one]
  refine jet_finish residual_sub mid_ok (w := (6*spacing)⁻¹ • lift₂) ?_
  intro e he
  rw [clear (residual_sub e he),smul_inv_smul₀ (mul_pos (by norm_num) spacing_pos).ne']
  exact upper_fin e he

theorem jet_minimum :
    IsLeast {q | ∃ v, Geometry.jetAt inward offset (spacing^2) X v ∧
        -Distance.gradient objective X v = q} (alpha*slope) := by
  refine ⟨⟨_,attained_jet,cost_slide _⟩,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact (lower_bound hv).2

theorem coefficient_pos : 0 < slope * FourthMin.t19 * spacing^(3/4:ℝ) := by
  have h := slope_pos
  have h' := spacing_pos
  unfold FourthMin.t19
  positivity

/-- Exact ordinary-spacing coefficient. The multiplier slope is the physical
vertical derivative of the unordered-pair sum at the top midpoint. -/
theorem exact_coefficient :
    ∀ᶠ R : ℝ in 𝓝[>] 0,
      Tendsto (fun h => Geometry.Fourth.nearLoss objective inward offset (spacing^2)
        X R (2*spacing*h+h^2) / h ^ (1/4 : ℝ)) (𝓝[>] 0)
        (𝓝 (slope * FourthMin.t19 * spacing^(3/4:ℝ))) := by
  filter_upwards [local_fourth_root] with R hR
  obtain ⟨a,_,hm,hl⟩ := hR
  have hh : a * (2*spacing)^(1/4:ℝ) = slope * FourthMin.t19 * spacing^(3/4:ℝ) := by
    rw [hm.unique jet_minimum,mul_comm alpha,mul_assoc,coefficient_scale,← mul_assoc]
  rw [hh] at hl
  exact hl

end Separation.Fourth19
