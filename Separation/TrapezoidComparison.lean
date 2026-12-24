import Separation.TrapezoidBase

/-! # Exact local comparison using squared distances in a fixed box -/
noncomputable section
namespace Separation.Trapezoid
open Geometry Distance Square Filter Topology
open scoped Classical
variable {x : Triple} {t h : ℝ} {p q r : Plane}



structure Params (t a c d : ℝ) : Prop where
  pos : 1 < t
  ha : 0 < a
  hc : 0 < c
  small : c ≤ 1/10
  eq1 : t^2 = 1 + a^2
  eq2 : c^2 = 2*a
  diag : d^2 = 1 + (1-c)^2
  hd : 0 < d

def trial (a c : ℝ) : Triple := ![pt 0 a,pt 1 0,pt c 1]
@[simp] lemma trial0 (a c) : trial a c 0 = pt 0 a := rfl
@[simp] lemma trial1 (a c) : trial a c 1 = pt 1 0 := rfl
@[simp] lemma trial2 (a c) : trial a c 2 = pt c 1 := rfl

variable {a c d : ℝ}

lemma inside_pt {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hy : v ≤ 1) (h : u+v/2 ≤ 1) :
    InTrap (pt u v) := by
  refine ⟨?_,h⟩
  intro j
  fin_cases j
  · exact ⟨hu,show u ≤ 1 by linarith⟩
  exact ⟨hv,hy⟩

lemma Params.realized (H : Params t a c d) :
    feasible t (trial a c) ∧ total (trial a c) = 2*t + d := by
  have ht := H.pos
  have ha := H.ha
  have hc := H.hc
  have hl := H.small
  have ha' : a ≤ 1/10 := by nlinarith [H.eq2]
  have he : t ≤ d := by nlinarith [H.hd,H.diag,H.eq1]
  have h1 : ‖trial a c 0 - trial a c 1‖ = t := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by linarith : 0 ≤ t)).mp
    rw [norm_sub]
    simp only [trial0,trial1,pt0,pt1]
    linarith [H.eq1]
  have h2 : ‖trial a c 0 - trial a c 2‖ = t := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by linarith : 0 ≤ t)).mp
    rw [norm_sub]
    simp only [trial0,trial2,pt0,pt1]
    linarith [H.eq1,H.eq2]
  have h3 : ‖trial a c 1 - trial a c 2‖ = d := by
    apply (sq_eq_sq₀ (norm_nonneg _) H.hd.le).mp
    rw [norm_sub]
    simp only [trial1,trial2,pt0,pt1]
    linarith [H.diag]
  refine ⟨feasible_three ?_ h1.ge h2.ge (he.trans h3.ge),by rw [per,h1,h2,h3];ring⟩
  intro i
  fin_cases i
  · exact inside_pt le_rfl ha.le (by linarith) (by linarith)
  · exact inside_pt zero_le_one le_rfl zero_le_one (by norm_num)
  exact inside_pt hc.le zero_le_one le_rfl (by linarith)

def Near (x : Triple) := x 0 0 < 1/10 ∧ x 0 1 < 1/10 ∧ 9/10 < x 1 0 ∧
  x 1 1 < 1/10 ∧ x 2 0 < 1/10 ∧ 9/10 < x 2 1

lemma first_contact (H : Params t a c d) {x y u v : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1/10) (hy : 0 ≤ y) (hy' : y ≤ 1/10)
    (hu : 9/10 ≤ u) (hv : 0 ≤ v) (hv' : v ≤ 1/10) (hu' : u+v/2 ≤ 1)
    (h1 : t^2 ≤ (x-u)^2 + (y-v)^2) :
    v ≤ y ∧ a ≤ y ∧ x ≤ y^2 := by
  have h2 : a^2 + v - v^2/4 ≤ (y-v)^2 := by
    linarith [H.eq1,mul_nonneg (show 0 ≤ 1-v/2-(u-x) by linarith)
      (show 0 ≤ 1-v/2+(u-x) by linarith)]
  have h3 : v^2 < (y-v)^2 := by nlinarith [sq_pos_of_pos H.ha]
  have h4 : v ≤ y := by
    by_contra! h
    nlinarith
  have h5 : (y-v)^2 ≤ y^2 := by nlinarith
  have h6 : (x-u)^2 ≤ (1-x)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 1-u by linarith) (show 0 ≤ 1+u-2*x by linarith)]
  exact ⟨h4,by nlinarith [H.ha],by nlinarith [H.eq1,sq_nonneg a]⟩

lemma second_contact (H : Params t a c d) {x y w z : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1/10) (hy : a ≤ y) (hy' : y ≤ 1/10)
    (hw : 0 ≤ w) (hz : 9/10 ≤ z) (hz' : z ≤ 1) (hxy : x ≤ y^2)
    (h2 : t^2 ≤ (x-w)^2+(y-z)^2) : c ≤ w-x := by
  have ha := H.ha
  have h3 : a^2 + 2*y-y^2 ≤ (x-w)^2 := by
    linarith [H.eq1,mul_nonneg (show 0 ≤ 1-z by linarith) (show 0 ≤ 1+z-2*y by linarith)]
  have h4 : x^2 < (x-w)^2 := by nlinarith [sq_nonneg a]
  have he : x ≤ w := by
    by_contra! hn
    nlinarith
  have h5 : c^2 ≤ (x-w)^2 := by
    linarith [H.eq2,mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ 2-a-y by linarith)]
  nlinarith [H.hc]

lemma short_est {u l r : ℝ} (ht : 1 ≤ t) (hu : t ≤ u)
    (hl : 0 ≤ l) (hf : u^2 - t^2 ≤ r/5 - (3/2)*l) :
    u-t ≤ r/10 - l/2 := by
  have ha : 0 ≤ u-t := by linarith
  linarith [mul_nonneg ha (show 0 ≤ u+t-2 by linarith)]

lemma long_est {u l : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 2) (hd : 0 < d) (hd' : d ≤ 2)
    (hl : 0 ≤ l) (he : l ≤ d^2-u^2) : u ≤ d-l/4 := by
  have hh : u ≤ d := by nlinarith
  linarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 4-d-u by linarith)]

lemma short_gain {x y a : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (ha : a ≤ y) (hl : y ≤ 1/10) :
    (y-x)^2-a^2 ≤ (y-a)/5 := by
  linarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 1/5-y-a by linarith),
    mul_nonneg hx (show 0 ≤ 2*y-x by linarith)]

set_option maxHeartbeats 700000 in
lemma scalar_compare (H : Params t a c d) {X Y U V W Z α β γ : ℝ}
    (hx0 : 0 ≤ X) (hx' : X < 1/10) (hy : 0 ≤ Y) (hy' : Y < 1/10)
    (hu : 9/10 < U) (hu' : U ≤ 1) (hv : 0 ≤ V) (hv' : V < 1/10)
    (hw : 0 ≤ W) (hw' : W < 1/10) (hz : 9/10 < Z) (hz' : Z ≤ 1)
    (hh : U+V/2 ≤ 1) (h1 : t ≤ α) (h2 : t ≤ β) (h3 : 0 ≤ γ) (h4 : γ ≤ 2)
    (e1 : α^2 = (X-U)^2+(Y-V)^2) (e2 : β^2 = (X-W)^2+(Y-Z)^2)
    (e3 : γ^2 = (U-W)^2+(V-Z)^2) (hs : 2*t+d ≤ α+β+γ) :
    X = 0 ∧ Y = a ∧ U = 1 ∧ V = 0 ∧ W = c ∧ Z = 1 := by
  have ht := H.pos
  have h1' := pow_le_pow_left₀ (by linarith : 0 ≤ t) h1 2
  have h2' := pow_le_pow_left₀ (by linarith : 0 ≤ t) h2 2
  rw [e1] at h1'
  rw [e2] at h2'
  obtain ⟨hvy,hay,hxy⟩ := first_contact H hx0 hx'.le hy hy'.le hu.le hv hv'.le hh h1'
  have hcw := second_contact H hx0 hx'.le hay hy'.le hw hz.le hz' hxy h2'
  have ha := H.ha
  have hc := H.hc
  have hl := H.small
  have hax : c ≤ W := by linarith
  have hab : α-t ≤ (Y-a)/10 - (X + (1-U))/2 := by
    apply short_est ht.le h1 (by linarith)
    rw [e1,H.eq1]
    have hu1 : (X-U)^2-1 ≤ -(3/2)*(X + (1-U)) := by
      linarith [mul_nonneg (show 0 ≤ 1-U+X by linarith)
        (show 0 ≤ U-X-1/2 by linarith)]
    have hv1 : (Y-V)^2-a^2 ≤ (Y-a)/5 := by
      exact short_gain hv hvy hay hy'.le
    linarith
  have hac : β-t ≤ (W-c)/10 - (Y-a+(1-Z))/2 := by
    apply short_est ht.le h2 (by linarith)
    rw [e2,H.eq1]
    have hu1 : (Y-Z)^2-(1-a)^2 ≤ -(3/2)*(Y-a+(1-Z)) := by
      linarith [mul_nonneg (show 0 ≤ 1-a-Z+Y by linarith)
        (show 0 ≤ 1-a+Z-Y-3/2 by linarith)]
    have hv1 : (X-W)^2-c^2 ≤ (W-c)/5 := by
      rw [show (X-W)^2 = (W-X)^2 by ring]
      exact short_gain hx0 (by linarith) hax hw'.le
    linarith [H.eq2]
  have hbc : γ ≤ d - (1-U+(W-c)+V+(1-Z))/4 := by
    apply long_est h3 h4 H.hd
      (by nlinarith only [hc,hl,H.hd,H.diag]) (by linarith)
    rw [e3,H.diag]
    linarith [mul_nonneg (show 0 ≤ 1-c-U+W by linarith)
        (show 0 ≤ U-W-c by linarith),
      mul_nonneg (show 0 ≤ 1-Z+V by linarith) (show 0 ≤ Z-V by linarith)]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [hab,hac,hbc,hs,hax,hay,hx0,hu',hv,hz']

lemma compare (H : Params t a c d) (hx : feasible t x) (hn : Near x)
    (hs : 2*t+d ≤ total x) : x = trial a c := by
  obtain ⟨hx',hy',hu,hv',hw',hz⟩ := hn
  have hi := fun i => (hx.1 i).1
  have h1 := hx.2 0 1 (by decide)
  have h2 := hx.2 0 2 (by decide)
  rw [per] at hs
  have ht1 := scalar_compare H (hi 0 0).1 hx' (hi 0 1).1 hy' hu (hi 1 0).2 (hi 1 1).1 hv'
    (hi 2 0).1 hw' hz (hi 2 1).2 (hx.1 1).2 h1 h2 (norm_nonneg _)
    (diameter (hi 1) (hi 2)) (norm_sub _ _) (norm_sub _ _) (norm_sub _ _) hs
  funext i
  ext j
  fin_cases i <;> fin_cases j
  exact ht1.1
  exact ht1.2.1
  exact ht1.2.2.1
  exact ht1.2.2.2.1
  exact ht1.2.2.2.2.1
  exact ht1.2.2.2.2.2

end Separation.Trapezoid
