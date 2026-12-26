import Jammed.LayersRigidity
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Relabelling and the physical unit cube -/

noncomputable section
namespace Jammed.Layers
open Finset

variable {A B X Y : Type} [Fintype A] [Fintype B]
  {P : X → A → ℝ} {W l u D : ℝ}

/-- Actual ball radius when the centre box has side `W` in unit diameters. -/
def radius (W : ℝ) : ℝ := 1 / (2 * (W + 1))

theorem radius_pos (hW : 0 ≤ W) : 0 < radius W := by unfold radius; positivity

theorem radius_decreases {W' : ℝ} (hW : 0 ≤ W) (h : W < W') :
    radius W' < radius W :=
  one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- Each working coordinate is multiplied by a diameter, then translated by a radius. -/
def normalize (W : ℝ) (P : X → A → ℝ) (p : X) (a : A) :=
  2 * radius W * P p a + radius W

private lemma top_wall (hW : 0 ≤ W) :
    2 * radius W * W + radius W = 1 - radius W := by
  have h₁ : W + 1 ≠ 0 := by linarith
  unfold radius
  field_simp
  ring

private lemma norm_sq (W : ℝ) (P : X → A → ℝ) (p q : X) :
    sqDist (normalize W P p) (normalize W P q) =
      (2 * radius W)^2 * sqDist (P p) (P q) := by
  simp only [sqDist, normalize, add_sub_add_right_eq_sub, ← mul_sub, mul_pow, mul_sum]

theorem Packing.normalize (hp : Packing 0 W 1 P) (hW : 0 ≤ W) :
    Packing (radius W) (1 - radius W) (2 * radius W) (normalize W P) := by
  have hd : 0 < 2 * radius W := mul_pos (by norm_num) (radius_pos hW)
  constructor
  · intro p a
    obtain ⟨hl, hu⟩ := hp.walls p a
    unfold Jammed.Layers.normalize
    constructor
    · exact le_add_of_nonneg_left (mul_nonneg hd.le hl)
    exact (add_le_add_right (mul_le_mul_of_nonneg_left hu hd.le) _).trans_eq (top_wall hW)
  intro p q hpq
  rw [norm_sq]
  have he := hp.pairs p q hpq
  rw [one_pow] at he
  exact le_mul_of_one_le_right (sq_nonneg _) he

theorem Rigid.normalize (hr : Rigid 0 W 1 P) (hW : 0 ≤ W) :
    Rigid (radius W) (1 - radius W) (2 * radius W) (normalize W P) := by
  intro v hv
  apply hr
  have hd : 0 < 2 * radius W := mul_pos (by norm_num) (radius_pos hW)
  constructor
  · intro p a he
    apply hv.lo
    simp [Jammed.Layers.normalize, he]
  · intro p a he
    apply hv.hi
    unfold Jammed.Layers.normalize
    rw [he, top_wall hW]
  intro p q hpq
  have he := hv.edge p q (by rw [norm_sq, hpq, one_pow, mul_one])
  apply nonneg_of_mul_nonneg_right _ hd
  simpa only [Jammed.Layers.normalize, add_sub_add_right_eq_sub, ← mul_sub, mul_assoc,
    mul_sum] using he

/-- Restrict the labels and permute the coordinates. -/
def relabel (P : X → A → ℝ) (e : Y → X) (f : B ≃ A) (p : Y) (b : B) : ℝ := P (e p) (f b)

private lemma relabel_sq (P : X → A → ℝ) (e : Y → X) (f : B ≃ A) (p q : Y) :
    sqDist (relabel P e f p) (relabel P e f q) = sqDist (P (e p)) (P (e q)) :=
  f.sum_comp fun a => (P (e p) a - P (e q) a)^2

theorem Packing.relabel (hp : Packing l u D P) (e : Y ↪ X) (f : B ≃ A) :
    Packing l u D (relabel P e f) := by
  refine ⟨fun p a => hp.walls (e p) (f a), ?_⟩
  intro p q h
  rw [relabel_sq]
  exact hp.pairs _ _ (e.injective.ne h)

theorem Rigid.relabel (hr : Rigid l u D P) (e : Y ≃ X) (f : B ≃ A) :
    Rigid l u D (relabel P e f) := by
  intro v hv
  let w := Jammed.Layers.relabel v e.symm f.symm
  have hw : Motion l u D P w := by
    constructor
    · intro p a h
      apply hv.lo
      simpa [Jammed.Layers.relabel] using h
    · intro p a h
      apply hv.hi
      simpa [Jammed.Layers.relabel] using h
    intro p q he
    have hh := hv.edge (e.symm p) (e.symm q) (by simpa [relabel_sq] using he)
    rw [← f.sum_comp]
    simpa [w, Jammed.Layers.relabel] using hh
  have hz := hr w hw
  funext p a
  have h := congrFun (congrFun hz (e p)) (f a)
  simpa [w, Jammed.Layers.relabel] using h

/-- A physical unit-cube packing with zero velocity cone, with standard labels. -/
def Locked (d n : ℕ) (r : ℝ) : Prop :=
  0 < r ∧ ∃ P : Fin n → Fin d → ℝ, Packing r (1 - r) (2*r) P ∧ Rigid r (1 - r) (2*r) P

/-- There is another packing on the same label set at a strictly larger radius. -/
def Interior (d n : ℕ) (r : ℝ) : Prop :=
  ∃ R : ℝ, r < R ∧ ∃ P : Fin n → Fin d → ℝ, Packing R (1 - R) (2*R) P

variable {t s w m k : ℕ} {δ h : ℝ} {E : Fin s → Finset (Fin t)}

theorem Shape.side_nonneg (H : Shape w m k δ h) : 0 ≤ (m : ℝ) + δ :=
  add_nonneg (Nat.cast_nonneg _) H.dpos.le

theorem unit_grid (C : Cover E w) (H : Shape w m k δ h) :
    Locked (t+s) ((m+1)^t * (k+1)^s) (radius (m+δ)) := by
  let e := (Fintype.equivFinOfCardEq (card_site t s m k)).symm
  let f := (Fintype.equivFinOfCardEq (by simp [Axis] : Fintype.card (Axis t s) = t+s)).symm
  have hw := H.side_nonneg
  refine ⟨radius_pos hw, _, ((grid_packing C H).normalize hw).relabel e.toEmbedding f, ?_⟩
  exact ((grid_rigid C H).normalize hw).relabel e f

/-- A larger population at a larger radius furnishes strict room by restriction. -/
theorem interior_of_larger {d n N : ℕ} {r R : ℝ} (h : Locked d N R)
    (hne : n ≤ N) (hr : r < R) : Interior d n r := by
  obtain ⟨_, P, hp, _⟩ := h
  exact ⟨R, hr, _, hp.relabel (Fin.castLEEmb hne) (Equiv.refl _)⟩

end Jammed.Layers
