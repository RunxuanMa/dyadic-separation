import Jammed.AngularWedge

/-! # The alternation law at a full wheel

Both orientations work. Only bars from the six chosen tips to their
neighbouring rim vertices, their two tip neighbours and the hub enter
the argument.
-/

noncomputable section
namespace Jammed.Plane.Angular

structure Wheel (v w : ℕ → Pt) (o : Pt) (b : ℕ) : Prop where
  phase : b < 2
  nearBar : ∀ k, k < 12 → k%2 = b → Bar (v k) (w k) (near k)
  farBar : ∀ k, k < 12 → k%2 = b → Bar (v (next k)) (w k) (far k)
  inner : ∀ k, k < 12 → k%2 = b → Bar (w k) (w (later k)) (dir (next k))
  spoke : ∀ k, k < 12 → k%2 = b → Bar (w k) o (toHub k)

namespace Wheel
variable {v w : ℕ → Pt} {o : Pt} {b k : ℕ} {t : ℕ → ℝ}

theorem outer (h : Wheel v w o b) (hc : Cycle v t) (hk : k < 12) (hb : k%2 = b) :
    Edge (v k) (w k) (near k) (t k) ∧ Edge (v (next k)) (w k) (far k) (t k) := by
  have he := (hc k hk).triangle (h.nearBar k hk hb)
    (by rw [slant_eq hk]; exact h.farBar k hk hb) (outer_cross hk)
  rw [slant_eq hk] at he
  exact he

theorem square (h : Wheel v w o b) (hc : Cycle v t) (hk : k < 12) (hb : k%2 = b) :
    t (later k) = t k ∧ Edge (w k) (w (later k)) (dir (next k)) (t (next k)) := by
  have h₁ := (h.outer hc hk hb).2
  have h₂ := (h.outer hc (later_lt k) ((later_parity k).trans hb)).1
  rw [near_later] at h₂
  have he := hc (next k) (next_lt k)
  have hf := h.inner k hk hb
  have hne := square_cross hk
  exact ⟨h₂.unique (h₁.opposite he.bar hf h₂.bar (cross_flip hne)) (far_unit k),
    he.opposite h₁.bar h₂.bar hf hne⟩

theorem central (h : Wheel v w o b) (hc : Cycle v t) (hk : k < 12) (hb : k%2 = b) :
    Edge (w k) o (toHub k) (t (next k)) ∧
    Edge (w (later k)) o (toHub (later k)) (t (next k)) := by
  have he := (h.square hc hk hb).2.triangle (h.spoke k hk hb)
    (by rw [spoke_eq hk]; exact h.spoke _ (later_lt k) ((later_parity k).trans hb))
    (inner_cross hk)
  rw [spoke_eq hk] at he
  exact he

theorem two (h : Wheel v w o b) (hc : Cycle v t) (hk : k < 12) : t (later k) = t k := by
  by_cases hb : k%2 = b
  · exact (h.square hc hk hb).1
  let l := (k+11)%12
  have hl : l < 12 := Nat.mod_lt _ (by decide)
  have he : k = next l := by unfold next l; omega
  have hf : l%2 = b := by have := h.phase; unfold l; omega
  rw [he]
  exact (h.central hc (later_lt l) ((later_parity l).trans hf)).1.unique
    (h.central hc hl hf).2 (hub_unit (later_lt l))

theorem alternates (h : Wheel v w o b) (hc : Cycle v t) : Alternates t := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    rcases k with _ | ⟨_ | k⟩
    · rfl
    · rfl
    have he : k+2 = later k := by unfold later next; omega
    rw [he, h.two hc (by omega), later_parity]
    exact ih k (by omega) (by omega)

theorem fixed (h : Wheel v w o b) (hc : Cycle v t)
    (hz : ∀ k, k < 12 → t k = 0) {p : Pt} (hv : ∀ k, k < 12 → v k = p) :
    o = p ∧ ∀ k, k < 12 → k%2 = b → w k = p := by
  have tips (k : ℕ) (hk : k < 12) (hb : k%2 = b) : w k = p := by
    have he := (h.outer hc hk hb).1
    rw [hz _ hk] at he
    exact he.zero.trans (hv _ hk)
  have h₁ : b < 12 := lt_trans h.phase (by decide)
  have h₂ := Nat.mod_eq_of_lt h.phase
  have he := (h.central hc h₁ h₂).1
  rw [hz _ (next_lt _)] at he
  exact ⟨he.zero.trans (tips _ h₁ h₂), tips⟩

end Wheel

end Jammed.Plane.Angular
