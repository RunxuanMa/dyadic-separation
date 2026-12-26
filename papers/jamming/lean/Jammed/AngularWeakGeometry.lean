import Jammed.AngularWeak

/-! # Extract the indicated one-sided tests from the unit contacts -/

noncomputable section
namespace Jammed.Plane.Angular.Net

variable {d : Net} {V : Pt → Pt}

theorem UnitStruts.along (h : d.UnitStruts V) {x y u : Pt} (hx : d.Site x) (hy : d.Site y)
    (he : y - x = u) (hu : dot u u = 1) : Strut (V x) (V y) u := by
  subst u
  exact h hx hy hu

theorem UnitStruts.wheel (h : d.UnitStruts V) (hb : d.Phases) (i j : ℤ) (hi : d.full i j) :
    WheelStruts ((d.sample V).rim i j) (fun k => V (d.tip i j k)) (V (d.centre i j))
      (d.phase i j) := by
  refine ⟨hb i j hi, ?_, ?_, ?_, ?_⟩
  · intro k hk hf
    apply h.along (.rim i j hk) (.tip i j hi hk hf) _ (near_unit k)
    rw [tip, rim, add_sub_add_left_eq_sub, near_eq hk]
  · intro k hk hf
    apply h.along (.rim i j (next_lt k)) (.tip i j hi hk hf) _ (far_unit k)
    rw [tip, rim, add_sub_add_left_eq_sub, far_eq hk]
  · intro k hk hf
    apply h.along (.tip i j hi hk hf) (.tip i j hi (later_lt k) ((later_parity k).trans hf))
      _ (dir_unit (next_lt k))
    rw [tip, tip, add_sub_add_left_eq_sub, inner_eq hk]
  · intro k hk hf
    apply h.along (.tip i j hi hk hf) (.centre i j hi) _ (hub_unit hk)
    rw [tip, sub_add_cancel_left, toHub]

theorem UnitStruts.rimEdges (h : d.UnitStruts V) (i j : ℤ) (k : ℕ) (hk : k < 12) :
    Strut (V (d.rim i j k)) (V (d.rim i j (next k))) (dir k) := by
  apply h.along (.rim i j hk) (.rim i j (next_lt k)) _ (dir_unit hk)
  rw [rim, rim, add_sub_add_left_eq_sub, rim_displacement hk]

namespace UnitStruts
variable {n m : ℕ}

private theorem grid (h : d.UnitStruts V) (x : Array2)
    (mem : ∀ i j, i ≤ n → j ≤ m → d.Site (x i j))
    (dx : ∀ i j, x (i+1) j - x i j = ex)
    (dy : ∀ i j, x i (j+1) - x i j = ey) :
    GridStruts n m (fun i j => V (x i j)) ex ey where
  row i j hi hj := h.along (mem i j hi.le hj) (mem _ j hi hj) (dx i j) unit_ex
  col i j hi hj := h.along (mem i j hi hj.le) (mem i _ hi hj) (dy i j) unit_ey

private theorem strip (h : d.UnitStruts V) (p q : Line) {u f : Pt}
    (hp : ∀ i, i ≤ n+1 → d.Site (p i)) (hq : ∀ i, i ≤ n → d.Site (q i))
    (step : ∀ i, p (i+1) - p i = u) (slant : ∀ i, q i - p i = f)
    (hu : dot u u = 1) (hf : dot f f = 1) (hg : dot (f-u) (f-u) = 1) :
    StripStruts n (fun i => V (p i)) (fun i => V (q i)) u f where
  base i hi := h.along (hp i (by omega)) (hp _ (by omega)) (step i) hu
  top i hi := by
    apply h.along (hq i hi.le) (hq (i+1) hi) _ hu
    rw [sub_eq_iff_eq_add.mp (slant (i+1)), sub_eq_iff_eq_add.mp (slant i),
      add_sub_add_left_eq_sub, step]
  left i hi := h.along (hp i (by omega)) (hq _ hi) (slant i) hf
  right i hi := by
    apply h.along (hp (i+1) (by omega)) (hq i hi) _ hg
    rw [← slant i, ← step i, sub_sub_sub_cancel_right]

theorem frame (h : d.UnitStruts V) (hc : d.Pitch) : (d.sample V).Struts d.s := by
  constructor
  · intro i j
    refine h.grid (d.patch i j) (fun _ _ hi hj => .patch i j hi hj) ?_ ?_ <;>
      intro a b <;> apply Prod.ext <;> norm_num [patch, ex, ey]
  · intro i j
    refine h.grid (d.bandX i j) (fun _ _ hi hj => .bandX i j hi hj) ?_ ?_ <;>
      intro a b <;> apply Prod.ext <;> norm_num [bandX, ex, ey]
  · intro i j
    refine h.grid (d.bandY i j) (fun _ _ hi hj => .bandY i j hi hj) ?_ ?_ <;>
      intro a b <;> apply Prod.ext <;> norm_num [bandY, ex, ey]
  · intro i j
    refine h.strip (fun a => d.patch i j a 0) (fun a => d.bandX i j a 1)
      (fun _ hi => .patch i j hi (Nat.zero_le _))
      (fun _ hi => .bandX i j hi le_rfl) ?_ ?_ unit_ex ?_ ?_
    · intro a
      apply Prod.ext <;> norm_num [patch, ex]
    · intro a
      apply Prod.ext <;> norm_num [bandX, patch, under, halfSide, corner, H] <;> ring
    · norm_num [dot, under]
      linear_combination r_sq / 4
    · norm_num [dot, under, ex]
      linear_combination r_sq / 4
  · intro i j
    refine h.strip (fun a => d.patch i j a (d.s j+1)) (fun a => d.bandX i (j+1) a 0)
      (fun _ hi => .patch i j hi le_rfl)
      (fun _ hi => .bandX i (j+1) hi (by decide)) ?_ ?_ unit_ex ?_ ?_
    · intro a
      apply Prod.ext <;> norm_num [patch, ex]
    · intro a
      apply Prod.ext <;> norm_num [bandX, patch, above, halfSide, corner, hc j, H] <;> ring
    · norm_num [dot, above]
      linear_combination r_sq / 4
    · norm_num [dot, above, ex]
      linear_combination r_sq / 4
  · intro i j
    refine h.strip (d.patch i j 0) (d.bandY i j 1)
      (fun _ hi => .patch i j (Nat.zero_le _) hi)
      (fun _ hi => .bandY i j le_rfl hi) ?_ ?_ unit_ey ?_ ?_
    · intro a
      apply Prod.ext <;> norm_num [patch, ey]
    · intro a
      apply Prod.ext <;> norm_num [bandY, patch, west, halfSide, corner, H] <;> ring
    · norm_num [dot, west]
      linear_combination r_sq / 4
    · norm_num [dot, west, ey]
      linear_combination r_sq / 4
  · intro i j
    refine h.strip (d.patch i j (d.s i+1)) (d.bandY (i+1) j 0)
      (fun _ hi => .patch i j le_rfl hi)
      (fun _ hi => .bandY (i+1) j (by decide) hi) ?_ ?_ unit_ey ?_ ?_
    · intro a
      apply Prod.ext <;> norm_num [patch, ey]
    · intro a
      apply Prod.ext <;> norm_num [bandY, patch, east, halfSide, corner, hc i, H] <;> ring
    · norm_num [dot, east]
      linear_combination r_sq / 4
    · norm_num [dot, east, ey]
      linear_combination r_sq / 4

end UnitStruts
end Jammed.Plane.Angular.Net
