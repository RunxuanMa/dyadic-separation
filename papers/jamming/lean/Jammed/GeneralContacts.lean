import Jammed.General

/-! # A rigid packing touches opposite walls and has a tight pair

These observations recover the spacing or the box size, in addition to the
labelled coordinates in the comparison lemmas of Jammed.General.
-/

noncomputable section
namespace Jammed

variable {I A : Type*} [Fintype A] {W U q p : ℝ} {x y : I → A → ℝ}

theorem ActiveLE.refl (W q : ℝ) (x : I → A → ℝ) : ActiveLE W q x W q x :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ _ h => h⟩

theorem ActiveLE.trans {Z r : ℝ} {z : I → A → ℝ}
    (hxy : ActiveLE W q x U p y) (hyz : ActiveLE U p y Z r z) : ActiveLE W q x Z r z :=
  ⟨fun i a h => hyz.lo i a (hxy.lo i a h), fun i a h => hyz.hi i a (hxy.hi i a h),
    fun i j hij h => hyz.pair i j hij (hxy.pair i j hij h)⟩

variable [Nonempty I]

/-- Every upper wall is touched. Otherwise a common translation is admissible. -/
theorem Rigid.exists_upper (hr : Rigid W q x) (a : A) : ∃ i, x i a = W := by
  classical
  by_contra h
  push_neg at h
  have hv : Motion W q x (fun _ b => if b = a then 1 else 0) := by
    constructor
    · intro i b _
      split <;> simp
    · intro i b hb
      simp [show b ≠ a from fun e => h i (e ▸ hb)]
    · intro i j _ _
      simp [PairRate]
  obtain ⟨i⟩ := ‹Nonempty I›
  simpa using hr _ hv i a

/-- Every lower wall is touched. -/
theorem Rigid.exists_lower (hr : Rigid W q x) (a : A) : ∃ i, x i a = 0 := by
  classical
  by_contra h
  push_neg at h
  have hv : Motion W q x (fun _ b => if b = a then -1 else 0) := by
    constructor
    · intro i b hb
      simp [show b ≠ a from fun e => h i (e ▸ hb)]
    · intro i b _
      split <;> simp
    · intro i j _ _
      simp [PairRate]
  obtain ⟨i⟩ := ‹Nonempty I›
  simpa using hr _ hv i a

variable [Nonempty A]

/-- Positive box width excludes a rigid family having no pair contact. -/
theorem Rigid.exists_contact (hr : Rigid W q x) (hW : 0 < W) :
    ∃ i j, i ≠ j ∧ DistSq x i j = q := by
  by_contra h
  have hv : Motion W q x (fun i a => -x i a) := by
    constructor
    · intro i a ha
      simp [ha]
    · intro i a ha
      exact neg_nonpos.mpr (ha.symm ▸ hW.le)
    · exact fun i j hij he => False.elim (h ⟨i, j, hij, he⟩)
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨i, hi⟩ := hr.exists_upper a
  exact hW.ne ((neg_eq_zero.mp (hr _ hv i a)).symm.trans hi)

/-- Fixed squared separation and a labelled active graph determine both width
and positions. The index sets are nonempty so that at least one wall exists. -/
theorem rigid_unique_width (hx : Rigid W q x) (hy : Rigid U q y)
    (hxy : ActiveLE W q x U q y) (hyx : ActiveLE U q y W q x) : W = U ∧ x = y := by
  have h := rigid_unique_fixed_q hx hy hxy hyx
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨i, hi⟩ := hx.exists_upper a
  subst y
  exact ⟨hi.symm.trans (hxy.hi i a hi), rfl⟩

/-- Fixed positive box width and a labelled active graph determine both squared
separation and positions. -/
theorem rigid_unique_spacing (hW : 0 < W) (hx : Rigid W q x) (hy : Rigid W p y)
    (hxy : ActiveLE W q x W p y) (hyx : ActiveLE W p y W q x) : q = p ∧ x = y := by
  have h := rigid_unique_fixed_W hx hy hxy hyx
  obtain ⟨i, j, hij, he⟩ := hx.exists_contact hW
  subst y
  exact ⟨he.symm.trans (hxy.pair i j hij he), rfl⟩

end Jammed
