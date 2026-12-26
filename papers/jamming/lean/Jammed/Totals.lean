import Jammed.Uniform
import Jammed.GeneralCounting

/-! # Counts over all radii at one specified population

The centres are unordered. The quotient identifies the eight symmetries
of the physical square and never identifies different radii. The two
exponential bounds use the same population variable. The sharper planar
map estimates and the additional row construction are separate arguments.
-/

noncomputable section
namespace Jammed.Plane.Totals
open Filter Finset Jammed.Population
open scoped Classical

def orbit : Setoid (Finset Pt) := ⟨Equivalent 1, equivalent_equivalence 1⟩

def unordered (n : ℕ) : Set (ℝ × Finset Pt) :=
  {z | 0 < z.1 ∧ Jam n z.1 z.2}

def classes (n : ℕ) : Set (ℝ × Quotient orbit) :=
  (fun z => (z.1,Quotient.mk orbit z.2)) '' unordered n

def B (n : ℕ) := (classes n).ncard

def interiorRadii (n : ℕ) : Set ℝ :=
  {ρ | Interior n ρ ∧ ∃ X, Jam n ρ X}

def weakValues (n : ℕ) : Set ℝ :=
  {ρ | 0 < ρ ∧ ∃ X : Finset Pt, X.card = n ∧ Physical.Packing ρ (tuple X) ∧
    Physical.LocalMaximum ρ (tuple X)}

variable {n : ℕ}

private theorem recover (X : Finset Pt) :
    (fun p : Bool → ℝ => (p false,p true)) '' Set.range (tuple X) = (X : Set Pt) := by
  ext p
  constructor
  · rintro ⟨_,⟨q,rfl⟩,rfl⟩
    exact q.property
  · intro hp
    exact ⟨_,⟨⟨p,hp⟩,rfl⟩,rfl⟩

private theorem present {X : Finset Pt} (h : X.card = n) (hn : 0 < n) :
    Nonempty (↥X) ∧ Fintype.card (↥X) ≤ n := by
  have he : Fintype.card (↥X) = n := (Fintype.card_coe X).trans h
  exact ⟨Fintype.card_pos_iff.mp (he.symm ▸ hn),he.le⟩

theorem upper (hn : 0 < n) : (classes n).Finite ∧ B n ≤ Counting.base 2 ^ n := by
  let f (z : ℝ × Finset Pt) := (z.1,Set.range (tuple z.2))
  have hm : Set.MapsTo f (unordered n) (Counting.fullUpTo Bool n) := by
    rintro ⟨ρ,X⟩ ⟨hr,hc,hp,hj,_⟩
    obtain ⟨he,hs⟩ := present hc hn
    exact ⟨hr,↥X,inferInstance,he,hs,tuple X,hp,hj,rfl⟩
  have hi : Set.InjOn f (unordered n) := by
    rintro ⟨r,X⟩ _ ⟨s,Y⟩ _ he
    have hxy : Set.range (tuple X) = Set.range (tuple Y) := congrArg Prod.snd he
    have h : (X : Set Pt) = (Y : Set Pt) := by rw [← recover X,← recover Y,hxy]
    have hrs : r = s := congrArg Prod.fst he
    exact Prod.ext hrs (Finset.coe_injective h)
  obtain ⟨hf,hb⟩ := Counting.fullUpTo_bound Bool n
  rw [Fintype.card_bool] at hb
  have hu := hf.of_injOn hm hi
  refine ⟨hu.image _,?_⟩
  unfold B classes
  exact (Set.ncard_image_le hu).trans ((Set.ncard_le_ncard_of_injOn f hm hi hf).trans hb)

theorem weak_upper (hn : 0 < n) :
    (weakValues n).Finite ∧ (weakValues n).ncard ≤ Counting.base 2 ^ n := by
  have hs : weakValues n ⊆ Counting.weakRadii Bool n := by
    rintro ρ ⟨hr,X,hc,hp,hw⟩
    obtain ⟨he,ht⟩ := present hc hn
    exact ⟨hr,↥X,inferInstance,he,ht,tuple X,hp,hw⟩
  obtain ⟨hf,hu⟩ := Counting.weakRadii_bound Bool n
  rw [Fintype.card_bool] at hu
  exact ⟨hf.subset hs,(Set.ncard_le_ncard hs hf).trans hu⟩

theorem strict_subset_weak : interiorRadii n ⊆ weakValues n := by
  rintro ρ ⟨h,X,hc,hp,hj,_⟩
  exact ⟨h.1,X,hc,hp,hj.localMaximum⟩

def μ₀ : ℝ := 135199237/100000000

/-- A lower bound for the total quotient count with its linear prefactor,
and simultaneous bounds on strict interior and all weak radius values. -/
theorem growth :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      (classes n).Finite ∧ c*n*μ₀^n ≤ (B n : ℝ) ∧ B n ≤ Counting.base 2 ^ n ∧
      (weakValues n).Finite ∧ c*n ≤ ((interiorRadii n).ncard : ℝ) ∧
      (interiorRadii n).ncard ≤ (weakValues n).ncard ∧
      (weakValues n).ncard ≤ Counting.base 2 ^ n := by
  obtain ⟨_,_,_,_,_,c,_,hc,_,he⟩ := Uniform.explicit_multiplicity
  refine ⟨c,hc,?_⟩
  filter_upwards [he,eventually_gt_atTop (0:ℕ)] with n h hn
  obtain ⟨D,hd,hm,_⟩ := h
  obtain ⟨hf,hu⟩ := upper hn
  obtain ⟨hw,hwu⟩ := weak_upper hn
  refine ⟨hf,?_,hu,hw,?_,Set.ncard_le_ncard strict_subset_weak hw,hwu⟩
  · let T (ρ : ℝ) := hf.toFinset.filter (fun z => z.1 = ρ)
    have hT (ρ : ℝ) (hρ : ρ ∈ D) : μ₀^n ≤ ((T ρ).card : ℝ) := by
      obtain ⟨hint,_,R,hj,hi,hR⟩ := hm ρ hρ
      apply hR.trans
      apply Nat.cast_le.mpr
      rw [← Set.ncard_coe_finset R,← Set.ncard_coe_finset (T ρ)]
      let f (X : Finset Pt) := (ρ,Quotient.mk orbit X)
      refine Set.ncard_le_ncard_of_injOn f ?_ ?_ (T ρ).finite_toSet
      · intro X hX
        exact mem_filter.mpr ⟨hf.mem_toFinset.mpr ⟨(ρ,X),⟨hint.1,hj X hX⟩,rfl⟩,rfl⟩
      · intro X hX Y hY e
        exact hi X hX Y hY (Quotient.exact (congrArg Prod.snd e))
    have dis : (D : Set ℝ).PairwiseDisjoint T := by
      intro r _ s _ hrs
      exact disjoint_left.mpr (fun _ a b => hrs
        ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2))
    have sub : D.biUnion T ⊆ hf.toFinset := by
      intro z hz
      obtain ⟨_,_,ht⟩ := mem_biUnion.mp hz
      exact (mem_filter.mp ht).1
    calc
      c*n*μ₀^n ≤ D.card*μ₀^n := mul_le_mul_of_nonneg_right hd (by unfold μ₀; positivity)
      _ = ∑ _ρ ∈ D, μ₀^n := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ ρ ∈ D, ((T ρ).card:ℝ) := sum_le_sum hT
      _ = ((D.biUnion T).card:ℝ) := by rw [card_biUnion dis,Nat.cast_sum]
      _ ≤ (B n : ℝ) := by
        unfold B
        rw [Set.ncard_eq_toFinset_card _ hf]
        exact Nat.cast_le.mpr (card_le_card sub)
  · have hs : (↑D : Set ℝ) ⊆ interiorRadii n := by
      intro ρ hρ
      obtain ⟨hint,_,R,hj,_,hR⟩ := hm ρ hρ
      have hr : 0 < (R.card : ℝ) := lt_of_lt_of_le (by positivity) hR
      obtain ⟨X,hX⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hr)
      exact ⟨hint,X,hj X hX⟩
    apply hd.trans
    apply Nat.cast_le.mpr
    rw [← Set.ncard_coe_finset D]
    exact Set.ncard_le_ncard hs (hw.subset strict_subset_weak)

end Jammed.Plane.Totals
