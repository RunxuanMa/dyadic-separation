import Separation.MaximaCount
import Separation.LocalPaths

/-! # Endpoint, sharpness and component characterizations in the paper notation -/
noncomputable section
namespace Separation.Geometry
open scoped RealInnerProductSpace
open Deletion Filter Topology Set Distance Contact
variable {V F E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype V]
  [Fintype F] [FiniteDimensional ℝ E] {T : Finset (V × V)}
  {n : F → E} {b : F → ℝ} {s : ℝ} {x : V → E}

/-- In a convex container a single strictly separated tuple suffices for
density of the strict superlevel at zero. The clopen trace gives a short proof. -/
theorem trace_zero (hr : ∃ t : ℝ, 0 < t ∧ (levelAt (V := V) n b t).Nonempty) :
    Trace (V := V) n b 0 = levelAt n b 0 := by
  rw [levelAt,zero_pow (by decide : 2 ≠ 0)]
  let L := Level (V := V) n b 0 0
  have hc : Convex ℝ L := by
    intro x hx y hy a c ha hc he
    refine ⟨fun i j _ => by rw [add_zero]; exact sq_nonneg _,?_⟩
    intro i w
    rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,inner_add_right,
      real_inner_smul_right,real_inner_smul_right]
    calc
      b w = (a+c)*b w := by rw [he,one_mul]
      _ ≤ _ := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hx.2 _ _) ha) (mul_le_mul_of_nonneg_left (hy.2 _ _) hc)
  obtain ⟨t,ht,y,hy⟩ := hr
  have hy' : y ∈ Trace n b 0 := mem_trace_of_positive y n b 0 (sq_pos_of_pos ht)
    ⟨fun i j hij => by linarith [hy.1 i j hij],hy.2⟩
  haveI : PreconnectedSpace L := isPreconnected_iff_preconnectedSpace.mp hc.isPreconnected
  refine Set.Subset.antisymm (trace_subset_level ..) ?_
  intro z hz
  exact isPreconnected_univ.subset_isClopen (isClopen_trace n b 0)
    ⟨⟨y,trace_subset_level n b 0 hy'⟩,mem_univ _,hy'⟩ (mem_univ (⟨z,hz⟩ : L))

/-- The right limit in ordinary spacing, including the collision endpoint. -/
theorem right_trace_value (H : ZeroData T n b) (hs : 0 ≤ s)
    (hr : ∃ t : ℝ, s < t ∧ (levelAt (V := V) n b t).Nonempty) :
    Tendsto (fun h => best T n b (s+h)) (𝓝[>] 0)
      (𝓝 (maximumScore T (Trace n b (s^2)))) := by
  rcases hs.eq_or_lt with he|hp
  · subst s
    rw [zero_pow (by decide : 2 ≠ 0),trace_zero H.room]
    simpa only [zero_add] using
      ((continuousWithinAt_Ioi_iff_Ici.mpr (zero_continuous H)).tendsto)
  obtain ⟨t,ht,y,hy⟩ := hr
  have hc := H.compact.of_isClosed_subset (isClosed_level n b (s^2) 0) (level_subset_zero s)
  have hu : 0 < t^2-s^2 := by nlinarith
  have hf : RealFeas n b (s^2) y (t^2-s^2) :=
    ⟨fun i j hij => by linarith [hy.1 i j hij],hy.2⟩
  apply (trace_limit H.list H.wide hp hc ⟨y,_,hu,hf⟩).congr
  intro h
  have hL : Level (V := V) n b (s^2) (2*s*h+h^2) = levelAt n b (s+h) := by
    ext z
    simp only [levelAt,Level,Set.mem_setOf_eq,RealFeas,add_zero,
      show s^2+(2*s*h+h^2) = (s+h)^2 by ring]
  rw [hL]
  rfl

/-- Both equivalences in Theorem 2.1 at a fixed feasible tuple. -/
theorem sharp_iff (H : LeftData T n b s) (hx : x ∈ levelAt n b s) :
    (x ∈ localMaxima T n b (s^2) ↔
      ∀ v, Cone (A x) (B n) (pairs (active x n b (s^2))) (walls (active x n b (s^2))) v →
        v ≠ 0 → gradient T x v < 0) ∧
    (x ∈ localMaxima T n b (s^2) ↔
      ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ z : V → E, ‖z‖ < δ →
        x+z ∈ levelAt n b s → c * ‖z‖ ≤ score T x - score T (x+z)) := by
  have hsep (e) (he : e ∈ T) : x e.1 ≠ x e.2 := by
    intro h
    have hh := hx.1 _ _ (H.list.proper e he)
    rw [h,sub_self,norm_zero] at hh
    linarith [sq_pos_of_pos H.pos]
  refine ⟨⟨?_,?_⟩,⟨fun h => sharpness_of_max hx H.wide hsep
    H.list.existsPair H.list.covers h.2,?_⟩⟩
  · rintro ⟨_,r,hr,hm⟩
    obtain ⟨ρ,hρ,chart⟩ := local_chart x n b (s^2) hx
    exact negative_of_max hx H.wide hsep H.list.existsPair H.list.covers
      ⟨min r ρ,lt_min hr hρ,fun z hz hf => hm _ (lt_min_iff.mp hz).1
        ((chart z 0 (lt_min_iff.mp hz).2 le_rfl hρ).mp hf)⟩
  · intro hn
    obtain ⟨c,hc,δ,hδ,hs⟩ := Contact.sharpness D hn (Distance.derivative hsep)
    refine ⟨hx,δ,hδ,fun z hz hf => ?_⟩
    have hh := hs _ hz (active_of_real x n b (s^2) hf)
    rw [shift_zero,shift] at hh
    linarith [mul_nonneg hc.le (norm_nonneg z)]
  rintro ⟨c,hc,δ,hδ,hs⟩
  exact ⟨hx,δ,hδ,fun z hz hf => sub_nonneg.mp
    ((mul_nonneg hc.le (norm_nonneg z)).trans (hs z hz hf))⟩

omit [FiniteDimensional ℝ E] in
theorem component_open (hc : IsCompact (Level (V := V) n b s 0)) (x : V → E) :
    IsOpen ((fun y : ↥(Level (V := V) n b s 0) => y.val) ⁻¹' piece n b s x) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  have hn := (continuous_subtype_val.tendsto y).eventually (local_join hc y.val)
  filter_upwards [hn] with z hz
  change z.val ∈ connectedComponentIn _ _
  rw [connectedComponentIn_eq (show y.val ∈ connectedComponentIn _ _ from hy)]
  have h := (hz z.property).symm
  exact (isPathConnected_pathComponentIn y.property).isConnected.isPreconnected.subset_connectedComponentIn
    (mem_pathComponentIn_self y.property) pathComponentIn_subset h

end Separation.Geometry
