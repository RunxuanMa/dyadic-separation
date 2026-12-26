import Separation.JumpHoleMove

/-! # A jump bound from deleting the sites nearest an empty disk

The retained tuple is required to lie in its right trace. Positive integer
ranks specify the removed sites, with larger ranks for nearer sites. The
total loss estimate uses the sum of the squared ranks. When removing one
nearest site suffices, the bound simplifies to (n-1)t²/r.
-/
noncomputable section
namespace Separation.Square.Jump
open Geometry Distance Filter Topology Finset
open scoped Classical
variable {n : ℕ} {t r : ℝ} {x : Fin n → Plane} {z : Plane}

/-- A quantitative test on the actual jump. The strict comparison is needed
only for the retained tuple, which may itself have contacts. -/
theorem drop_le_peel (ht : 0 < t) (hx : Old (allPairs (Fin n)) N B t x)
    (hz : Inside z) (hr : 0 < r) (hmin : ∀ i, r ≤ ‖x i-z‖)
    (d : Fin n → ℕ) (hroom : ∀ i, (d i:ℝ)*t < r)
    (horder : ∀ i j, d j < d i → ‖x i-z‖ ≤ ‖x j-z‖)
    (htie : ∀ i j, d i = d j → d i ≠ 0 → i = j)
    (htrace : (fun i : {k // d k = 0} => x i.val) ∈ Trace N B (t^2)) :
    drop n t ≤ ((n:ℝ)-1) * (t^2/r^2) * ∑ i, (d i:ℝ)^2 * ‖x i-z‖ := by
  let a (i) := (d i:ℝ)^2
  have hopen (i) : a i * (t^2/r^2) < 1 := by
    rw [← mul_div_assoc,div_lt_one (sq_pos_of_pos hr)]
    unfold a
    rw [← mul_pow]
    exact pow_lt_pow_left₀ (hroom i) (by positivity) (by norm_num)
  have htend : Tendsto (fun u : ℝ => u) (𝓝[>] (t^2/r^2)) (𝓝 (t^2/r^2)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ u in 𝓝[>] (t^2/r^2), ∀ i, a i*u < 1 :=
    eventually_all.mpr fun i => ((tendsto_const_nhds (x := a i)).mul htend).eventually_lt_const
      (hopen i)
  apply ge_of_tendsto (((tendsto_const_nhds (x := (n:ℝ)-1)).mul htend).mul
    (tendsto_const_nhds (x := ∑ i, (d i:ℝ)^2 * ‖x i-z‖)))
  filter_upwards [hev,self_mem_nhdsWithin] with u hu hu'
  change t^2/r^2 < u at hu'
  have hu₀ : 0 < u := (by positivity : 0 < t^2/r^2).trans hu'
  let y (i) := inward z (x i) (a i*u)
  have hsmall (i) : 0 ≤ a i*u := mul_nonneg (sq_nonneg _) hu₀.le
  have hinside (i) : Inside (y i) := inward_inside (inside_iff.mpr (hx.1.2 i)) hz
    (hsmall i) (hu i).le
  have hsep (i j) (h : d j < d i) : t < ‖y i-y j‖ := by
    have hne : i ≠ j := fun e => h.ne (congrArg d e.symm)
    have hs : t^2 ≤ ‖x i-x j‖^2 := by simpa using hx.1.1 i j hne
    have hlt : a j < a i := pow_lt_pow_left₀ (by exact_mod_cast h)
      (Nat.cast_nonneg _) (by norm_num)
    exact inward_sep ht hs hr (hmin i) (horder i j h) hu' (sq_nonneg _) hlt
      (rank_spacing h) (hu i).le
  have hret : (fun i : {k // d k = 0} => y i.val) =
      (fun i : {k // d k = 0} => x i.val) := by
    funext i
    simp [y,inward,a,i.property]
  have htr : y ∈ Trace N B (t^2) := by
    apply reinsert_trace ht (fun i => d i = 0) hinside _ (hret.symm ▸ htrace)
    intro i j hij h
    rcases lt_trichotomy (d j) (d i) with hl|he|hg
    · exact hsep i j hl
    · exact (hij (htie i j he.symm (fun hzero => h ⟨hzero,he.trans hzero⟩))).elim
    rw [norm_sub_rev]
    exact hsep j i hg
  have hm := drop_le_move hx htr
  refine hm.trans_eq ?_
  change ((n:ℝ)-1)*(∑ i, ‖x i-y i‖) =
    ((n:ℝ)-1) * u * ∑ i, (d i:ℝ)^2 * ‖x i-z‖
  rw [mul_assoc]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show y i = inward z (x i) (a i*u) from rfl,inward_dist _ _ (hsmall i)]
  unfold a
  ring

/-- If deleting just one nearest site allows approximation from the right,
the jump at this separation is bounded by its squared scale times (n-1)/r. -/
theorem drop_le_remove_nearest (ht : 0 < t) (hx : Old (allPairs (Fin n)) N B t x)
    (hz : Inside z) (k : Fin n) (hr : t < ‖x k-z‖)
    (hmin : ∀ i, ‖x k-z‖ ≤ ‖x i-z‖)
    (htrace : (fun i : {j // j ≠ k} => x i.val) ∈ Trace N B (t^2)) :
    drop n t ≤ ((n:ℝ)-1) * t^2 / ‖x k-z‖ := by
  let d (i : Fin n) : ℕ := if i = k then 1 else 0
  have hpos := ht.trans hr
  have hroom (i) : (d i:ℝ)*t < ‖x k-z‖ := by
    by_cases h : i = k
    · simpa [d,h] using hr
    simpa [d,h] using hpos
  have horder (i j) (h : d j < d i) : ‖x i-z‖ ≤ ‖x j-z‖ := by
    by_cases hi : i = k
    · exact hi.symm ▸ hmin j
    simp [d,hi] at h
  have htie (i j) (h : d i = d j) (hne : d i ≠ 0) : i = j := by
    have hi : i = k := by simpa [d] using hne
    rw [h] at hne
    have hj : j = k := by simpa [d] using hne
    exact hi.trans hj.symm
  have htr : (fun i : {j // d j = 0} => x i.val) ∈ Trace N B (t^2) := by
    have he : (fun j => d j = 0) = (fun j => j ≠ k) := by ext; simp [d]
    change (fun i : Subtype (fun j => d j = 0) => x i.val) ∈ Trace N B (t^2)
    rw [he]
    exact htrace
  have hs : ∑ i, (d i:ℝ)^2 * ‖x i-z‖ = ‖x k-z‖ := by
    rw [sum_eq_single k]
    · simp [d]
    · intro i _ h
      simp [d,h]
    simp
  have hm := drop_le_peel ht hx hz hpos hmin d hroom horder htie htr
  rw [hs] at hm
  refine hm.trans_eq ?_
  field_simp

end Separation.Square.Jump
