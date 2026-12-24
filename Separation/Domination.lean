import Separation.OffFace

/-! # Strict comparison in a neighbourhood of the old tuple -/
noncomputable section
namespace Separation.Path
open Filter Topology Finset Family Family.Collapse
open scoped RealInnerProductSpace
variable {d i j : ℕ}

variable {C σ h : ℝ} {x : Tuple d}

private lemma close_shift (hd : 2 ≤ d) (hc : Bounds d C) (hx : InPoly x)
    (ch : ContactChain d (fun i => radical i h) (coord x) (defect x) σ) :
    ∀ i, ‖x i - changeLast (candidate d h) (coord x d) i‖ ≤
      (C+1) * errors (fun i => radical i h) (coord x) (defect x) d := by
  let E := errors (fun i => radical i h) (coord x) (defect x) d
  have one (i) (hi : i < d) :
      (coord x i - radical i h) + defect x (i+1) ≤ E :=
    single_le_sum (f := fun j => coord x j - radical j h + defect x (j+1))
      (fun j hj => add_nonneg (ch.excess_nonneg (mem_range.mp hj).le)
        (ch.nonneg _ (mem_range.mp hj))) (mem_range.mpr hi)
  have hb (i) (hi : i < d) : defect x (i+1) ≤ E :=
    (le_add_of_nonneg_left (ch.excess_nonneg hi.le)).trans (one i hi)
  have hn : 0 ≤ E := (ch.nonneg 1 (by omega)).trans (hb 0 (by omega))
  have rem (i) (hi : i ≤ d) : ‖remVec x i‖ ≤ C*E := by
    cases i with
    | zero => exact (hc.first x hx).trans (mul_le_mul_of_nonneg_left (hb 0 (by omega)) hc.pos.le)
    | succ i => exact (hc.rest x hx _ hi).trans (mul_le_mul_of_nonneg_left (hb _ hi) hc.pos.le)
  intro i
  have hi := Nat.le_of_lt_succ i.isLt
  have hr := rem i.val hi
  rw [remVec,disp_eq x hi] at hr
  change ‖x i - vertex d i - coord x i • dir d i‖ ≤ C*E at hr
  change _ ≤ (C+1)*E
  rw [add_mul,one_mul]
  by_cases he : i.val = d
  · rw [changeLast,if_pos he,← sub_sub]
    rw [he] at hr
    exact hr.trans (le_add_of_nonneg_right hn)
  have hi' := lt_of_le_of_ne hi he
  have hΔ : coord x i - radical i h ≤ E :=
    (le_add_of_nonneg_right (ch.nonneg _ hi')).trans (one _ hi')
  have eq : x i - changeLast (candidate d h) (coord x d) i =
      (x i - vertex d i - coord x i • dir d i) + (coord x i - radical i h) • dir d i := by
    rw [changeLast,if_neg he,candidate,trial,sub_smul];abel
  rw [eq]
  apply (norm_add_le _ _).trans
  rw [norm_smul,dir_norm hd hi,mul_one,Real.norm_of_nonneg (ch.excess_nonneg hi)]
  exact add_le_add hr hΔ

private lemma strict_compare (hd : 2 ≤ d) (hc : Bounds d C)
    (hx : InPoly x) (ch : ContactChain d (fun i => radical i h) (coord x) (defect x) σ)
    {L : ℝ} (hp : 0 < L) (hL : ∀ (x y : Tuple d) (r : ℝ),
      (∀ i, ‖x i-y i‖ ≤ r) → total x - total y ≤ L*r)
    (hs : 2*(L*(C+1))*σ < 1/4)
    (hg : 1/4 < slope (changeLast (candidate d h) (coord x d)) (candidate d h))
    (ht : total (candidate d h) ≤ total x) : x = candidate d h := by
  let E := errors (fun i => radical i h) (coord x) (defect x) d
  let y := changeLast (candidate d h) (coord x d)
  have he : total y - total (candidate d h) =
      -(slope y (candidate d h) * (coord x d - radical d h)) :=
    change_eq (candidate d h) rfl
  have hn := hc.pos
  have hclose := close_shift hd hc hx ch
  have hm := hL x y ((C+1)*E) hclose
  have hscore : total x - total (candidate d h) ≤
      -(slope y (candidate d h) * (coord x d - radical d h)) + L*(C+1)*E := by
    rw [← he,mul_assoc L]
    linarith
  have heq := (ch.optimality (by positivity) (hs.trans hg) hscore).2 ht
  have hz : E ≤ 0 := by
    have hbound := ch.errors_bound (j := d) le_rfl
    rw [(heq d le_rfl).1,sub_self,mul_zero] at hbound
    exact hbound
  have he' : x = y := by
    funext i
    exact sub_eq_zero.mp (norm_le_zero_iff.mp ((hclose i).trans
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hz)))
  rw [he']
  funext i
  unfold y changeLast
  rw [(heq d le_rfl).1]
  split
  next h => simp [candidate,trial,h]
  rfl

lemma local_domination (hd : 2 ≤ d) {l : Filter ℝ} (hl : l ≤ 𝓝[>] 0)
    {x : ℝ → Tuple d} (hx : Tendsto x l (𝓝 (base d))) :
    ∀ᶠ h in l, Admissible (1+h) (x h) → total (candidate d h) ≤ total (x h) →
      x h = candidate d h := by
  obtain ⟨C,hc⟩ := bound_exists hd
  obtain ⟨L,hp,hL⟩ := total_lip d
  have hC := hc.pos
  obtain ⟨σ,hs₀,hs₁,hs₂⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1/3 ∧ 2*(L*(C+1))*σ < 1/4 := by
    have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hh := ht.const_mul (2*(L*(C+1)))
    rw [mul_zero] at hh
    obtain ⟨s,h1,h2,h3⟩ := ((show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin).and
      ((ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/3)).and
        (hh.eventually_lt_const (by norm_num : (0:ℝ) < 1/4)))).exists
    exact ⟨s,h1,h2.le,h3⟩
  have hu : ∀ᶠ h in l, ∀ i ∈ range (d+1), coord (x h) i + radical i h ≤ σ := by
    apply (eventually_all_finset _).mpr
    intro i hi
    have hh := (coord_lim hx (Nat.le_of_lt_succ (mem_range.mp hi))).add
      ((radical_zero i).mono_left hl)
    exact (hh.eventually_lt_const (by simpa using hs₀ : 0+0 < σ)).mono fun _ h => h.le
  have hr : ∀ᶠ h in l, ∀ i ∈ range d,
      (‖disp (x h) (i+1) - disp (x h) i‖ + ‖axis (x h) i‖) * (2*C) < σ := by
    apply (eventually_all_finset _).mpr
    intro i hi
    have he := mem_range.mp hi
    have ha : Tendsto (fun h => axis (x h) i) l (𝓝 0) := by
      simpa [axis] using (((coord_lim hx he.le).neg.smul
        (tendsto_const_nhds (x := edge d i))).add
        ((coord_lim hx he).smul (tendsto_const_nhds (x := dir d (i+1)))))
    exact ((((disp_lim hx he).sub (disp_lim hx he.le)).norm.add ha.norm).mul_const
      (2*C)).eventually_lt_const (by simpa using hs₀)
  have hcan := (candidate_limit d).mono_left hl
  have hg := (slope_limit hd (change_limit hcan (coord_lim hx le_rfl)) hcan).eventually_const_lt
    (show 1/4 < gradient d by linarith [gradient_lower hd])
  have hp' : ∀ᶠ h : ℝ in l, 0 < h := hl self_mem_nhdsWithin
  filter_upwards [hp',hu,hr,hg,(chain_from_lengths d).filter_mono hl]
    with h hh h1 h2 h3 h4 hfe hscore
  have ch := h4 (coord (x h)) (defect (x h)) σ hs₀.le hs₁ (by simp [coord]) rfl
    (hc.along _ hfe.1) (hc.nonneg _ hfe.1) (fun i hi => h1 i (mem_range.mpr (Nat.lt_succ_of_le hi)))
    (fun i hi => length_bound hd hc hfe hi hh (h2 i (mem_range.mpr hi)))
  exact strict_compare hd hc hfe.1 ch hp hL hs₂ h3 hscore

end Separation.Path
