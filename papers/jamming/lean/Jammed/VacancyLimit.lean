import Jammed.VacancyMesh

/-! # Realisation along every sufficiently large integer population

Compact interior bands supply the quantitative approximation. At the
endpoints we pass to the closure of the set of approximable targets.
-/

noncomputable section
namespace Jammed.Vacancy
open Filter Topology Finset

variable {d n : ℕ} {ω φ c r : ℝ} {C : Finset (Point d)}

/-- One positive interior radius with an unlabelled strict maximum. -/
def Attained (d n : ℕ) (r : ℝ) : Prop :=
  0 < r ∧ Layers.Interior d n r ∧ ∃ X : Configuration d, StrictSet n r X

lemma ManyAt.attained (h : ManyAt d n r c) : Attained d n r := by
  obtain ⟨hp,hi,S,_,hs,hnum⟩ := h
  have hn : 0 < S.card := Nat.cast_pos (α := ℝ) |>.mp ((Real.exp_pos _).trans_le hnum)
  obtain ⟨X,hX⟩ := card_pos.mp hn
  exact ⟨hp,hi,X,hs X hX⟩

/-- Limit along all sufficiently large populations. Finite prefixes are immaterial. -/
def AllLimits (d : ℕ) (ω : ℝ) : Set ℝ :=
  {φ | ∃ r : ℕ → ℝ, (∀ᶠ n in atTop, Attained d n (r n)) ∧
    Tendsto (fun n => Layers.density d n ω (r n)) atTop (𝓝 φ)}

private def approximable (d : ℕ) (ω : ℝ) : Set ℝ :=
  {φ | ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ r,
    Attained d n r ∧ dist (Layers.density d n ω r) φ < ε}

private lemma closed_approximable (d : ℕ) (ω : ℝ) : IsClosed (approximable d ω) := by
  apply isClosed_of_closure_subset
  intro φ hφ ε hε
  have hp : 0 < ε/2 := by linarith
  obtain ⟨x,hx,hnear⟩ := Metric.mem_closure_iff.mp hφ _ hp
  filter_upwards [hx _ hp] with n hn
  obtain ⟨r,hr,hd⟩ := hn
  refine ⟨r,hr,?_⟩
  apply (dist_triangle _ x _).trans_lt
  rw [dist_comm x φ]
  linarith only [hd, hnear]

private lemma approx_limit (h : φ ∈ approximable d ω) : φ ∈ AllLimits d ω := by
  let errors (n : ℕ) := {e : ℝ | ∃ r, Attained d n r ∧ e = dist (Layers.density d n ω r) φ}
  have hb (n : ℕ) : BddBelow (errors n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨_,_,rfl⟩
    exact dist_nonneg
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h 1 zero_lt_one)
  have pick (n : ℕ) : ∃ r, N < n → Attained d n r ∧
      dist (Layers.density d n ω r) φ < sInf (errors n) + 1/(n:ℝ) := by
    by_cases hn : N < n
    · obtain ⟨r,hr,_⟩ := hN n hn.le
      have hne : (errors n).Nonempty := ⟨_,r,hr,rfl⟩
      have hs : 0 < 1/(n:ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
      obtain ⟨_, ⟨R,hR,rfl⟩, hlt⟩ :=
        exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf (errors n)) hs)
      exact ⟨R, fun _ => ⟨hR,hlt⟩⟩
    exact ⟨0, fun h' => (hn h').elim⟩
  choose r hr using pick
  refine ⟨r, ?_, Metric.tendsto_nhds.mpr ?_⟩
  · filter_upwards [eventually_gt_atTop N] with n hn
    exact (hr n hn).1
  intro ε hε
  have hp : 0 < ε/2 := by linarith
  filter_upwards [eventually_gt_atTop N, h _ hp,
    tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const hp] with n hn he ht
  obtain ⟨R,hR,hnear⟩ := he
  have hh : sInf (errors n) ≤ dist (Layers.density d n ω R) φ :=
    csInf_le (hb n) ⟨R,hR,rfl⟩
  exact (hr n hn).2.trans (by linarith only [hh, ht, hnear])

private lemma Supply.interior_approx {M H : ℕ} (h : Supply d M H) (hd : 0 < d) (hω : 0 < ω) :
    Set.Ioo (coefficient d ω*((M:ℝ)-H)) (coefficient d ω*M) ⊆ approximable d ω := by
  intro φ hφ ε hε
  obtain ⟨b, h₁, h₂⟩ := exists_between hφ.2
  obtain ⟨c,E,_,_,hmesh⟩ := h.mesh hd hω hφ.1 h₁ h₂
  have ht : Tendsto (fun n => E / size d n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (size_unbounded (by omega : 0 < d))
  filter_upwards [hmesh, ht.eventually_lt_const hε] with n hm he
  obtain ⟨_, _, hgood, hnet⟩ := hm
  obtain ⟨r,hr,hnear⟩ := hnet φ ⟨le_rfl,h₁.le⟩
  exact ⟨r, (hgood r hr).2.attained, by rw [Real.dist_eq]; exact hnear.trans_lt he⟩

/-- The endpoint conclusion requires a positive leading number of optional sites. -/
theorem Supply.closed_interval {M H : ℕ} (h : Supply d M H) (hd : 0 < d)
    (hH : 0 < H) (hω : 0 < ω) :
    Set.Icc (coefficient d ω*((M:ℝ)-H)) (coefficient d ω*M) ⊆ AllLimits d ω := by
  have hlo : coefficient d ω*((M:ℝ)-H) < coefficient d ω*M :=
    mul_lt_mul_of_pos_left (sub_lt_self _ (Nat.cast_pos.mpr hH)) (coefficient_pos d hω)
  have hh := closure_minimal (h.interior_approx hd hω) (closed_approximable d ω)
  rw [closure_Ioo hlo.ne] at hh
  exact fun _ hx => approx_limit (hh hx)

/-- Both limiting vacancy densities are attained along all integer populations. -/
theorem closed_interval (hd : 3 ≤ d) (hC : Code C) (hne : C.Nonempty) (hω : 0 < ω) :
    Set.Icc (low ω C) (high d ω) ⊆ AllLimits d ω :=
  (supply_code hd hC).closed_interval (by omega) (card_pos.mpr hne) hω

end Jammed.Vacancy
